import Lean

open Lean Meta PrettyPrinter

/-- Check whether `c` is the compiler-generated unsafe `ctorIdx._impl` helper for an inductive type. -/
def isGenCtorIdxImpl (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  match c with
  | .str (.str indName "ctorIdx") "_impl" =>
    match env.find? indName, ci with
    | some (.inductInfo _), .defnInfo _ =>
      Lean.Compiler.getImplementedBy? env (.str indName "ctorIdx") == some c
    | _, _ => false
  | _ => false

/-- Check whether `c` is the compiler-generated `implemented_by` on `<Ind>.ctorIdx -> <Ind>.ctorIdx._impl`. -/
def isGenCtorIdxImplementedBy (env : Environment) (c : Name) (impl : Name) : Bool :=
  match c with
  | .str indName "ctorIdx" =>
    match env.find? indName with
    | some (.inductInfo _) => impl == .str c "_impl"
    | _ => false
  | _ => false

/-- Check whether `c` is the compiler-generated partial `_unsafe_rec` helper for a safe recursive definition. -/
def isGenPartialRecHelper (env : Environment) (c : Name) (ci : ConstantInfo) : CoreM Bool := do
  match c, ci with
  | .str parent "_unsafe_rec", .defnInfo d =>
    if d.safety != .partial then return false
    match env.find? parent with
    | some (.defnInfo pd) =>
      if pd.safety != .safe || pd.type != d.type || pd.levelParams != d.levelParams then
        return false
      Lean.Meta.isRecursiveDefinition parent
    | _ => return false
  | _, _ => return false

/-- Classify a `ConstantInfo` into a short kind tag. -/
def constKind (env : Environment) (c : Name) (ci : ConstantInfo) : CoreM String := do
  match ci with
  | .axiomInfo _  => return "axiom"
  | .thmInfo _    => return "theorem"
  | .opaqueInfo _ => return "opaque"
  | .quotInfo _   => return "quot"
  | .inductInfo _ => return if Lean.isStructure env c then "structure" else "inductive"
  | .ctorInfo _   => return "ctor"
  | .recInfo _    => return "recursor"
  | .defnInfo _   =>
    match ← Lean.getReducibilityStatus c with
    | .reducible => return "abbrev"
    | _          => return "def"

/-- Check whether a type expression ends in `Prop` (i.e. `∀ ..., Prop`). -/
def endsInProp : Expr → Bool
  | .forallE _ _ body _ => endsInProp body
  | .sort .zero => true
  | _ => false

/-- Check whether a constant name is compiler-generated / internal (still audited for axioms, just flagged). -/
def isCompilerGenerated (env : Environment) (c : Name) (ci : ConstantInfo)
    (hasDeclRange : Bool) (isMatcherFlag : Bool) (isProjFlag : Bool) : Bool :=
  let baseName := (Lean.privateToUserName? c).getD c
  baseName.isInternalDetail ||
  Lean.isAuxRecursor env c ||
  isMatcherFlag ||
  isProjFlag ||
  (match ci with
   | .recInfo _ => true
   | .ctorInfo _ => true
   | _ => false) ||
  (match baseName with
   | .str _ s =>
     s == "ctorIdx" || s == "_impl" || s == "_unsafe_rec" || s == "noConfusion" ||
     s == "noConfusionType" || s == "below" || s == "ibelow" || s == "brecOn" ||
     s == "binductionOn" || s == "recOn" || s == "casesOn" || s == "sizeOf_spec" ||
     s.startsWith "eq_" || s.startsWith "_proof_" || s.startsWith "match_" ||
     s.startsWith "_rarg"
   | _ => false) ||
  (!hasDeclRange && !Lean.isStructure env c)

/-- Normalize a local constant reference to its canonical local declaration(s),
    mapping constructors, recursors, projection functions, and inductive aux helpers
    back to their parent `inductive`/`structure`, and ignoring `theorem`/`quot` constants. -/
def normalizeLocalRef (env : Environment) (localMap : NameMap ConstantInfo) (n : Name) : Array Name :=
  match localMap.find? n with
  | none => #[]
  | some (.thmInfo _) => #[]
  | some (.quotInfo _) => #[]
  | some (.inductInfo _) => #[n]
  | some (.axiomInfo _) => #[n]
  | some (.opaqueInfo _) => #[n]
  | some (.ctorInfo cinfo) =>
    if (localMap.find? cinfo.induct).isSome then #[cinfo.induct] else #[]
  | some (.recInfo rinfo) =>
    rinfo.all.toArray.filter (fun r => (localMap.find? r).isSome)
  | some (.defnInfo _) =>
    match env.getProjectionFnInfo? n with
    | some pinfo =>
      match env.find? pinfo.ctorName with
      | some (.ctorInfo cinfo) =>
        if (localMap.find? cinfo.induct).isSome then #[cinfo.induct] else #[]
      | _ => #[n]
    | none =>
      let mappedParent? : Option Name :=
        match n with
        | .str parent s =>
          if Lean.isAuxRecursor env n || s == "ctorIdx" || s == "casesOn" || s == "recOn" ||
             s == "noConfusion" || s == "noConfusionType" || s == "below" || s == "ibelow" ||
             s == "brecOn" || s == "binductionOn" || s == "sizeOf_spec" then
            match localMap.find? parent with
            | some (.inductInfo _) => some parent
            | _ => none
          else
            none
        | _ => none
      match mappedParent? with
      | some p => #[p]
      | none => #[n]

/-- Collect all normalized local non-theorem references occurring in `e`. -/
def collectExprLocalRefs (env : Environment) (localMap : NameMap ConstantInfo) (e : Expr) : NameSet :=
  e.getUsedConstants.foldl (init := ∅) fun acc n =>
    (normalizeLocalRef env localMap n).foldl (init := acc) fun s target => s.insert target

/-- Merge two `NameSet`s. -/
def mergeNameSets (a b : NameSet) : NameSet :=
  b.foldl (init := a) fun acc n => acc.insert n

/-- Metadata cached per local declaration for exact transitive dependency closure. -/
structure LocalDeclGraphInfo where
  rawName : Name
  userName : Name
  kind : String
  compGen : Bool
  isInst : Bool
  isProofDef : Bool
  typeRefs : NameSet
  bodyRefs : NameSet
  deriving Inhabited

/-- Format an `Expr` via `PrettyPrinter.ppExpr` inside `MetaM` with clean SpecAudit options. -/
def ppExprClean (e : Expr) (width : Nat := 100) : MetaM String := do
  withOptions (fun opts =>
    opts
      |>.setBool `pp.proofs false
      |>.setBool `pp.universes false
      |>.setBool `pp.all false
      |>.setBool `pp.explicit false
  ) do
    let fmt ← PrettyPrinter.ppExpr e
    return fmt.pretty width

/-- Inspect a list of `(Name, ConstantInfo)` declarations in `env` and produce JSON. -/
def inspectDecls (env : Environment) (modLabel : String) (decls : Array (Name × ConstantInfo)) : IO Json := do
  let env' := env.setExporting false
  let coreCtx : Core.Context := {
    fileName := modLabel
    fileMap := default
    maxHeartbeats := 0
    options := Options.empty
  }
  let coreState : Core.State := { env := env' }
  let metaCtx : Meta.Context := {}
  let metaState : Meta.State := {}

  let action : MetaM Json := do
    let mut allAxioms : NameSet := ∅
    let mut sorryCount : Nat := 0
    let mut customAxiomCount : Nat := 0
    let mut opaqueCount : Nat := 0
    let mut userUnsafeCount : Nat := 0
    let mut genUnsafeCount : Nat := 0
    let mut userPartialCount : Nat := 0
    let mut genPartialCount : Nat := 0
    let mut externCount : Nat := 0
    let mut userImplByCount : Nat := 0
    let mut genImplByCount : Nat := 0
    let mut disallowedAxioms : Array Json := #[]
    let mut declJsons : Array Json := #[]

    let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
    let localMap : NameMap ConstantInfo := decls.foldl (fun m (c, ci) => m.insert c ci) {}

    -- Pass 1: build exact local kernel dependency graph (types + def/inductive/structure bodies, never theorem proofs)
    let mut graphMap : NameMap LocalDeclGraphInfo := {}
    for (c, ci) in decls do
      let rangeOpt ← Lean.findDeclarationRanges? c
      let isMatcherFlag ← Lean.Meta.isMatcher c
      let isProjFlag ← Lean.isProjectionFn c
      let isInst ← Lean.Meta.isInstance c
      let userName := (Lean.privateToUserName? c).getD c
      let compGen := isCompilerGenerated env' c ci rangeOpt.isSome isMatcherFlag isProjFlag
      let kind ← constKind env' c ci
      let isProofDef ←
        match ci with
        | .thmInfo _ => pure true
        | .defnInfo d =>
          try Lean.Meta.isProp d.type
          catch _ => pure false
        | _ => pure false
      let typeRefs := (collectExprLocalRefs env' localMap ci.type).erase c
      let bodyRefs : NameSet :=
        if isProofDef then
          ∅
        else
          match ci with
          | .inductInfo ind =>
            let s0 := typeRefs
            let s1 := ind.ctors.foldl (init := s0) fun acc ctorName =>
              match env'.find? ctorName with
              | some cci => mergeNameSets acc (collectExprLocalRefs env' localMap cci.type)
              | none => acc
            let s2 :=
              if Lean.isStructure env' c then
                (Lean.getStructureFields env' c).foldl (init := s1) fun acc fname =>
                  match Lean.getProjFnForField? env' c fname with
                  | some projFn =>
                    match env'.find? projFn with
                    | some fci => mergeNameSets acc (collectExprLocalRefs env' localMap fci.type)
                    | none => acc
                  | none => acc
              else
                s1
            s2.erase c
          | .defnInfo d =>
            (mergeNameSets typeRefs (collectExprLocalRefs env' localMap d.value)).erase c
          | _ => typeRefs
      graphMap := graphMap.insert c {
        rawName := c
        userName := userName
        kind := kind
        compGen := compGen
        isInst := isInst
        isProofDef := isProofDef
        typeRefs := typeRefs
        bodyRefs := bodyRefs
      }

    let isTargetLocalDef (info : LocalDeclGraphInfo) : Bool :=
      !info.compGen && !info.isInst && !info.isProofDef &&
      (info.kind == "def" || info.kind == "abbrev" || info.kind == "structure" || info.kind == "inductive")

    let computeTransitiveDefRefs (root : Name) (includeOwnBody : Bool) : Array Name := Id.run do
      let some rootInfo := graphMap.find? root | return #[]
      let seedSet := if includeOwnBody then mergeNameSets rootInfo.typeRefs rootInfo.bodyRefs else rootInfo.typeRefs
      let mut queue : List Name := seedSet.toList
      let mut visited : NameSet := (∅ : NameSet).insert root
      let mut found : NameSet := ∅
      while !queue.isEmpty do
        match queue with
        | [] => break
        | cur :: rest =>
          queue := rest
          if visited.contains cur then
            continue
          visited := visited.insert cur
          match graphMap.find? cur with
          | none => continue
          | some info =>
            if isTargetLocalDef info then
              found := found.insert info.rawName
            if !info.isProofDef then
              let nextSet :=
                if info.isInst then info.typeRefs
                else mergeNameSets info.typeRefs info.bodyRefs
              for nxt in nextSet.toList do
                if !visited.contains nxt then
                  queue := nxt :: queue
      return (found.toList.mergeSort (fun a b => a.toString ≤ b.toString)).toArray

    -- Pass 2: axiom checks and pretty-printing
    for (c, ci) in decls do
      let axioms ← Lean.collectAxioms c
      let mut hasSorry := false
      for ax in axioms do
        allAxioms := allAxioms.insert ax
        if ax == ``sorryAx then
          hasSorry := true
        if !allowed.contains ax then
          disallowedAxioms := disallowedAxioms.push <| Json.mkObj [
            ("decl", Json.str c.toString),
            ("axiom", Json.str ax.toString)
          ]
      if hasSorry then
        sorryCount := sorryCount + 1

      let genCtorImpl := isGenCtorIdxImpl env' c ci
      let genPartial ← isGenPartialRecHelper env' c ci

      if ci.isUnsafe then
        if genCtorImpl then genUnsafeCount := genUnsafeCount + 1
        else userUnsafeCount := userUnsafeCount + 1

      if ci.isPartial then
        if genPartial then genPartialCount := genPartialCount + 1
        else userPartialCount := userPartialCount + 1

      match ci with
      | .axiomInfo _ =>
        if !allowed.contains c then
          customAxiomCount := customAxiomCount + 1
      | .opaqueInfo _ =>
        opaqueCount := opaqueCount + 1
      | _ => pure ()

      let isExt := Lean.isExtern env' c
      if isExt then
        externCount := externCount + 1

      let implOpt := Lean.Compiler.getImplementedBy? env' c
      if let some impl := implOpt then
        if isGenCtorIdxImplementedBy env' c impl then
          genImplByCount := genImplByCount + 1
        else
          userImplByCount := userImplByCount + 1

      let rangeOpt ← Lean.findDeclarationRanges? c
      let startLine : Option Nat := rangeOpt.map (fun r => r.range.pos.line)
      let endLine : Option Nat := rangeOpt.map (fun r => r.range.endPos.line)
      let isPriv := Lean.isPrivateName c
      let info := (graphMap.find? c).get!
      let isInst := info.isInst
      let userName := info.userName
      let compGen := info.compGen
      let kind := info.kind
      let isProofDef := info.isProofDef

      let shouldPP := !compGen || hasSorry || (ci.isUnsafe && !genCtorImpl) || (ci.isPartial && !genPartial)
      let typeStr ←
        if shouldPP then
          try
            ppExprClean ci.type 100
          catch _ =>
            pure (toString ci.type)
        else
          pure ""

      -- For structures, extract kernel-elaborated field types in declaration order
      let mut fieldsJson : Array Json := #[]
      if !compGen && Lean.isStructure env' c then
        let fieldNames := Lean.getStructureFields env' c
        for fname in fieldNames do
          if let some projFn := Lean.getProjFnForField? env' c fname then
            let fTypeStr ←
              match env'.find? projFn with
              | some fci =>
                try ppExprClean fci.type 100
                catch _ => pure (toString fci.type)
              | none => pure ""
            fieldsJson := fieldsJson.push <| Json.mkObj [
              ("field", Json.str fname.toString),
              ("projFn", Json.str projFn.toString),
              ("type", Json.str fTypeStr)
            ]

      -- For non-structure inductives, extract kernel-elaborated constructors
      let mut ctorsJson : Array Json := #[]
      if !compGen && !Lean.isStructure env' c then
        if let .inductInfo ind := ci then
          for ctorName in ind.ctors do
            let cTypeStr ←
              match env'.find? ctorName with
              | some cci =>
                try ppExprClean cci.type 100
                catch _ => pure (toString cci.type)
              | none => pure ""
            ctorsJson := ctorsJson.push <| Json.mkObj [
              ("ctor", Json.str ctorName.toString),
              ("type", Json.str cTypeStr)
            ]

      -- For all non-instance, non-proof user defs/abbrevs, extract complete exact kernel value (no length cap)
      let mut valueStr : Option String := none
      if !compGen && !isInst && !isProofDef && (kind == "def" || kind == "abbrev") then
        if let some val := ci.value? then
          try
            let rendered ← ppExprClean val 100
            valueStr := some rendered
          catch _ =>
            pure ()

      if shouldPP then
        let includeOwnBody := !isProofDef && (kind == "def" || kind == "abbrev" || kind == "structure" || kind == "inductive")
        let transRefs := computeTransitiveDefRefs c includeOwnBody
        let directTypeRefs := (info.typeRefs.toList.mergeSort (fun a b => a.toString ≤ b.toString)).toArray
        let objFields : List (String × Json) := [
          ("name", Json.str userName.toString),
          ("rawName", Json.str c.toString),
          ("kind", Json.str kind),
          ("isPrivate", Json.bool isPriv),
          ("isInstance", Json.bool isInst),
          ("isProofDef", Json.bool isProofDef),
          ("isCompilerGenerated", Json.bool compGen),
          ("line", match startLine with | some l => Json.num l | none => Json.null),
          ("endLine", match endLine with | some l => Json.num l | none => Json.null),
          ("type", Json.str typeStr),
          ("value", match valueStr with | some v => Json.str v | none => Json.null),
          ("fields", Json.arr fieldsJson),
          ("ctors", Json.arr ctorsJson),
          ("directTypeLocalRawRefs", Json.arr (directTypeRefs.map (fun n => Json.str n.toString))),
          ("transitiveLocalDefRawRefs", Json.arr (transRefs.map (fun n => Json.str n.toString))),
          ("axioms", Json.arr (axioms.map (fun n => Json.str n.toString))),
          ("hasSorryAx", Json.bool hasSorry)
        ]
        declJsons := declJsons.push (Json.mkObj objFields)

    let sortedAxioms := (allAxioms.toList.map Name.toString).mergeSort (· ≤ ·)
    return Json.mkObj [
      ("module", Json.str modLabel),
      ("totalLocalDecls", Json.num decls.size),
      ("userVisibleDecls", Json.num declJsons.size),
      ("axiomsUnion", Json.arr (sortedAxioms.toArray.map Json.str)),
      ("disallowedAxioms", Json.arr disallowedAxioms),
      ("sorryCount", Json.num sorryCount),
      ("customAxiomCount", Json.num customAxiomCount),
      ("opaqueCount", Json.num opaqueCount),
      ("userUnsafeCount", Json.num userUnsafeCount),
      ("genUnsafeCount", Json.num genUnsafeCount),
      ("userPartialCount", Json.num userPartialCount),
      ("genPartialCount", Json.num genPartialCount),
      ("externCount", Json.num externCount),
      ("userImplementedByCount", Json.num userImplByCount),
      ("genImplementedByCount", Json.num genImplByCount),
      ("decls", Json.arr declJsons)
    ]

  let ((res, _), _) ← (action.run metaCtx metaState).toIO coreCtx coreState
  return res

def runFileMode (filePath : String) (modNameStr : String) (outPath : String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let input ← IO.FS.readFile filePath
  let modName := modNameStr.toName
  let envOpt ← Lean.Elab.runFrontend input Options.empty filePath modName
  match envOpt with
  | none =>
    throw <| IO.userError s!"runFrontend failed with errors on {filePath}"
  | some env =>
    let decls := env.constants.map₂.toArray
    let json ← inspectDecls env modNameStr decls
    IO.FS.writeFile outPath (json.compress ++ "\n")
    IO.println s!"OK {modNameStr}: {decls.size} total local decls -> {outPath}"

/-- Use each compiled module's own constant table, including private declarations.
Imported dependencies remain available for axiom collection but are not counted as local. -/
def inspectModules (mods : Array Name) : IO (Array Json) := do
  Lean.initSearchPath (← Lean.findSysroot)
  let imports := mods.map fun m => ({ module := m : Lean.Import })
  let env ← Lean.importModules imports Options.empty (loadExts := true)
  let envPriv := env.setExporting false
  let mut modJsons : Array Json := #[]
  for modName in mods do
    let some modIdx := envPriv.getModuleIdx? modName
      | throw <| IO.userError s!"Module {modName} not found in environment"
    let constNames := envPriv.header.moduleData[modIdx.toNat]!.constNames
    let mut decls : Array (Name × ConstantInfo) := #[]
    for c in constNames do
      let some ci := envPriv.find? c
        | throw <| IO.userError s!"Missing constant {c} in {modName}"
      decls := decls.push (c, ci)
    let j ← inspectDecls envPriv modName.toString decls
    modJsons := modJsons.push j
  return modJsons

def runCoreMode (outPath : String) : IO Unit := do
  let coreMods : Array Name := #[
    `DPTheory.Defs,
    `DPTheory.Composition,
    `DPTheory.Mechanisms,
    `DPTheory.Information
  ]
  let modJsons ← inspectModules coreMods
  let out := Json.mkObj [("coreModules", Json.arr modJsons)]
  IO.FS.writeFile outPath (out.compress ++ "\n")
  IO.println s!"OK DPTheory Core ({coreMods.size} modules) -> {outPath}"

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  match args with
  | ["--core", outPath] =>
    runCoreMode outPath
  | ["--module", modName, outPath] =>
    let results ← inspectModules #[modName.toName]
    IO.FS.writeFile outPath (results[0]!.compress ++ "\n")
  | ["--file", filePath, modNameStr, outPath] =>
    runFileMode filePath modNameStr outPath
  | _ =>
    throw <| IO.userError "Usage:\n  dump_spec_env.lean --core <out.json>\n  dump_spec_env.lean --module <Module.Name> <out.json>\n  dump_spec_env.lean --file <file.lean> <Module.Name> <out.json>"
