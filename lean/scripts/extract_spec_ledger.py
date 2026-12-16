#!/usr/bin/env python3
"""
Automated Statement-Only SpecAudit Ledger Extractor & Renderer for DPTheory.

Directly invokes Lean 4's kernel/environment via `scripts/dump_spec_env.lean`
(ZERO docstrings, ZERO comments, ZERO regex paraphrasing on source prose) to extract:
  1. Per-module kernel audit metrics (file name, SHA-256, line count, exact total local
     declaration count, transitive axiom union, counts of sorry/axiom/opaque/unsafe/
     partial/extern/implemented_by).
  2. Exact kernel-elaborated raw Lean types (via `Lean.PrettyPrinter.ppExpr`) for:
     - Key domain / privacy / mechanism definitions (structures, inductives, Prop defs,
       mechanisms / measures / PMFs / risk & error definitions)
     - Top 15-25 headline theorems / lemmas / propositions / corollaries per module
     - All compiled non-vacuity witnesses
     - All negative-control / anti-gaming theorems
  3. Explicit coverage flags identifying modules missing compiled non-vacuity
     witnesses and/or negative-control refutations.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
PAPERS_DIR = REPO_ROOT / "DPTheory" / "Papers"
CORE_DIR = REPO_ROOT / "DPTheory"
SCRIPTS_DIR = REPO_ROOT / "scripts"
CACHE_DIR = SCRIPTS_DIR / ".cache"
LEAN_DUMPER = SCRIPTS_DIR / "dump_spec_env.lean"
LEDGER_MD = REPO_ROOT / "SPEC_LEDGER.md"
PER_PAPER_DIR = REPO_ROOT / "spec_ledger"

CORE_FILES = [
    ("DPTheory.Defs", CORE_DIR / "Defs.lean"),
    ("DPTheory.Composition", CORE_DIR / "Composition.lean"),
    ("DPTheory.Mechanisms", CORE_DIR / "Mechanisms.lean"),
    ("DPTheory.Information", CORE_DIR / "Information.lean"),
]

CORE_EXTRA_FILES = [
    ("DPTheory (root import)", REPO_ROOT / "DPTheory.lean"),
    ("DPTheory.Audit", CORE_DIR / "Audit.lean"),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SCHEMA_VERSION = 4

# --- Kernel-declaration classifiers (operate strictly on kernel Name + Expr type) ---

WITNESS_NAME_PAT = re.compile(
    r"(^|_)(witness|nonvac|nonvacuity|nonvacuous|non_vac)(_|$)|"
    r"_witness$|_nonvacuous$|_nontrivial$",
    re.I,
)

# Concrete existence and mechanism certificates without a witness naming convention.
CONCRETE_WITNESSES = {
    "DPTheory.AdaptiveMachineUnlearning.storage_realized",
    "DPTheory.AdaptiveMachineUnlearning.strict_tree_separation",
    "DPTheory.ExactContinualCountingConstants.concrete_both_privacy",
    "DPTheory.HeterogeneousUserDP.demoUpper",
    "DPTheory.HeterogeneousUserDP.demoVecUpper",
    "DPTheory.MultiEpoch.amplified_example",
    "DPTheory.MultiEpoch.adaptive_example",
}

WITNESS_HELPER_EXCLUDE = re.compile(
    r"^(hilbertWitness_|fejerWitnessJointPMF_|frobInner_.*hilbertWitness)",
    re.I,
)

NEGCTRL_NAME_PAT = re.compile(
    r"(^|_)(negcontrol|neg_control|neg_ctrl|negative_control|negControl|counterexample)(_|$)|"
    r"^negative_|^discontinuousZeroOne_valid_not_continuous$|"
    r"zero_measure_not_|"
    r"(deterministic|unnoised|noiseless|clairvoyant|unclipped|unfloored|unboosted|"
    r"unbounded_M2|plaintext|never_halting|bool_id).*(_not_|_fails_|_breaks_|_violates_|_leaks_)|"
    r"_not_prob(ApproxDP|PureDP|ZCDP|RDP|FDP|Measure)|"
    r"_not_(approxDP|pureDP|zcdp|rdp|fdp|shuffleDP|online|pac)|"
    r"_zcdp_zero_var$|"
    r"not_coreAdmitsPolySavings|"
    r"fails_ind_cpa|fails_dp|fails_all_dp|breaks_comp|"
    r"support_separation_fails_dp|objpert_unique_min_and_dp_failure|"
    r"decryptable_transcript_reveals_input|"
    r"fixed_dataset_not_pac_counterexample",
    re.I,
)

MATH_NEG_EXCLUDE = re.compile(
    r"^(exp_neg|ip_neg|dot_neg|abs_.*_neg|clipInt_.*_neg|discLap.*_neg|linLossNeg|sosWidth_neg)",
    re.I,
)

STRICT_HEADLINE_PAT = re.compile(
    r"(^|_)(theorem|thm|prop|proposition|corollary|cor|lemma_?\d|lem_?\d|remark\d|example\d|"
    r"main_theorem|headline_|end_to_end|endToEnd)(_|\d|$)",
    re.I,
)

SECONDARY_HEADLINE_PAT = re.compile(
    r"(lower_bound|upper_bound|separation|barrier|dichotomy|impossibility|impossible|"
    r"minimax|probApproxDP|probPureDP|probZCDP|probRDP|probFDP|approxDP|pureDP|"
    r"zcdp_tight|composition|contraction|quarterPower|hotelling|waterfilling|"
    r"staircase_.*_lower_bound|not_properly_learnable|implies_finite|admits_proper|"
    r"accuracy_on_good_event|simultaneous_calibration|explicit_sample_size|"
    r"phasedSGD1d_optimized|phasedSGD1d_adaptive_privacy|d2_zigzag_.*_barrier|"
    r"iterative_localization_telescope|boosted_restart_schedule|multilevel_estimator|"
    r"poly_round_comp_|exact_k_round_hybrid|bounded_class_k_round|abstract_class_poly|"
    r"horizontal_shift_threshold|uniform_mc_threshold|glmMechanism_probApproxDP|"
    r"wrappedGLMMechanism|preconditioner_.*_lower_bound|fixedLearnerTranscript|"
    r"arbTranscript_probApproxDP|learner_good_noise_accuracy|coreReducedMech_|"
    r"dpMFReleaseMech_probZCDP|dpMF_zcdp_|boostingMech_accuracy)",
    re.I,
)

KEY_DEF_NAME_PAT = re.compile(
    r"(Adj|DP|FDP|RDP|ZCDP|Privacy|Private|Mech|Alg|Protocol|Oracle|Learner|"
    r"Estimator|Release|Filter|Stream|Turnstile|Presence|Count|Event|Query|"
    r"Circuit|Observer|Tradeoff|Dist|Measure|PMF|Loss|Risk|Err|Conflict|"
    r"Packing|VCDim|Waterfill|Alloc|Fisher|CMI|Renyi|KL|ChiSq|TV|Entropy|"
    r"PABI|Poincare|Gibbs|Shuffle|LDP|Blackboard|Sequential|Staircase|"
    r"Huber|Smooth|Convex|Lipschitz|Subgrad|Spider|Peeled|GLM|Link|Safety|"
    r"SoS|Width|Scope|XOR|Hankel|Toeplitz|Causal|QRank|Matrix|Encoder|"
    r"Trunc|Detect|GSPPM|Sparse|Hotelling|Split|Synthetic|IPM|W1|Online|"
    r"Admissible|Valid|Feasible|Proper|Improper|Cover|Class|Transcript|Mask|"
    r"PanPrivacy|PanDP|Bucket|Median|Sketch)",
    re.I,
)

DPTHEORY_PRED_PAT = re.compile(
    r"DPTheory\.(ProbApproxDP|ProbPureDP|ProbZCDP|ProbRDP|ProbFDP|"
    r"ApproxDP|PureDP|ZCDP|RDP|FDP|EpsDeltaClose|HammingAdj|AddRemoveAdj|"
    r"tradeoffFn|renyiDiv|klDiv|chiSqDiv|tvProb)"
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def count_lines(path: Path) -> int:
    with path.open("rb") as f:
        return sum(1 for _ in f)


def discover_papers() -> list[tuple[str, Path]]:
    files = list(PAPERS_DIR.glob("*.lean"))

    def sort_key(p: Path) -> tuple[int, str]:
        return (0, p.name) if p.name.startswith("Paper") else (1, p.name)

    files.sort(key=sort_key)
    return [(f"DPTheory.Papers.{p.stem}", p) for p in files]


def run_core_extract(force: bool = False) -> dict[str, Any]:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    out_path = CACHE_DIR / "core.json"
    meta_hashes = {mod: sha256_file(p) for mod, p in CORE_FILES}
    if out_path.exists() and not force:
        try:
            data = json.loads(out_path.read_text())
            if (
                data.get("_fileHashes") == meta_hashes
                and data.get("schemaVersion") == SCHEMA_VERSION
                and "coreModules" in data
            ):
                return data
        except Exception:
            pass

    t0 = time.time()
    cmd = ["lake", "env", "lean", "--run", str(LEAN_DUMPER), "--core", str(out_path)]
    proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"Core extraction failed (rc={proc.returncode})")

    data = json.loads(out_path.read_text())
    data["schemaVersion"] = SCHEMA_VERSION
    data["_fileHashes"] = meta_hashes
    for mod_entry in data["coreModules"]:
        mod_name = mod_entry["module"]
        path = dict(CORE_FILES)[mod_name]
        mod_entry["fileName"] = str(path.relative_to(REPO_ROOT))
        mod_entry["sha256"] = meta_hashes[mod_name]
        mod_entry["lineCount"] = count_lines(path)
    out_path.write_text(json.dumps(data))
    print(f"[extracted] DPTheory Core in {time.time() - t0:.1f}s", flush=True)
    return data


def extract_one_paper(mod_name: str, path: Path, force: bool = False) -> dict[str, Any]:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    out_path = CACHE_DIR / f"{path.stem}.json"
    file_hash = sha256_file(path)
    line_count = count_lines(path)

    if out_path.exists() and not force:
        try:
            data = json.loads(out_path.read_text())
            if data.get("sha256") == file_hash and data.get("schemaVersion") == SCHEMA_VERSION:
                return data
        except Exception:
            pass

    t0 = time.time()
    cmd = [
        "lake",
        "env",
        "lean",
        "--run",
        str(LEAN_DUMPER),
        "--module",
        mod_name,
        str(out_path),
    ]
    proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True)
    dt = time.time() - t0
    if proc.returncode != 0:
        print(f"[ERROR] {path.name} failed after {dt:.1f}s", file=sys.stderr)
        print(proc.stdout[-2000:], file=sys.stderr)
        print(proc.stderr[-2000:], file=sys.stderr)
        raise RuntimeError(f"Extraction failed for {path.name} (rc={proc.returncode})")

    data = json.loads(out_path.read_text())
    data["schemaVersion"] = SCHEMA_VERSION
    data["fileName"] = path.name
    data["relPath"] = str(path.relative_to(REPO_ROOT))
    data["sha256"] = file_hash
    data["lineCount"] = line_count
    data["extractSeconds"] = round(dt, 2)
    out_path.write_text(json.dumps(data))
    print(
        f"[extracted] {path.name}: {line_count} lines, "
        f"{data['totalLocalDecls']} local decls ({data['userVisibleDecls']} user-visible) "
        f"in {dt:.1f}s",
        flush=True,
    )
    return data


def load_or_extract_all(
    papers: list[tuple[str, Path]],
    force: bool = False,
    max_workers: int = 2,
    render_only: bool = False,
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    if render_only:
        core_data = json.loads((CACHE_DIR / "core.json").read_text())
        ordered = [json.loads((CACHE_DIR / f"{p.stem}.json").read_text()) for _, p in papers]
        return core_data, ordered

    core_data = run_core_extract(force=force)
    small_papers = [(m, p) for m, p in papers if p.stat().st_size < 900_000]
    large_papers = [(m, p) for m, p in papers if p.stat().st_size >= 900_000]

    results_by_name: dict[str, dict[str, Any]] = {}
    if small_papers:
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            futs = {
                pool.submit(extract_one_paper, m, p, force): p.name
                for m, p in small_papers
            }
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                results_by_name[res["fileName"]] = res

    for m, p in large_papers:
        res = extract_one_paper(m, p, force=force)
        results_by_name[res["fileName"]] = res

    ordered = [results_by_name[p.name] for _, p in papers]
    return core_data, ordered


# --- Classification & Formatting ---


def short_name(decl: dict[str, Any]) -> str:
    return decl["name"].split(".")[-1]


def ends_in_prop_str(type_str: str) -> bool:
    s = type_str.strip()
    return s == "Prop" or s.endswith("→ Prop") or s.endswith("-> Prop")


def is_neg_control(decl: dict[str, Any]) -> bool:
    if decl["kind"] != "theorem" or decl["isPrivate"]:
        return False
    sn = short_name(decl)
    if MATH_NEG_EXCLUDE.search(sn):
        return False
    if any(tok in sn.lower() for tok in ("negcontrol", "neg_control", "neg_ctrl", "negative_control")):
        return True
    if re.search(r"(_rejected|Rejected)$|^reject(_|[A-Z])", sn):
        return True
    if sn in {"zeroFails", "identityFails", "futureFails", "tree_not_conditional",
              "input_independent_fails", "two_copy_public_only_fails"}:
        return True
    return bool(NEGCTRL_NAME_PAT.search(sn))


def is_nonvac_witness(decl: dict[str, Any]) -> bool:
    if decl["kind"] != "theorem" or decl["isPrivate"]:
        return False
    if is_neg_control(decl):
        return False
    sn = short_name(decl)
    if WITNESS_HELPER_EXCLUDE.search(sn):
        return False
    return (decl["name"] in CONCRETE_WITNESSES or sn.endswith(("Witness", "Nonvacuous"))
            or bool(WITNESS_NAME_PAT.search(sn)))


def classify_module_decls(mod: dict[str, Any]) -> dict[str, Any]:
    decls = sorted(
        (d for d in mod["decls"] if not d.get("isCompilerGenerated", False)),
        key=lambda x: (x["line"] if x["line"] is not None else 10**9, x["name"]),
    )
    by_raw = {d["rawName"]: d for d in decls}
    public_decls = [d for d in decls if not d["isPrivate"]]

    witnesses = [d for d in public_decls if is_nonvac_witness(d)]
    neg_controls = [d for d in public_decls if is_neg_control(d)]
    special_raw = {d["rawName"] for d in witnesses} | {d["rawName"] for d in neg_controls}

    # Headline theorems: rank all public theorems (excluding witnesses & neg_controls)
    cand_thms = [
        d for d in public_decls if d["kind"] == "theorem" and d["rawName"] not in special_raw
    ]

    def thm_score(d: dict[str, Any]) -> float:
        sn = short_name(d)
        t = d["type"]
        score = 0.0
        if re.search(r"(^|_)(theorem|thm)(_|\d|$)", sn, re.I):
            score += 500.0
        elif re.search(r"(^|_)(corollary|cor|main_theorem|headline_)(_|\d|$)", sn, re.I):
            score += 420.0
        elif re.search(r"(^|_)(proposition|prop)(_|\d|$)", sn, re.I):
            score += 360.0
        elif re.search(r"(^|_)(lemma_?\d|lem_?\d|remark\d|example\d)", sn, re.I):
            score += 260.0
        elif STRICT_HEADLINE_PAT.search(sn):
            score += 240.0

        if SECONDARY_HEADLINE_PAT.search(sn):
            score += 220.0
        if DPTHEORY_PRED_PAT.search(t):
            score += 120.0
        # Penalize trivial measurability / probability-measure / helper algebra lemmas
        if re.match(r"^(measurable_|aemeasurable_|isProbabilityMeasure_|inst|.*_nonneg$|.*_pos$|.*_zero$|.*_props$)", sn):
            score -= 200.0
        # Reward rich statements (logarithmic / capped)
        score += min(len(t), 2500) / 15.0
        return score

    scored = sorted(cand_thms, key=thm_score, reverse=True)
    # Keep top 20 (or up to 24 if strongly titled theorems exceed 20)
    strong_count = sum(1 for d in scored if thm_score(d) >= 400.0)
    target_n = min(max(20, min(strong_count, 24)), len(scored))
    headline_raw_set = {d["rawName"] for d in scored[:target_n]}
    headlines = [d for d in cand_thms if d["rawName"] in headline_raw_set]

    # Exact kernel transitive local def/structure/inductive/abbrev dependencies
    # of every headline theorem, witness, and negative control (ZERO cap).
    headline_trans_raw: set[str] = set()
    for d in headlines:
        headline_trans_raw.update(d.get("transitiveLocalDefRawRefs", []))

    special_trans_raw: set[str] = set()
    for d in witnesses + neg_controls:
        special_trans_raw.update(d.get("transitiveLocalDefRawRefs", []))

    # Seed key definitions: all structures, inductives, Prop-valued defs/abbrevs,
    # mechanism/measure/PMF/key domain defs, PLUS all transitive dependencies of
    # headline theorems, witnesses, and negative controls — with NO arbitrary cap.
    key_def_raw: set[str] = set()
    for d in public_decls:
        if d["kind"] in ("structure", "inductive", "def", "abbrev") and not d.get("isInstance", False) and not d.get("isProofDef", False):
            sn = short_name(d)
            t = d["type"]
            must_keep = (
                d["kind"] in ("structure", "inductive")
                or ends_in_prop_str(t)
                or "MeasureTheory.Measure" in t
                or "PMF " in t
                or bool(DPTHEORY_PRED_PAT.search(t))
                or bool(KEY_DEF_NAME_PAT.search(sn))
            )
            if must_keep:
                key_def_raw.add(d["rawName"])

    # Always pull in EVERY local def/structure/inductive/abbrev transitively referenced
    # by any headline theorem, witness, or negative control (even if private or helper-named).
    key_def_raw |= headline_trans_raw
    key_def_raw |= special_trans_raw

    # Close key_def_raw transitively so every definition shown in Section 1 also has
    # every local helper definition it depends on shown in Section 1.
    queue = list(key_def_raw)
    while queue:
        rn = queue.pop()
        decl = by_raw.get(rn)
        if decl is None:
            continue
        for dep in decl.get("transitiveLocalDefRawRefs", []):
            if dep not in key_def_raw and dep in by_raw:
                key_def_raw.add(dep)
                queue.append(dep)

    key_defs = [d for d in decls if d["rawName"] in key_def_raw]

    # Verify zero omitted transitive headline / witness / neg-control dependencies
    included_raw = {d["rawName"] for d in key_defs}
    missing_headline_raw = sorted(r for r in headline_trans_raw if r not in included_raw)
    missing_special = sorted(special_trans_raw - included_raw)
    if missing_special:
        raise RuntimeError(f"Module {mod['module']} omitted witness/control defs: {missing_special}")
    if missing_headline_raw:
        raise RuntimeError(
            f"Module {mod['module']} omitted transitive headline local defs: {missing_headline_raw}"
        )

    shown_raw = included_raw | headline_raw_set | special_raw
    remaining_public = [d for d in public_decls if d["rawName"] not in shown_raw]
    private_decls = [d for d in decls if d["isPrivate"]]

    return {
        "key_defs": key_defs,
        "headlines": headlines,
        "witnesses": witnesses,
        "neg_controls": neg_controls,
        "remaining_public": remaining_public,
        "private_decls": private_decls,
        "all_public": public_decls,
        "headline_trans_def_count": len(headline_trans_raw),
        "missing_headline_def_count": len(missing_headline_raw),
    }


def witness_audit_status(witnesses: list[dict[str, Any]], neg_controls: list[dict[str, Any]]) -> str:
    w, n = len(witnesses), len(neg_controls)
    if w > 0 and n > 0:
        return "PASS (Witness + NegCtrl)"
    if w == 0 and n > 0:
        return "FLAG: MISSING WITNESSES"
    if w > 0 and n == 0:
        return "FLAG: MISSING NEG-CONTROLS"
    return "FLAG: MISSING BOTH"


def format_decl_block(d: dict[str, Any], include_value: bool = True) -> str:
    lines: list[str] = []
    loc = f"L{d['line']}" if d["line"] is not None else "L?"
    kind_label = f"private {d['kind']}" if d.get("isPrivate") else d["kind"]
    lines.append(f"### `{d['name']}` (`{kind_label}`, {loc})")
    lines.append("")
    lines.append("```lean")
    if d["kind"] == "structure":
        if d.get("fields"):
            lines.append(f"structure {d['name']} : {d['type']} where")
            for f in d["fields"]:
                lines.append(f"  .{f['field']} : {f['type']}")
        else:
            lines.append(f"structure {d['name']} : {d['type']}")
    elif d["kind"] == "inductive":
        lines.append(f"inductive {d['name']} : {d['type']}")
        if d.get("ctors"):
            for c in d["ctors"]:
                lines.append(f"  | {c['ctor']} : {c['type']}")
    elif d["kind"] in ("def", "abbrev"):
        lines.append(f"{d['kind']} {d['name']} :")
        lines.append(d["type"])
        if include_value and d.get("value"):
            lines.append(":=")
            lines.append(d["value"])
    else:
        lines.append(f"{d['kind']} {d['name']} :")
        lines.append(d["type"])
    lines.append("```")
    lines.append("")
    return "\n".join(lines)


def render_module_metadata_table(mod: dict[str, Any], cls: dict[str, Any]) -> str:
    ax_list = ", ".join(f"`{a}`" for a in mod["axiomsUnion"]) if mod["axiomsUnion"] else "(none)"
    ax_ok = set(mod["axiomsUnion"]).issubset(ALLOWED_AXIOMS) and len(mod["disallowedAxioms"]) == 0
    ht_cnt = cls["headline_trans_def_count"]
    ht_miss = cls["missing_headline_def_count"]
    rows = [
        ("File", f"`{mod.get('relPath', mod.get('fileName', mod['module']))}`"),
        ("Module", f"`{mod['module']}`"),
        ("SHA-256", f"`{mod['sha256']}`"),
        ("Line Count", f"{mod['lineCount']:,}"),
        ("Total Local Kernel Declarations", f"{mod['totalLocalDecls']:,}"),
        ("User-Visible Declarations", f"{mod['userVisibleDecls']:,} ({len(cls['all_public'])} public, {len(cls['private_decls'])} private)"),
        ("Transitive Axioms Union", f"{ax_list} ({'OK ⊆ {propext, Classical.choice, Quot.sound}' if ax_ok else 'DISALLOWED AXIOMS DETECTED'})"),
        ("`sorry` (`sorryAx`)", str(mod["sorryCount"])),
        ("Custom `axiom`", str(mod["customAxiomCount"])),
        ("`opaque`", str(mod["opaqueCount"])),
        ("`unsafe` (user / compiler `ctorIdx._impl`)", f"{mod['userUnsafeCount']} / {mod['genUnsafeCount']}"),
        ("`partial` (user / compiler `_unsafe_rec`)", f"{mod['userPartialCount']} / {mod['genPartialCount']}"),
        ("`extern`", str(mod["externCount"])),
        ("`implemented_by` (user / compiler `ctorIdx`)", f"{mod['userImplementedByCount']} / {mod['genImplementedByCount']}"),
        ("Headline Transitive Local Defs Included", f"{ht_cnt - ht_miss} / {ht_cnt} (0 omitted)" if ht_miss == 0 else f"{ht_cnt - ht_miss} / {ht_cnt} ({ht_miss} OMITTED)"),
        ("Compiled Non-Vacuity Witnesses", str(len(cls["witnesses"]))),
        ("Negative-Control / Anti-Gaming Theorems", str(len(cls["neg_controls"]))),
        ("Witness / Neg-Control Gate", f"**{witness_audit_status(cls['witnesses'], cls['neg_controls'])}**"),
    ]
    out = ["| Kernel Metric | Value |", "|---|---|"]
    for k, v in rows:
        out.append(f"| {k} | {v} |")
    return "\n".join(out)


def render_paper_ledger(mod: dict[str, Any]) -> tuple[str, dict[str, Any]]:
    cls = classify_module_decls(mod)
    parts: list[str] = []
    parts.append(f"# Kernel SpecAudit Ledger: `{mod['fileName']}`")
    parts.append("")
    parts.append(
        "> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via "
        "`scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). "
        "Zero source comments, zero docstrings, zero prose paraphrasing. "
        "Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` "
        "closure for all headline theorems, witnesses, and negative controls (no definition cap)."
    )
    parts.append("")
    parts.append("## 0. Kernel Integrity & Axiom Metrics")
    parts.append("")
    parts.append(render_module_metadata_table(mod, cls))
    parts.append("")

    parts.append(f"## 1. Key Definitions & Transitive Headline Dependencies ({len(cls['key_defs'])})")
    parts.append("")
    if cls["key_defs"]:
        for d in cls["key_defs"]:
            parts.append(format_decl_block(d, include_value=True))
    else:
        parts.append("_None._\n")

    parts.append(f"## 2. Headline Theorems / Lemmas / Propositions / Corollaries ({len(cls['headlines'])})")
    parts.append("")
    for d in cls["headlines"]:
        parts.append(format_decl_block(d, include_value=False))

    parts.append(f"## 3. Compiled Non-Vacuity Witnesses ({len(cls['witnesses'])})")
    parts.append("")
    if cls["witnesses"]:
        for d in cls["witnesses"]:
            parts.append(format_decl_block(d, include_value=False))
    else:
        parts.append("**NONE FOUND IN KERNEL ENVIRONMENT — FLAGGED FOR SPECAUDIT WITNESS-ADDITION PASS.**\n")

    parts.append(f"## 4. Negative-Control / Anti-Gaming Theorems ({len(cls['neg_controls'])})")
    parts.append("")
    if cls["neg_controls"]:
        for d in cls["neg_controls"]:
            parts.append(format_decl_block(d, include_value=False))
    else:
        parts.append("**NONE FOUND IN KERNEL ENVIRONMENT — FLAGGED FOR SPECAUDIT NEGATIVE-CONTROL PASS.**\n")

    parts.append(f"## 5. Index of Remaining Public Declarations ({len(cls['remaining_public'])})")
    parts.append("")
    if cls["remaining_public"]:
        parts.append("| Line | Kind | Declaration |")
        parts.append("|---:|---|---|")
        for d in cls["remaining_public"]:
            loc = f"L{d['line']}" if d["line"] is not None else "L?"
            parts.append(f"| {loc} | `{d['kind']}` | `{d['name']}` |")
        parts.append("")
    else:
        parts.append("_None._\n")

    return "\n".join(parts), cls


def render_core_ledger(core_data: dict[str, Any]) -> tuple[str, list[dict[str, Any]]]:
    parts: list[str] = []
    parts.append("# Kernel SpecAudit Ledger: `DPTheory` Core")
    parts.append("")
    parts.append(
        "> Auto-generated directly from compiled Lean 4.37.0 `.olean` kernel environments via "
        "`scripts/dump_spec_env.lean` (`Lean.importModules` + `Lean.PrettyPrinter.ppExpr`). "
        "Zero source comments, zero docstrings, zero prose paraphrasing. "
        "Includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure (no definition cap)."
    )
    parts.append("")

    core_cls_list = []
    for mod in core_data["coreModules"]:
        cls = classify_module_decls(mod)
        core_cls_list.append(cls)
        parts.append(f"## Module `{mod['module']}` (`{mod['fileName']}`)")
        parts.append("")
        parts.append(render_module_metadata_table(mod, cls))
        parts.append("")
        parts.append(f"### Key Definitions & Transitive Headline Dependencies ({len(cls['key_defs'])})")
        parts.append("")
        for d in cls["key_defs"]:
            parts.append(format_decl_block(d, include_value=True))
        parts.append(f"### Headline Theorems ({len(cls['headlines'])})")
        parts.append("")
        for d in cls["headlines"]:
            parts.append(format_decl_block(d, include_value=False))
        if cls["witnesses"]:
            parts.append(f"### Built-in Non-Vacuity Witnesses ({len(cls['witnesses'])})")
            parts.append("")
            for d in cls["witnesses"]:
                parts.append(format_decl_block(d, include_value=False))
        if cls["neg_controls"]:
            parts.append(f"### Built-in Negative Controls ({len(cls['neg_controls'])})")
            parts.append("")
            for d in cls["neg_controls"]:
                parts.append(format_decl_block(d, include_value=False))

    return "\n".join(parts), core_cls_list


def render_master_ledger(
    core_data: dict[str, Any],
    core_cls_list: list[dict[str, Any]],
    papers: list[dict[str, Any]],
    paper_cls_list: list[dict[str, Any]],
) -> str:
    paper_count = len(papers)
    core_mods = core_data["coreModules"]
    core_lines = sum(m["lineCount"] for m in core_mods)
    core_local = sum(m["totalLocalDecls"] for m in core_mods)
    core_vis = sum(m["userVisibleDecls"] for m in core_mods)
    core_extra_lines = sum(count_lines(p) for _, p in CORE_EXTRA_FILES if p.exists())

    papers_lines = sum(m["lineCount"] for m in papers)
    papers_local = sum(m["totalLocalDecls"] for m in papers)
    papers_vis = sum(m["userVisibleDecls"] for m in papers)

    grand_lines_4core = core_lines + papers_lines
    grand_lines_allcore = core_lines + core_extra_lines + papers_lines
    grand_local = core_local + papers_local
    grand_vis = core_vis + papers_vis

    all_mods = core_mods + papers
    def metrics(mods: list[dict[str, Any]]) -> tuple[str, str]:
        axes = sorted({ax for m in mods for ax in m["axiomsUnion"]})
        fields = ("sorryCount", "customAxiomCount", "opaqueCount", "userUnsafeCount",
                  "userPartialCount", "externCount", "userImplementedByCount")
        counts = " / ".join(str(sum(m[k] for m in mods)) for k in fields)
        return "{" + ", ".join(f"`{a}`" for a in axes) + "}", counts

    tot_g_unsafe = sum(m["genUnsafeCount"] for m in all_mods)
    tot_g_partial = sum(m["genPartialCount"] for m in all_mods)
    tot_g_impl = sum(m["genImplementedByCount"] for m in all_mods)
    tot_disallowed = sum(len(m["disallowedAxioms"]) for m in all_mods)

    tot_wit = sum(len(c["witnesses"]) for c in paper_cls_list)
    tot_neg = sum(len(c["neg_controls"]) for c in paper_cls_list)
    tot_core_neg = sum(len(c["neg_controls"]) for c in core_cls_list)
    tot_omitted_ht_defs = sum(c["missing_headline_def_count"] for c in core_cls_list + paper_cls_list)
    tot_ht_defs = sum(c["headline_trans_def_count"] for c in core_cls_list + paper_cls_list)
    full_pass_cnt = sum(1 for c in paper_cls_list if len(c["witnesses"]) > 0 and len(c["neg_controls"]) > 0)
    partial_cnt = sum(1 for c in paper_cls_list if (len(c["witnesses"]) == 0) != (len(c["neg_controls"]) == 0))
    missing_both_cnt = sum(1 for c in paper_cls_list if len(c["witnesses"]) == 0 and len(c["neg_controls"]) == 0)

    parts: list[str] = []
    parts.append("# `DPTheory` Automated Statement-Only Kernel SpecAudit Ledger")
    parts.append("")
    parts.append(
        "> Generated strictly from the Lean 4.37.0 kernel environment via "
        "`scripts/extract_spec_ledger.py` + `scripts/dump_spec_env.lean` "
        "(`Lean.importModules` + `Lean.PrettyPrinter.ppExpr` + `Lean.collectAxioms`). "
        "Zero docstrings, zero source comments, zero prose paraphrasing. "
        "Includes full kernel-computed transitive local `def`/`structure`/`inductive`/`abbrev` closure "
        "for all headline theorems, witnesses, and negative controls (no definition cap). "
        f"Covers all {paper_count} paper modules "
        "plus `DPTheory` Core (`Defs`, `Composition`, `Mechanisms`, `Information`)."
    )
    parts.append("")
    parts.append("## 1. Grand Totals & Kernel Integrity Gate")
    parts.append("")
    parts.append("| Scope | Modules | Lines | Local Kernel Decls | User-Visible Decls | Transitive Axioms Union | `sorry` / `axiom` / `opaque` / user `unsafe` / user `partial` / `extern` / user `implemented_by` |")
    parts.append("|---|---:|---:|---:|---:|---|---|")
    core_axes, core_counts = metrics(core_mods)
    paper_axes, paper_counts = metrics(papers)
    axes, counts = metrics(all_mods)
    parts.append(
        f"| `DPTheory` Core (4 library modules) | 4 | {core_lines:,} | {core_local:,} | {core_vis:,} | "
        f"{core_axes} | `{core_counts}` |"
    )
    parts.append(
        f"| {paper_count} Paper Modules | {paper_count} | {papers_lines:,} | {papers_local:,} | "
        f"{papers_vis:,} | {paper_axes} | `{paper_counts}` |"
    )
    parts.append(
        f"| **Grand Total (Core 4 + {paper_count} Papers)** | **{len(all_mods)}** | **{grand_lines_4core:,}** | "
        f"**{grand_local:,}** | **{grand_vis:,}** | **{axes}** | **`{counts}`** |"
    )
    parts.append("")
    parts.append(
        f"- Additional root/audit Core files: `DPTheory.lean` ({count_lines(REPO_ROOT / 'DPTheory.lean')} lines) + "
        f"`DPTheory/Audit.lean` ({count_lines(CORE_DIR / 'Audit.lean')} lines) = {core_extra_lines} lines "
        f"(total lines including root/audit: **{grand_lines_allcore:,}**)."
    )
    parts.append(
        f"- Disallowed axioms across all {grand_local:,} local kernel declarations: **{tot_disallowed}**."
    )
    parts.append(
        f"- Transitive local `def`/`structure`/`inductive`/`abbrev` closure across all {len(all_mods)} modules: "
        f"**{tot_ht_defs - tot_omitted_ht_defs:,} / {tot_ht_defs:,}** headline-referenced local definitions expanded in full "
        f"(**{tot_omitted_ht_defs}** omitted; 50-def cap removed)."
    )
    parts.append(
        f"- Compiler-generated helpers verified and axiom-checked: "
        f"{tot_g_unsafe} `ctorIdx._impl` (`unsafe`), {tot_g_impl} `ctorIdx` (`implemented_by`), "
        f"{tot_g_partial} `_unsafe_rec` (`partial` for safe recursive defs)."
    )
    parts.append(
        f"- Witness / Negative-Control Coverage across {paper_count} papers: "
        f"**{full_pass_cnt}/{paper_count}** PASS (both compiled witnesses & negative controls), "
        f"**{partial_cnt}/{paper_count}** PARTIAL, "
        f"**{missing_both_cnt}/{paper_count}** MISSING BOTH "
        f"({tot_wit} compiled witnesses + {tot_neg} paper negative controls; +{tot_core_neg} Core negative controls = {tot_neg + tot_core_neg} total)."
    )
    parts.append("")

    parts.append("## 2. `DPTheory` Core Modules")
    parts.append("")
    parts.append(
        "Full kernel-elaborated definitions and theorem types: [`spec_ledger/DPTheory_Core.md`](spec_ledger/DPTheory_Core.md)"
    )
    parts.append("")
    parts.append("| Module | File | SHA-256 (12) | Lines | Local Decls | Public | Key+Trans Defs | Axioms OK | `sorry`/`ax`/`opq`/`uUns`/`uPar`/`ext`/`uImp` | NegCtrls |")
    parts.append("|---|---|---|---:|---:|---:|---:|:---:|---|---:|")
    for m, c in zip(core_mods, core_cls_list):
        ok = "YES" if set(m["axiomsUnion"]).issubset(ALLOWED_AXIOMS) and not m["disallowedAxioms"] else "FAIL"
        zeros = f"`{m['sorryCount']}/{m['customAxiomCount']}/{m['opaqueCount']}/{m['userUnsafeCount']}/{m['userPartialCount']}/{m['externCount']}/{m['userImplementedByCount']}`"
        parts.append(
            f"| `{m['module']}` | `{m['fileName']}` | `{m['sha256'][:12]}` | {m['lineCount']:,} | "
            f"{m['totalLocalDecls']:,} | {len(c['all_public'])} | {len(c['key_defs'])} | {ok} | {zeros} | {len(c['neg_controls'])} |"
        )
    parts.append("")

    parts.append(f"## 3. All {paper_count} Paper Modules")
    parts.append("")
    parts.append("| # | File | SHA-256 (12) | Lines | Local Decls | Key+Trans Defs | Headlines | Witnesses | NegCtrls | Compiler Helpers (`uns`/`par`/`imp`) | SpecAudit Witness Gate | Per-Paper Ledger |")
    parts.append("|---:|---|---|---:|---:|---:|---:|---:|---:|---|---|---|")
    for idx, (m, c) in enumerate(zip(papers, paper_cls_list), 1):
        stem = Path(m["fileName"]).stem
        status = witness_audit_status(c["witnesses"], c["neg_controls"])
        comp = f"`{m['genUnsafeCount']}/{m['genPartialCount']}/{m['genImplementedByCount']}`"
        parts.append(
            f"| {idx} | `{m['fileName']}` | `{m['sha256'][:12]}` | {m['lineCount']:,} | "
            f"{m['totalLocalDecls']:,} | {len(c['key_defs'])} | {len(c['headlines'])} | "
            f"{len(c['witnesses'])} | {len(c['neg_controls'])} | {comp} | **{status}** | "
            f"[`spec_ledger/{stem}.md`](spec_ledger/{stem}.md) |"
        )
    parts.append("")

    parts.append("## 4. Compiled Non-Vacuity Witness & Negative-Control Matrix (Explicit Flags)")
    parts.append("")
    parts.append("Counts use public kernel theorem names, including explicitly listed concrete "
                 "certificates in `scripts/extract_spec_ledger.py`. The gate checks presence only.")
    parts.append("")
    parts.append("| File | Gate | Compiled Non-Vacuity Witnesses (Kernel Names) | Negative-Control / Anti-Gaming Theorems (Kernel Names) |")
    parts.append("|---|---|---|---|")
    for m, c in zip(papers, paper_cls_list):
        status = witness_audit_status(c["witnesses"], c["neg_controls"])
        w_names = ", ".join(f"`{short_name(d)}`" for d in c["witnesses"]) if c["witnesses"] else "**NONE**"
        n_names = ", ".join(f"`{short_name(d)}`" for d in c["neg_controls"]) if c["neg_controls"] else "**NONE**"
        parts.append(f"| `{m['fileName']}` | **{status}** | {w_names} | {n_names} |")
    parts.append("")

    parts.append("## 5. Explicit Action Flags for SpecAudit Witness / Negative-Control Pass")
    parts.append("")
    flagged_both = [m["fileName"] for m, c in zip(papers, paper_cls_list) if len(c["witnesses"]) == 0 and len(c["neg_controls"]) == 0]
    flagged_wit = [m["fileName"] for m, c in zip(papers, paper_cls_list) if len(c["witnesses"]) == 0 and len(c["neg_controls"]) > 0]
    flagged_neg = [m["fileName"] for m, c in zip(papers, paper_cls_list) if len(c["witnesses"]) > 0 and len(c["neg_controls"]) == 0]
    flagged_thin = [m["fileName"] for m, c in zip(papers, paper_cls_list) if len(c["witnesses"]) == 1 and len(c["neg_controls"]) > 0]
    fmt_list = lambda xs: ", ".join(f"`{f}`" for f in xs) if xs else "**NONE (0 modules)**"
    parts.append(f"- **MISSING BOTH (`0` explicit compiled witnesses, `0` negative controls)**: {fmt_list(flagged_both)}")
    parts.append(f"- **MISSING EXPLICIT WITNESSES (`0` explicit `witness_*`/`nonvac_*`, has negative controls)**: {fmt_list(flagged_wit)}")
    parts.append(f"- **MISSING NEGATIVE CONTROLS (`0` negative controls, has witnesses)**: {fmt_list(flagged_neg)}")
    parts.append(f"- **THIN WITNESS COVERAGE (`1` witness only)**: {fmt_list(flagged_thin)}")
    parts.append("")

    return "\n".join(parts)


def render_all(core_data: dict[str, Any], papers: list[dict[str, Any]]) -> None:
    PER_PAPER_DIR.mkdir(parents=True, exist_ok=True)

    core_md, core_cls_list = render_core_ledger(core_data)
    core_out = PER_PAPER_DIR / "DPTheory_Core.md"
    core_out.write_text(core_md)

    paper_cls_list = []
    for mod in papers:
        md, cls = render_paper_ledger(mod)
        paper_cls_list.append(cls)
        stem = Path(mod["fileName"]).stem
        (PER_PAPER_DIR / f"{stem}.md").write_text(md)

    master_md = render_master_ledger(core_data, core_cls_list, papers, paper_cls_list)
    LEDGER_MD.write_text(master_md)
    print(f"Wrote {LEDGER_MD} ({len(master_md):,} bytes) + {len(papers) + 1} files under {PER_PAPER_DIR}/")


def main() -> None:
    parser = argparse.ArgumentParser(description="Extract and render Lean 4 kernel SpecAudit ledger.")
    parser.add_argument("--force", action="store_true", help="Ignore cached JSON and re-extract.")
    parser.add_argument("--workers", type=int, default=2, help="Parallel workers for <900KB papers.")
    parser.add_argument("--extract-only", action="store_true", help="Only extract JSON cache.")
    parser.add_argument("--render-only", action="store_true", help="Render markdown from existing JSON cache.")
    args = parser.parse_args()

    papers = discover_papers()
    if len(papers) != 40:
        raise RuntimeError(f"Expected 40 papers, found {len(papers)}: {[p.name for _, p in papers]}")

    if not args.render_only:
        # Never attach current source hashes to stale compiled declarations.
        subprocess.run(["lake", "build", "--no-build"], cwd=REPO_ROOT, check=True,
                       stdout=subprocess.DEVNULL)
    core_data, paper_data = load_or_extract_all(
        papers, force=args.force, max_workers=args.workers, render_only=args.render_only
    )
    modules = core_data["coreModules"] + paper_data
    for (name, path), mod in zip(CORE_FILES + papers, modules, strict=True):
        if mod["module"] != name or mod["sha256"] != sha256_file(path):
            raise RuntimeError(f"Stale or mismatched ledger entry for {name}")
        if (mod["sorryCount"] or mod["customAxiomCount"] or mod["disallowedAxioms"]
                or not set(mod["axiomsUnion"]).issubset(ALLOWED_AXIOMS)):
            raise RuntimeError(f"Kernel axiom gate failed for {name}")
    if args.extract_only:
        print("Extraction complete (--extract-only).", flush=True)
        return
    render_all(core_data, paper_data)


if __name__ == "__main__":
    main()
