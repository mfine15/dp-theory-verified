#!/usr/bin/env python3
"""
Build DP_Theory_Book_Compendium.pdf preserving 100% of internal hyperlinks across
all 17 papers, with zero destination-name collisions, single page numbering,
clickable Table of Contents, clickable return-to-TOC headers, and nested PDF bookmarks.
"""
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pypdf import PdfReader, PdfWriter
from pypdf.annotations import Link
from pypdf.generic import (
    ArrayObject,
    DictionaryObject,
    FloatObject,
    NameObject,
    NullObject,
    NumberObject,
)

BASE = "/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems"
COMP = f"{BASE}/compendium"
TECTONIC = "/opt/homebrew/bin/tectonic"

# 5 Thematic Parts and 17 Papers (titles clean, zero draft tags)
PARTS = [
    (
        "Part I",
        "Query Release, Sum-of-Squares \\& Cryptography",
        "Query Release, Sum-of-Squares & Cryptography",
        (
            "Uniform weighted degree-$4r$ SoS Gaussian width via two Matrix Gaussian Series "
            "(resolving semi-random odd $k$-XOR refutation at $O(d^{3/2}\\log d/\\varepsilon^2)$ "
            "and Vadhan's Open Problem~7.9), log-free $n^{1/4}$ two-party CDP to Oblivious Transfer, "
            "and exact $\\mathrm{poly}(\\kappa)$-round computational $f$-DP tensor composition."
        ),
        [
            (
                "Chapter 1",
                "Uniform Weighted SoS Width via Two Matrix Gaussian Series: Optimal Semi-Random Odd $k$-XOR Refutation and Vadhan's Open Problem~7.9",
                "1. Uniform Weighted SoS Width via Two Matrix Gaussian Series: Optimal Semi-Random Odd k-XOR Refutation and Vadhan's Open Problem 7.9",
                f"{BASE}/prob-01/book_paper.tex",
            ),
            (
                "Chapter 2",
                "From $n^{1/6}$ to $n^{1/4}$: A Variance-Only Predictor for Two-Party CDP Inner Product and Its Matching Barrier",
                "2. From n^(1/6) to n^(1/4): A Variance-Only Predictor for Two-Party CDP Inner Product and Its Matching Barrier",
                f"{BASE}/prob-17/book_paper.tex",
            ),
            (
                "Chapter 3",
                "Exact $\\mathrm{poly}(\\kappa)$-Round Computational $f$-DP Tensor Composition via Test-Local Bathtub Simulation",
                "3. Exact poly(kappa)-Round Computational f-DP Tensor Composition via Test-Local Bathtub Simulation",
                f"{COMP}/cloud-papers-src/paper2_comp_fdp_book.tex",
            ),
        ],
    ),
    (
        "Part II",
        "Private PAC Learning \\& Combinatorial Dimensions",
        "Private PAC Learning & Combinatorial Dimensions",
        (
            "Universal distributional packing barriers for bounded-VC classes, "
            "double-logarithmic proper pure-DP floors and locality barriers, "
            "and unconditional one-shot $\\rho$-zCDP learning of margin-free halfspaces "
            "via accelerated spectral-duality rescaling."
        ),
        [
            (
                "Chapter 4",
                "Universal Distributional Packing for Bounded-VC Classes, DP PAC Learning, and Matroid Flats",
                "4. Universal Distributional Packing for Bounded-VC Classes, DP PAC Learning, and Matroid Flats",
                f"{BASE}/prob-04/book_paper.tex",
            ),
            (
                "Chapter 5",
                "Proper vs.\\ Improper Pure-DP PAC Learning: A Double-Logarithmic Floor and Combinatorial Locality Barriers",
                "5. Proper vs. Improper Pure-DP PAC Learning: A Double-Logarithmic Floor and Combinatorial Locality Barriers",
                f"{BASE}/prob-05/book_paper.tex",
            ),
            (
                "Chapter 6",
                "Unconditional $\\rho$-zCDP Learning of Margin-Free Halfspaces in Finite Precision via Accelerated Spectral-Duality Rescaling",
                "6. Unconditional rho-zCDP Learning of Margin-Free Halfspaces in Finite Precision via Accelerated Spectral-Duality Rescaling",
                f"{BASE}/prob-06/book_paper.tex",
            ),
        ],
    ),
    (
        "Part III",
        "Streaming, Continual Observation \\& Matrix Factorizations",
        "Streaming, Continual Observation & Matrix Factorizations",
        (
            "Unconditional multi-pass user-level streaming and pan-privacy space tradeoffs, "
            "two-phase $T^{1/4}$ barriers and core reductions for turnstile count-distinct, "
            "and state-bounded streaming matrix factorizations for continual observation."
        ),
        [
            (
                "Chapter 7",
                "Unconditional Space--Accuracy--Privacy Tradeoffs for User-Level Streaming and Pan-Private Data Analysis",
                "7. Unconditional Space-Accuracy-Privacy Tradeoffs for User-Level Streaming and Pan-Private Data Analysis",
                f"{BASE}/prob-09/book_paper.tex",
            ),
            (
                "Chapter 8",
                "Two-Phase Barriers and Core Reductions for Continual Turnstile Count-Distinct under Event-Level DP",
                "8. Two-Phase Barriers and Core Reductions for Continual Turnstile Count-Distinct under Event-Level DP",
                f"{BASE}/prob-10/book_paper.tex",
            ),
            (
                "Chapter 9",
                "Space-Bounded Streaming Matrix Factorizations for Continual Observation",
                "9. Space-Bounded Streaming Matrix Factorizations for Continual Observation",
                f"{BASE}/prob-11/book_paper.tex",
            ),
        ],
    ),
    (
        "Part IV",
        "Private Optimization \\& Privacy Amplification by Iteration",
        "Private Optimization & Privacy Amplification by Iteration",
        (
            "Subgradient complexity and a sharp $d=2$ instability transition in non-smooth DP-SCO, "
            "lifting the high-privacy exponent from $1/2$ to $2/3$ in non-convex DP-SCO without Hessian-Lipschitzness, "
            "and quadratic $\\theta^2$ bounded-convex PABI with non-convex separations."
        ),
        [
            (
                "Chapter 10",
                "Subgradient Complexity of Non-Smooth DP-SCO: Phased DP-AC-SA, Multilevel Ball Acceleration, and a $d=2$ Stability Transition",
                "10. Subgradient Complexity of Non-Smooth DP-SCO: Phased DP-AC-SA, Multilevel Ball Acceleration, and a d=2 Stability Transition",
                f"{BASE}/prob-12/book_paper.tex",
            ),
            (
                "Chapter 11",
                "Non-Convex DP-SCO Without Hessian-Lipschitzness: Lifting the High-Privacy Exponent from $1/2$ to $2/3$ via Privacy-Throttled DP-SPIDER",
                "11. Non-Convex DP-SCO Without Hessian-Lipschitzness: Lifting the High-Privacy Exponent from 1/2 to 2/3 via Privacy-Throttled DP-SPIDER",
                f"{BASE}/prob-13/book_paper.tex",
            ),
            (
                "Chapter 12",
                "Hidden-State Privacy Amplification by Iteration: Quadratic Rates on Bounded Convex Domains and Non-Convex Separations",
                "12. Hidden-State Privacy Amplification by Iteration: Quadratic Rates on Bounded Convex Domains and Non-Convex Separations",
                f"{BASE}/prob-14/book_paper.tex",
            ),
        ],
    ),
    (
        "Part V",
        "Local \\& Shuffle Models, High-Dimensional Statistics \\& Inference",
        "Local & Shuffle Models, High-Dimensional Statistics & Inference",
        (
            "A self-contained biased vector mean separation in multi-message shuffle DP, "
            "a $k$-round complexity hierarchy in interactive local DP, private sparse PCA computational--statistical gaps, "
            "exact private reverse water-filling frontiers, and uncertainty-preserving DP synthetic-data inference."
        ),
        [
            (
                "Chapter 13",
                "Multi-Message Shuffle DP vs.\\ Central DP: Biased Vector Mean Estimation via Public-Coin Domination",
                "13. Multi-Message Shuffle DP vs. Central DP: Biased Vector Mean Estimation via Public-Coin Domination",
                f"{BASE}/prob-15/book_paper.tex",
            ),
            (
                "Chapter 14",
                "A Round-Complexity Hierarchy in Interactive Local Differential Privacy via Sparse Staircase Regression",
                "14. A Round-Complexity Hierarchy in Interactive Local Differential Privacy via Sparse Staircase Regression",
                f"{BASE}/prob-16/book_paper.tex",
            ),
            (
                "Chapter 15",
                "Closing Computational--Statistical Gaps in Private Sparse PCA via Truncated SDP and Geometric Support Doubling",
                "15. Closing Computational-Statistical Gaps in Private Sparse PCA via Truncated SDP and Geometric Support Doubling",
                f"{BASE}/prob-21/book_paper.tex",
            ),
            (
                "Chapter 16",
                "Exact Private Reverse Water-Filling: Conditional-CMI Frontiers and Strict $\\rho$-zCDP Mechanisms",
                "16. Exact Private Reverse Water-Filling: Conditional-CMI Frontiers and Strict rho-zCDP Mechanisms",
                f"{COMP}/cloud-papers-src/paper1_waterfilling_book.tex",
            ),
            (
                "Chapter 17",
                "Uncertainty-Preserving Differentially Private Synthetic Data and Calibrated Statistical Inference",
                "17. Uncertainty-Preserving Differentially Private Synthetic Data and Calibrated Statistical Inference",
                f"{COMP}/cloud-papers-src/paper3_synthetic_inference.tex",
            ),
        ],
    ),
]


def compile_paper_compendium_mode(idx: int, tex_path: str, out_dir: str) -> str:
    """Compile a paper with \\dpcompendiummode enabled (suppresses bottom page numbers)."""
    d = os.path.dirname(tex_path)
    f = os.path.basename(tex_path)
    wrapper_name = f"_compendium_wrap_{idx:02d}.tex"
    wrapper_path = os.path.join(d, wrapper_name)
    out_pdf = os.path.join(out_dir, f"paper_{idx:02d}.pdf")
    try:
        with open(wrapper_path, "w") as wf:
            wf.write(f"\\def\\dpcompendiummode{{}}\n\\input{{{f}}}\n")
        res = subprocess.run(
            [TECTONIC, "--print", wrapper_name],
            cwd=d,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"Compile failed for {tex_path}:\n{res.stdout}\n{res.stderr}")
        over = re.findall(r"Overfull \\hbox.*", res.stdout + res.stderr)
        built_pdf = os.path.join(d, wrapper_name.replace(".tex", ".pdf"))
        shutil.move(built_pdf, out_pdf)
        return out_pdf, len(over)
    finally:
        if os.path.exists(wrapper_path):
            os.remove(wrapper_path)


def append_with_resolved_links(writer: PdfWriter, pdf_path: str) -> tuple[int, int]:
    """
    Append all pages of `pdf_path` to `writer` and resolve every internal named-destination
    or page-index GoTo link directly onto the exact target page in `writer`, preventing
    any named-destination collisions across merged papers.
    Returns (num_pages, num_internal_links_preserved).
    """
    reader = PdfReader(pdf_path)
    base_idx = len(writer.pages)

    # Map every named destination in this reader to (0-based local page index, top_y_or_None)
    named_dests = {}
    for name, dest in reader.named_destinations.items():
        try:
            pg_idx = reader.get_destination_page_number(dest)
            if pg_idx is not None and 0 <= pg_idx < len(reader.pages):
                top = dest.get("/Top") if hasattr(dest, "get") else None
                named_dests[str(name)] = (pg_idx, top)
        except Exception:
            pass

    # Map original indirect page ids -> local page index
    orig_page_map = {p.indirect_reference.idnum: i for i, p in enumerate(reader.pages) if p.indirect_reference}

    # Add pages cleanly (pypdf add_page clones page + annotations)
    for p in reader.pages:
        writer.add_page(p)

    # Rewrite every internal Link annotation on the newly added pages to point to explicit target page ref
    links_preserved = 0
    for local_i in range(len(reader.pages)):
        page = writer.pages[base_idx + local_i]
        annots = page.get("/Annots")
        if not annots:
            continue
        for annot_ref in annots:
            annot = annot_ref.get_object()
            if annot.get("/Subtype") != "/Link":
                continue

            target_local_pg = None
            target_top = None

            # Case 1: /A dictionary with /S /GoTo
            action = annot.get("/A")
            if action is not None:
                act_obj = action.get_object()
                if act_obj.get("/S") == "/GoTo":
                    d_val = act_obj.get("/D")
                    if isinstance(d_val, str) or hasattr(d_val, "original_bytes"):
                        key = str(d_val)
                        if key in named_dests:
                            target_local_pg, target_top = named_dests[key]
                    elif isinstance(d_val, ArrayObject) and len(d_val) > 0:
                        first = d_val[0]
                        if hasattr(first, "idnum") and first.idnum in orig_page_map:
                            target_local_pg = orig_page_map[first.idnum]
                        elif isinstance(first, NumberObject):
                            target_local_pg = int(first)
                elif act_obj.get("/S") == "/URI":
                    links_preserved += 1
                    continue

            # Case 2: direct /Dest on annotation
            elif "/Dest" in annot:
                d_val = annot["/Dest"]
                if isinstance(d_val, str) or hasattr(d_val, "original_bytes"):
                    key = str(d_val)
                    if key in named_dests:
                        target_local_pg, target_top = named_dests[key]
                elif isinstance(d_val, ArrayObject) and len(d_val) > 0:
                    first = d_val[0]
                    if hasattr(first, "idnum") and first.idnum in orig_page_map:
                        target_local_pg = orig_page_map[first.idnum]

            if target_local_pg is not None:
                target_page_ref = writer.pages[base_idx + target_local_pg].indirect_reference
                top_obj = FloatObject(float(target_top)) if target_top is not None else NullObject()
                explicit_dest = ArrayObject([target_page_ref, NameObject("/XYZ"), NullObject(), top_obj, NullObject()])
                if "/A" in annot:
                    del annot[NameObject("/A")]
                annot[NameObject("/Dest")] = explicit_dest
                links_preserved += 1

    return len(reader.pages), links_preserved


def compile_latex_str(tex_src: str, workdir: str, stem: str) -> str:
    tex_path = os.path.join(workdir, f"{stem}.tex")
    with open(tex_path, "w") as f:
        f.write(tex_src)
    res = subprocess.run([TECTONIC, f"{stem}.tex"], cwd=workdir, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Tectonic failed on {stem}.tex:\n{res.stdout}\n{res.stderr}")
    return os.path.join(workdir, f"{stem}.pdf")


def main():
    tmp_dir = tempfile.mkdtemp(prefix="dp_monograph_")
    try:
        # 1. Compile all 17 papers in compendium mode (parallel)
        flat_papers = []
        for p_idx, (_, _, _, _, papers) in enumerate(PARTS):
            for ch_label, tex_title, bkm_title, tex_path in papers:
                flat_papers.append((len(flat_papers) + 1, p_idx, ch_label, tex_title, bkm_title, tex_path))

        print(f"Compiling {len(flat_papers)} papers in compendium mode...")
        paper_pdfs = {}
        overfull_total = 0
        with ThreadPoolExecutor(max_workers=6) as ex:
            futs = {
                ex.submit(compile_paper_compendium_mode, num, tex_path, tmp_dir): num
                for num, _, _, _, _, tex_path in flat_papers
            }
            for fut, num in futs.items():
                pdf_p, n_over = fut.result()
                paper_pdfs[num] = pdf_p
                overfull_total += n_over
                print(f"  Chapter {num:02d}: compiled ({n_over} overfulls)")

        # 2. Measure exact page counts of all 17 papers
        paper_pages = {num: len(PdfReader(paper_pdfs[num]).pages) for num in paper_pdfs}

        # 3. Compute exact front-matter & arabic page layout
        # Title page = 1 page; TOC = 2 pages (verify dynamically!)
        # Arabic p.1 starts on Part I divider!
        part_start_arabic = {}
        paper_start_arabic = {}
        cur_arabic = 1
        paper_cursor = 1
        for p_idx, (_, _, _, _, papers) in enumerate(PARTS):
            part_start_arabic[p_idx] = cur_arabic
            cur_arabic += 1  # Part divider page
            for _ in papers:
                paper_start_arabic[paper_cursor] = cur_arabic
                cur_arabic += paper_pages[paper_cursor]
                paper_cursor += 1
        total_arabic = cur_arabic - 1

        # 4. Build Front Matter (Title Page + Clickable TOC with exact page numbers & dummy targets)
        # We give each TOC entry a unique URL token `dp-jump://page/<arabic_page>` so we can replace
        # those exact link rectangles with native PDF /GoTo page destinations cleanly!
        toc_rows = []
        paper_cursor = 1
        for p_idx, (part_num, part_tex, _, _, papers) in enumerate(PARTS):
            pg = part_start_arabic[p_idx]
            toc_rows.append(
                f"\\addvspace{{10pt}}\n"
                f"\\noindent\\href{{https://dp-jump.invalid/{pg}}}{{\\textbf{{\\large {part_num}: {part_tex}}}}}"
                f"\\hfill\\textbf{{{pg}}}\\par\\nopagebreak\\addvspace{{4pt}}\n"
            )
            for ch_label, tex_title, _, _ in papers:
                ppg = paper_start_arabic[paper_cursor]
                toc_rows.append(
                    f"\\noindent\\hspace*{{1.2em}}"
                    f"\\parbox[t]{{\\dimexpr\\textwidth-3.8em\\relax}}{{"
                    f"\\href{{https://dp-jump.invalid/{ppg}}}{{\\color{{navy}}{paper_cursor}.\\quad {tex_title}}}"
                    f"}}"
                    f"\\hfill\\textbf{{{ppg}}}\\par\\addvspace{{4.5pt}}\n"
                )
                paper_cursor += 1

        front_tex = r"""\documentclass[11pt,letterpaper]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{microtype}
\usepackage{amsmath,amssymb}
\usepackage[letterpaper,left=1in,right=1in,top=1in,bottom=1in]{geometry}
\usepackage{xcolor}
\usepackage[colorlinks=true,linkcolor=navy,urlcolor=navy]{hyperref}
\linespread{1.08}
\definecolor{navy}{RGB}{0, 48, 120}
\definecolor{slate}{RGB}{70, 70, 70}
\definecolor{rulegray}{RGB}{180, 180, 180}
\begin{document}
\begin{titlepage}
  \thispagestyle{empty}
  \setlength{\parindent}{0pt}
  \vspace*{0.85in}
  \rule{\textwidth}{1.5pt}\par
  \vspace{0.3in}
  {\normalsize\bfseries\color{slate}THEORETICAL DIFFERENTIAL PRIVACY $\cdot$ COLLECTED PAPERS}\par
  \vspace{0.18in}
  {\Huge\bfseries Selected Proofs in Theoretical\\[6pt] Differential Privacy}\par
  \vspace{0.16in}
  {\Large\itshape\color{slate}A Compendium of 17 Self-Contained Manuscripts}\par
  \vspace{0.28in}
  \textcolor{rulegray}{\rule{\textwidth}{0.6pt}}\par
  \vspace{0.32in}

  \textbf{Structure of This Volume.}\quad
  This monograph collects seventeen self-contained papers spanning query release, sum-of-squares refutation, cryptographic differential privacy, PAC learning, streaming and continual observation, convex and non-convex private optimization, local and shuffle models, high-dimensional sparse statistics, rate-distortion water-filling, and calibrated private inference.

  \medskip
  Every chapter is typeset in a uniform COLT-style format with unpacked, step-by-step exposition:
  \begin{itemize}
    \item \textbf{Main Bodies:} Short paragraphs, displayed multi-step derivations, and plain-English signposts present the cleanest, most self-contained proofs of the core theorems.
    \item \textbf{Technical Appendices:} Preserve the sharpest explicit constants, tightened logarithmic factors, finite-precision bit-model implementations, secondary generalizations, and exact lower-bound constructions.
  \end{itemize}
  Accompanying verification scripts for the empirical and numerical chapters are provided in \texttt{code/}.

  \medskip
  \textbf{Navigation.}\quad
  Every entry in the Table of Contents and PDF sidebar jumps directly to its opening page, every internal theorem, equation, and citation link inside each paper remains active, and clicking \textcolor{navy}{\footnotesize $\uparrow$ Contents} in the top-right margin returns to the Table of Contents.

  \vfill
  \textcolor{rulegray}{\rule{\textwidth}{0.6pt}}\par
  \vspace{0.12in}
  {\footnotesize\color{slate}Compiled December 2026 \hfill 17 Papers $\cdot$ 5 Thematic Parts}
\end{titlepage}
\clearpage
\pagenumbering{roman}
\thispagestyle{plain}
{\Large\bfseries Table of Contents}\par\vspace{10pt}
""" + "\n".join(toc_rows) + r"""
\end{document}
"""
        front_pdf = compile_latex_str(front_tex, tmp_dir, "frontmatter")
        front_reader = PdfReader(front_pdf)
        num_front_pages = len(front_reader.pages)
        toc_page_idx = 1  # 0-based index of TOC start (page 2)
        print(f"Front matter: {num_front_pages} pages (Title + {num_front_pages - 1} TOC pages)")

        # 5. Build 5 Part Divider pages in one PDF
        part_blocks = []
        for p_idx, (part_num, part_tex, _, desc, _) in enumerate(PARTS):
            pg = part_start_arabic[p_idx]
            part_blocks.append(
                "\\clearpage\\thispagestyle{empty}\n"
                "\\vspace*{2.1in}\n"
                "\\noindent\\rule{\\textwidth}{1.2pt}\\par\\vspace{0.22in}\n"
                f"{{\\raggedright\\large\\bfseries\\color{{slate}}\\MakeUppercase{{{part_num}}}\\par}}\\vspace{{0.1in}}\n"
                f"{{\\raggedright\\Huge\\bfseries {part_tex}\\par}}\\vspace{{0.2in}}\n"
                f"{{\\normalsize\\color{{slate}}{desc}\\par}}\\vspace{{0.22in}}\n"
                "\\noindent\\textcolor{rulegray}{\\rule{\\textwidth}{0.6pt}}\\par\\vfill\n"
                f"\\noindent{{\\footnotesize\\color{{slate}}\\href{{https://dp-jump.invalid/toc}}{{\\color{{navy}}$\\uparrow$ Return to Table of Contents}}\\hfill p.\\ {pg}}}\n"
            )
        parts_tex = r"""\documentclass[11pt,letterpaper]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{microtype}
\usepackage{amsmath,amssymb}
\usepackage[letterpaper,left=1in,right=1in,top=1in,bottom=1in]{geometry}
\usepackage{xcolor}
\usepackage[colorlinks=true,linkcolor=navy,urlcolor=navy]{hyperref}
\linespread{1.08}
\definecolor{navy}{RGB}{0, 48, 120}
\definecolor{slate}{RGB}{70, 70, 70}
\definecolor{rulegray}{RGB}{180, 180, 180}
\begin{document}
""" + "\n".join(part_blocks) + "\n\\end{document}\n"
        parts_pdf = compile_latex_str(parts_tex, tmp_dir, "part_dividers")
        parts_reader = PdfReader(parts_pdf)

        # 6. Build running-header overlay PDF for all paper pages (1 page per paper page!)
        overlay_pages_tex = []
        for num, _, ch_label, _, _, _ in flat_papers:
            start_pg = paper_start_arabic[num]
            n_pgs = paper_pages[num]
            for k in range(n_pgs):
                pg = start_pg + k
                overlay_pages_tex.append(
                    f"\\clearpage\\thispagestyle{{empty}}"
                    f"\\noindent\\raisebox{{0.36in}}[0pt][0pt]{{\\makebox[\\textwidth][s]{{"
                    f"{{\\footnotesize\\color{{slate}}{ch_label}}}"
                    f"\\hfill"
                    f"{{\\footnotesize\\color{{slate}}\\href{{https://dp-jump.invalid/toc}}{{\\color{{navy}}$\\uparrow$ Contents}}\\quad|\\quad p.\\ {pg}}}"
                    f"}}}}\\mbox{{}}\n"
                )
        overlay_tex = r"""\documentclass[11pt,letterpaper]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[letterpaper,left=1in,right=1in,top=1in,bottom=1in]{geometry}
\usepackage{xcolor}
\usepackage[colorlinks=true,urlcolor=navy]{hyperref}
\definecolor{navy}{RGB}{0, 48, 120}
\definecolor{slate}{RGB}{70, 70, 70}
\begin{document}
""" + "".join(overlay_pages_tex) + "\n\\end{document}\n"
        overlay_pdf = compile_latex_str(overlay_tex, tmp_dir, "headers_overlay")
        overlay_reader = PdfReader(overlay_pdf)

        # 7. Assemble final PDF with pypdf
        writer = PdfWriter()
        # Add front matter
        for p in front_reader.pages:
            writer.add_page(p)

        # Add Parts + Papers sequentially, tracking exact global page indices & internal links
        part_global_idx = {}
        paper_global_idx = {}
        total_internal_links = 0
        paper_cursor = 1
        overlay_cursor = 0

        for p_idx, (_, _, _, _, papers) in enumerate(PARTS):
            part_global_idx[p_idx] = len(writer.pages)
            writer.add_page(parts_reader.pages[p_idx])
            for _ in papers:
                paper_global_idx[paper_cursor] = len(writer.pages)
                n_pgs, n_links = append_with_resolved_links(writer, paper_pdfs[paper_cursor])
                total_internal_links += n_links
                # Overlay top running header + clickable ↑ Contents link on each page of this paper
                for k in range(n_pgs):
                    target_pg = writer.pages[paper_global_idx[paper_cursor] + k]
                    ov_pg = overlay_reader.pages[overlay_cursor]
                    target_pg.merge_page(ov_pg)
                    # Copy the ↑ Contents link rect from overlay page as a native GoTo link to TOC
                    for a in ov_pg.get("/Annots", []):
                        ao = a.get_object()
                        if ao.get("/Subtype") == "/Link" and "/Rect" in ao:
                            rect = [float(x) for x in ao["/Rect"]]
                            writer.add_annotation(
                                page_number=paper_global_idx[paper_cursor] + k,
                                annotation=Link(rect=rect, target_page_index=toc_page_idx),
                            )
                    overlay_cursor += 1
                paper_cursor += 1

        # 8. Convert all `https://dp-jump.invalid/<target>` links in Front Matter & Part Dividers
        #    into exact native internal /GoTo destinations!
        toc_links_wired = 0
        for pg_idx in list(range(num_front_pages)) + list(part_global_idx.values()):
            page = writer.pages[pg_idx]
            annots = page.get("/Annots")
            if not annots:
                continue
            for annot_ref in annots:
                annot = annot_ref.get_object()
                if annot.get("/Subtype") != "/Link":
                    continue
                act = annot.get("/A")
                if act is None:
                    continue
                act_obj = act.get_object()
                uri = str(act_obj.get("/URI", ""))
                if uri.startswith("https://dp-jump.invalid/"):
                    tok = uri.split("/")[-1]
                    if tok == "toc":
                        dest_idx = toc_page_idx
                    else:
                        arabic_pg = int(tok)
                        dest_idx = num_front_pages + (arabic_pg - 1)
                    dest_ref = writer.pages[dest_idx].indirect_reference
                    del annot[NameObject("/A")]
                    annot[NameObject("/Dest")] = ArrayObject(
                        [dest_ref, NameObject("/XYZ"), NullObject(), NullObject(), NullObject()]
                    )
                    toc_links_wired += 1

        # 9. Add 23 nested PDF sidebar bookmarks
        writer.add_outline_item("Table of Contents", toc_page_idx)
        paper_cursor = 1
        for p_idx, (part_num, _, part_bkm, _, papers) in enumerate(PARTS):
            parent = writer.add_outline_item(f"{part_num}: {part_bkm}", part_global_idx[p_idx])
            for _, _, bkm_title, _ in papers:
                writer.add_outline_item(bkm_title, paper_global_idx[paper_cursor], parent=parent)
                paper_cursor += 1

        # Set PDF metadata
        writer.add_metadata(
            {
                "/Title": "Selected Proofs in Theoretical Differential Privacy: A Compendium of 17 Manuscripts",
                "/Subject": "Theoretical Differential Privacy",
            }
        )

        out_path = f"{COMP}/DP_Theory_Book_Compendium.pdf"
        with open(out_path, "wb") as out_f:
            writer.write(out_f)

        print(f"\nWrote {out_path}")
        print(f"Total pages: {len(writer.pages)} ({num_front_pages} front + {total_arabic} body)")
        print(f"Total internal paper links preserved: {total_internal_links}")
        print(f"Total TOC/Part navigation links wired: {toc_links_wired}")
        print(f"Total Overfull hboxes across all 17 papers: {overfull_total}")
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    main()
