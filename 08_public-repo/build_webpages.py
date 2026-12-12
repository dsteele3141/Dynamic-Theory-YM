r"""Build the repo's webpages/ folder (2026-12-12): the manuscript (Preprints.org v2) and the
Supplementary Materials as web pages with anchors, the Explainer, a coverage map (which code-index
tags have an Explainer chunk) and a landing page. Output is committed in 39_DT-YM/webpages/,
so export_public.py (git archive of HEAD) carries it into the public repo. GitHub Pages
publishes the repo root (export writes .nojekyll), so the pages are at
https://dsteele3141.github.io/Dynamic-Theory-YM/webpages/.

    python -I -X utf8 build_webpages.py <explainer.html> [<tree.txt>]

<explainer.html>  43_Explainer/03_results/02_YM-massgap/explainer.html (master copy)
<tree.txt>        list of the public repo's file paths at COMMIT (one per line), from
                  gh api repos/dsteele3141/Dynamic-Theory-YM/git/trees/<COMMIT>?recursive=1
                  If omitted it is fetched with gh.

Needs pandoc (3.x, with citeproc) and pdftoppm on PATH.
"""
import html, os, pathlib, re, shutil, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parent
SUPP = REPO / "04_supplementary materials"
OUT = REPO / "webpages"
GH = "https://github.com/dsteele3141/Dynamic-Theory-YM"
COMMIT = "1ec8129"
MS = REPO / "07_Preprints org" / "source"          # the v2 package (uploaded 2026-12-08)
PREPRINT = "https://www.preprints.org/manuscript/202612.0774/v2"
DOI = "https://doi.org/10.20944/preprints202612.0774.v2"
SRC = os.environ.get("DTYM_SRC")   # an extracted public tree, for line numbers of code names
YM_SRC = os.environ.get("YM_SRC")   # the construction's source at its pinned commit (fallback for its names)
YM_GH = "https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464"
DOI_TXT = "doi:10.20944/preprints202612.0774.v2"
# manuscript section -> Supplementary Materials section (the SM follows the paper's order)
MS2SM = {"sec:bridge": "sec:bridge", "sec:partners": "sec:partners", "sec:truncation": "sec:trunc",
         "sec:quarks": "sec:quarks", "sec:ew": "sec:ew", "sec:gap": "sec:gap"}
# manuscript paragraph anchors -> Explainer chunks
MS2EX = {"sec:gap:lattice": ("explainer.html#step-a", "Step A: lattice clustering"),
         "sec:gap:conditional": ("explainer.html#step-b", "Step B: the conditional continuum gap"),
         "sec:gap:numerics": ("explainer.html#step-c", "Step C: numerics"),
         "sec:bridge:ym": ("construction.html#joint-existence", "What exactly was constructed"),
         "sec:bridge:ids": ("colour.html#ingredients", "The four identifications"),
         "sec:bridge:cons": ("colour.html#consequences", "Consequences"),
         "sec:partners": ("mass-axis.html#not-constructed", "The mass axis, step by step"),
         "sec:truncation": ("truncation.html#ansatz", "The truncation ansatz, step by step"),
         "sec:quarks": ("quarks.html#quarks-summary", "Quarks, step by step"),
         "sec:ew": ("electroweak.html#ew-verdict", "The electroweak sector, step by step"),
         "sec:inputs": ("colour.html#ingredients", "DT’s colour inputs, identified one by one"),
         "sec:trunc:statement": ("truncation.html#ansatz", "The ansatz"),
         "sec:trunc:constraint": ("truncation.html#constraint", "The constraint and its consistency"),
         "sec:trunc:mirror": ("truncation.html#mirror", "The mirror field"),
         "sec:quarks:running": ("quarks.html#running", "Quarks in the running"),
         "sec:quarks:lattice": ("quarks.html#lattice", "The domain-wall correspondence"),
         "sec:quarks:gap": ("quarks.html#heavy", "Heavy quarks at strong coupling"),
         "sec:ew:weak": ("electroweak.html#weak", "The weak field"),
         "sec:ew:hyper": ("electroweak.html#lagrangian", "Anomalies fix the hypercharges"),
         "sec:ew:yukawa": ("electroweak.html#higgs-yukawa", "The Higgs and Yukawa sector"),
         "sec:ew:unique": ("electroweak.html#lagrangian", "The only renormalisable Lagrangian"),
         "sec:ew:higgs": ("electroweak.html#lattice-higgs", "The Higgs on the lattice"),
         "sec:tests": ("mass-axis.html#data-bound", "The bound from the measured running")}
# supplement section (id, level) -> manuscript anchor and label, for the "Paper" link up
SM2MS = {"sec:purpose": ("", "the paper"), "sec:conv": ("#sec:inputs", "§2"),
         "sec:bridge": ("#sec:bridge", "§3"), "sec:partners": ("#sec:partners", "§4"),
         "sec:trunc": ("#sec:truncation", "§5"), "sec:trunc:constraint": ("#sec:trunc:constraint", "§5.2"),
         "sec:trunc:mirror": ("#sec:trunc:mirror", "§5.3"), "sec:gap": ("#sec:gap", "§8"),
         "sec:quarks": ("#sec:quarks", "§6"), "sec:ew": ("#sec:ew", "§7")}
# Explainer pages: served name -> (manuscript section label, source path relative to the §8 page's folder)
EXPLAINERS = {"explainer.html": ("§8", None), "colour.html": ("§3", "../03_YM-colour/colour.html"),
              "construction.html": ("§3.1", "../04_YM-construction/construction.html"),
              "mass-axis.html": ("§4", "../05_YM-mass-axis/mass-axis.html"),
              "truncation.html": ("§5", "../06_YM-truncation/truncation.html"),
              "quarks.html": ("§6", "../07_YM-quarks/quarks.html"),
              "electroweak.html": ("§7", "../08_YM-electroweak/electroweak.html")}


def slug(t):
    t = html.unescape(re.sub(r"<[^>]+>", "", t)).lower().replace("’", "").replace("'", "")
    return re.sub(r"[^a-z0-9]+", "-", t).strip("-")


def aux_labels(aux=None):
    lab = {}
    for m in re.finditer(r"\\newlabel\{([^}]*)\}\{\{([^}]*)\}\{(\d+)\}",
                         (aux or SUPP / "Supplementary_Materials.aux").read_text(encoding="utf-8")):
        lab[m.group(1)] = (m.group(2), int(m.group(3)))
    return lab


def pandoc_fragment(tex=None, bib=None):
    if tex is None:
        tex = (SUPP / "Supplementary_Materials.tex").read_text(encoding="utf-8")
        # the PDF's line-breaking \_ macro makes pandoc drop text after it
        tex = tex.replace(r"\let\dtunderscore\_", "").replace(
            r"\renewcommand{\_}{\dtunderscore\allowbreak}", "")
    bib = bib or SUPP / "si_references.bib"
    tmp = HERE / "_pandoc_tmp.tex"
    tmp.write_text(tex, encoding="utf-8")
    try:
        out = subprocess.check_output(
            ["pandoc", tmp.name, "-f", "latex", "-t", "html5", "--mathjax", "--citeproc",
             "--bibliography", str(bib), "--section-divs",
             "-M", "link-citations=true", "--wrap=none"],
            cwd=HERE, text=True, encoding="utf-8")
    finally:
        tmp.unlink()
    return out


def resolver(tree):
    paths = [p for p in tree if not p.startswith("lean/lgt-su3/.lake")]

    def find(name, hint=""):
        n = name.strip()
        cand = [p for p in paths if p.endswith("/" + n) or p == n]
        if not cand:
            cand = [p for p in paths if re.search(r"(^|/)" + re.escape(n) + r"\.(lean|sage|py|c)$", p)]
        if hint:
            pref = [p for p in cand if p.startswith(hint)]
            cand = pref or cand
        return cand[0] if len(cand) == 1 else (sorted(cand, key=len)[0] if cand else None)
    return find


def build_supplement(tree, cov):
    lab = aux_labels()
    s = pandoc_fragment()
    find = resolver(tree)
    miss = []

    # the PDF's title block (the web page has its own) and longtable header rows repeated in the body
    s = re.sub(r'<div class="center">\s*<p>(?:(?!</div>).)*?Supplementary Materials(?:(?!</div>).)*?</div>\s*<hr\s*/>', "", s, count=1, flags=re.S)

    def dedup(m):
        norm = lambda x: [re.sub(r"<[^>]+>|\s+", "", c) for c in x]
        heads = norm(re.findall(r"<th[^>]*>(.*?)</th>", m.group(1), re.S))
        cells = norm(re.findall(r"<td[^>]*>(.*?)</td>", m.group(3), re.S))
        return m.group(1) + m.group(2) + ("" if heads and heads == cells else m.group(3))
    s = re.sub(r"(<thead>.*?</thead>)(\s*<tbody>\s*)(<tr[^>]*>.*?</tr>\s*)", dedup, s, flags=re.S)

    s = re.sub(r"<tr>\s*(?:<td[^>]*>\s*</td>\s*)+</tr>\s*", "", s)

    # cross-references: use the PDF's S-numbers
    def ref(m):
        key = m.group(1)
        return f'<a href="#{key}" class="xref">{lab[key][0] if key in lab else m.group(2)}</a>'
    s = re.sub(r'<a href="#([^"]+)"\s+data-reference-type="ref"\s+data-reference="[^"]*">([^<]*)</a>', ref, s)

    # section numbers
    def head(m):
        sid, lvl, title = m.group(1), m.group(3), m.group(4)
        num = lab.get(sid, ("", 0))[0]
        return (f'<section id="{sid}" class="level{m.group(2)}">\n<h{lvl}>'
                f'<a class="hn" href="#{sid}">{num}</a> {title}</h{lvl}>')
    s = re.sub(r'<section id="([^"]+)" class="level(\d)">\s*<h(\d)>(.*?)</h\3>', head, s, flags=re.S)

    # equation tags
    s = re.sub(r"\\label\{(eq:[^}]*)\}", lambda m: f"\\tag{{{lab[m.group(1)][0]}}}", s)

    # run-in paragraph headings get anchors, prefixed by their section number
    out, cur = [], "s0"
    for part in re.split(r'(<section id="[^"]+")', s):
        m = re.match(r'<section id="([^"]+)"', part)
        if m:
            cur = lab.get(m.group(1), ("S0",))[0].lower().replace(".", "-")
            out.append(part)
            continue
        out.append(re.sub(r"<p><strong>(.*?)</strong>",
                          lambda q: (f'<p id="{cur}-{slug(q.group(1))}" class="rh">'
                                     f'<a class="pl" href="#{cur}-{slug(q.group(1))}" aria-label="Link to this paragraph">¶</a>'
                                     f'<strong>{q.group(1)}</strong>'), part, flags=re.S))
    s = "".join(out)

    # code tags -> code index rows
    s = re.sub(r'<span class="sans-serif"><strong>\[([A-Z]\d+)\]</strong></span>',
               r'<a class="tag" href="#tag-\1">[\1]</a>', s)

    # captions
    tabs = [k for k in sorted(lab, key=lambda k: lab[k][0]) if k.startswith("tab:")]
    tabnums = sorted((lab[k][0] for k in lab if k.startswith("tab:")), key=lambda x: int(x[1:]))
    it = iter(tabnums)
    s = re.sub(r"<caption>", lambda m: f'<caption><b>Table {next(it, "")}.</b> ', s)
    s = s.replace('<figcaption>', f'<figcaption><b>Figure {lab["fig:mcrg"][0]}.</b> ', 1)

    # figure: PDF -> PNG
    (OUT / "figures").mkdir(parents=True, exist_ok=True)
    subprocess.check_call(["pdftoppm", "-png", "-r", "160", "-singlefile",
                           str(SUPP / "figures" / "mcrg_couplings.pdf"),
                           str(OUT / "figures" / "mcrg_couplings")])
    s = s.replace('<embed src="figures/mcrg_couplings.pdf" />',
                  '<img src="figures/mcrg_couplings.png" alt="Blocked SU(3) actions: fitted '
                  'plaquette coupling and Dobrushin constant against block size" />')

    # code index: anchor each tag row, link each file
    i = s.find('<section id="sec:index"')
    head_, idx = s[:i], s[i:]
    hints = {"G": "lean/lgt-su3/", "Q3": "lean/lgt-su3/", "E2": "lean/lgt-su3/", "E3": "lean/lgt-su3/",
             "N": "01_code/lattice/", "Q2": "01_code/lattice/", "L": "01_code/lean/bridge/",
             "Q1": "01_code/lean/bridge/", "E1": "01_code/lean/bridge/", "E5": "01_code/"}

    def row(m):
        tag, rest = m.group(1), m.group(2)
        hint = hints.get(tag, hints.get(tag[0], ""))

        def code(c):
            name = html.unescape(c.group(1))
            if name in ("ym-gap",) or name.startswith("T_Q*"):
                return c.group(0)
            p = find(name.split("/")[-1], hint) if "/" in name else find(name, hint)
            if p and "/" in name and not (p.endswith("/" + name) or p.endswith("/" + name + pathlib.PurePosixPath(p).suffix)):
                p = None
            if not p:
                miss.append(f"{tag}: {name}")
                return c.group(0)
            return f'<a href="{GH}/blob/{COMMIT}/{p}"><code>{c.group(1)}</code></a>'
        fcell, sep, other = rest.partition("</td>")
        fcell = re.sub(r"<code>([^<]*)</code>", code, fcell)
        ex = cov.get(tag)
        excell = (f'<td><a href="{ex[0]}">{ex[1]}</a></td>' if ex else '<td class="todo">to come</td>')
        return (f'<tr id="tag-{tag}">\n<td><a class="hn" href="#tag-{tag}">{tag}</a></td>{fcell}{sep}'
                f'{other.rstrip()}\n{excell}\n')
    idx = re.sub(r"<tr>\s*<td[^>]*>([A-Z]\d+)</td>(.*?)(?=</tr>)", row, idx, flags=re.S)
    idx = re.sub(r"(<th[^>]*>Content</th>\s*)</tr>", r"\1<th>Explained in</th>\n</tr>", idx, count=1)
    s = head_ + idx
    alltags = re.findall(r'<tr id="tag-([A-Z]\d+)"', idx)
    # which tags each SM section cites (for the manuscript's link bars)
    sec_tags = {}
    for m in re.finditer(r'<section id="([^"]+)" class="level1">(.*?)(?=<section id="[^"]+" class="level1">|\Z)', head_, re.S):
        tags = []
        for t in re.findall(r'href="#tag-([A-Z]\d+)"', m.group(2)):
            if t not in tags:
                tags.append(t)
        sec_tags[m.group(1)] = tags

    # code names in the text -> exact file and line
    if SRC:
        tagfiles = {}
        for m in re.finditer(r'<tr id="tag-([A-Z]\d+)">(.*?)</tr>', s, re.S):
            tagfiles[m.group(1)] = re.findall(r'href="' + re.escape(GH) + r'/blob/' + COMMIT + r'/([^"#]+)"', m.group(2))
        s, nl, amb = link_body_code(s, SRC, tree, tagfiles)
        print(f"supplement text: {nl} code names linked to file/line" + (f"; ambiguous, left unlinked: {', '.join(amb)}" if amb else ""))
    else:
        print("note: no exported source tree given (DTYM_SRC), code names in the text left unlinked")

    # saved outputs of checks rerun after the v2 text (web notes; the PDF changes at v3)
    out = lambda f: f"{GH}/blob/main/02_results/{f}"
    lgt = (f'<span class="upd">Rerun 12 December 2026: the file now checks 31 theorems, all standard axioms '
           f'(<a href="{out("lgt_axiom_check.out.txt")}">output</a>).</span>')
    for a, n in [("exit 0; 17 theorems standard axioms", 1), ("17 theorems; full build exit 0, 13 November 2026).", 1)]:
        assert s.count(a) == n, a
        s = s.replace(a, a + " " + lgt)
    a = "a planted <code>sorry</code> fails the build"
    if s.count(a) == 1:
        s = s.replace(a, a + f' <span class="upd">Rerun 12 December 2026: 397, PASS (<a href="{out("bridge_axiom_audit_and_ci.out.txt")}">log</a>).</span>')
    else:
        print("note: bridge audit row not found for the rerun note")
    for t, f, w in [("Q2", "hopping_shift.out.txt", "output"), ("L10", "bridge_axiom_audit_and_ci.out.txt", "log")]:
        s, k = re.subn(r'(<tr id="tag-' + t + r'">.*?</td>\s*<td[^>]*>.*?</td>\s*<td[^>]*>)(.*?)(</td>)',
                       lambda m: m.group(1) + m.group(2) + f' (<a href="{out(f)}">{w}</a>)' + m.group(3), s, count=1, flags=re.S)
        assert k == 1, t

    # pointer from S6 to the Explainer
    s = s.replace('<h1><a class="hn" href="#sec:gap">S6</a> Lattice clustering at strong coupling</h1>',
                  '<h1><a class="hn" href="#sec:gap">S6</a> Lattice clustering at strong coupling</h1>\n'
                  '<p class="note">This section is explained step by step, with every statement tied '
                  'to its Lean theorem, in the <a href="explainer.html">Explainer</a>.</p>', 1)
    s, k = re.subn(r'(<h1><a class="hn" href="#sec:bridge">S3</a>[^<]*</h1>)',
                   r'\1\n<p class="note">This section is explained chunk by chunk, with every statement tied '
                   r'to its Lean theorem, in the <a href="colour.html">Explainer for §3</a>.</p>', s, count=1)
    if not k:
        print("warning: no S3 heading for the Explainer note")
    for sid, (anc, uplab) in SM2MS.items():
        s, k = re.subn(r'(<section id="' + re.escape(sid) + r'" class="level([12])">\n<h\2>.*?</h\2>)',
                       lambda m: m.group(1) + f'\n<p class="up"><a href="manuscript.html{anc}">↑ Paper {uplab}</a></p>',
                       s, count=1, flags=re.S)
        if not k:
            print("warning: no supplement section for paper link", sid)
    s, k = re.subn(r'(<h1><a class="hn" href="#sec:partners">S4</a>[^<]*</h1>)',
                   r'\1\n<p class="note">This section is explained step by step, with every result tied '
                   r'to its script, in the <a href="mass-axis.html">Explainer for §4</a>.</p>', s, count=1)
    if not k:
        print("warning: no S4 heading for the Explainer note")
    s, k = re.subn(r'(<h1><a class="hn" href="#sec:trunc">S5</a>[^<]*</h1>)',
                   r'\1\n<p class="note">This section is explained step by step, with every result tied '
                   r'to its script, in the <a href="truncation.html">Explainer for §5</a>.</p>', s, count=1)
    if not k:
        print("warning: no S5 heading for the Explainer note")
    s, k = re.subn(r'(<h1><a class="hn" href="#sec:quarks">S7</a>[^<]*</h1>)',
                   r'\1\n<p class="note">This section is explained step by step, with every result tied '
                   r'to its Lean or script, in the <a href="quarks.html">Explainer for §6</a>.</p>', s, count=1)
    if not k:
        print("warning: no S7 heading for the Explainer note")
    s, k = re.subn(r'(<h1><a class="hn" href="#sec:ew">S8</a>[^<]*</h1>)',
                   r'\1\n<p class="note">This section is explained step by step, with every result tied '
                   r'to its Lean or script, in the <a href="electroweak.html">Explainer for §7</a>.</p>', s, count=1)
    if not k:
        print("warning: no S8 heading for the Explainer note")
    a = '<strong>The construction’s definitions against the textbook axioms.</strong>'
    if s.count(a) == 1:
        s = s.replace(a, a + ' <span class="upd">Explained definition by definition, with each Lean name linked, in the '
                      '<a href="construction.html">Explainer: what exactly was constructed</a>.</span>')
    else:
        print("warning: no S1 axioms paragraph for the Explainer note")
    for bad in ("[TO DO", "??"):
        if bad in re.sub(r"<[^>]+>", "", s):
            print("warning: found", bad)
    return s, miss, sec_tags, alltags, lab


DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|class|instance|inductive|axiom|opaque)\s+([^\s:({\[]+)")


def lean_index(src):
    """name -> [(qualified name, path, line)] for every Lean declaration under the exported tree `src`."""
    idx = {}
    for f in sorted(pathlib.Path(src).rglob("*.lean")):
        rel = f.relative_to(src).as_posix()
        if "/.lake/" in "/" + rel:
            continue
        ns = []
        for k, line in enumerate(f.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            m = re.match(r"namespace\s+(\S+)", line)
            if m:
                ns.append(m.group(1)); continue
            m = re.match(r"end\s+(\S+)\s*$", line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop(); continue
            m = DECL.match(line)
            if m:
                name = m.group(2)
                q = ".".join(ns + [name]) if not name.startswith("_root_.") else name[7:]
                parts = q.split(".")
                for i in range(len(parts)):
                    idx.setdefault(".".join(parts[i:]), []).append((q, rel, k))
    return idx


WORDS = {"acts", "analytic", "boundary", "mixture", "permutation", "root", "smooth", "allowed", "sorry",
         "propext", "Classical.choice", "Quot.sound", "lgt"}


def link_body_code(s, src, tree, tagfiles):
    """Link <code>name</code> in the supplement's text (before the code index) to the file and line."""
    idx = lean_index(src)
    # the construction: only its top-level public interface files, with structure fields
    ymidx, ymfiles = {}, {}
    if YM_SRC:
        for f in sorted(pathlib.Path(YM_SRC).glob("*.lean")):
            ymfiles[f.name] = f.name
            struct = None
            for k, line in enumerate(f.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
                m = DECL.match(line)
                if m:
                    struct = m.group(2) if m.group(1) in ("structure", "class") else None
                    ymidx.setdefault(m.group(2), []).append((m.group(2), f.name, k))
                    continue
                m = re.match(r"  (\w+)(?:\s*:(?!=)|\s+[({\[]|\s*$)", line)
                if struct and m:
                    for key in (m.group(1), f"{struct}.{m.group(1)}"):
                        ymidx.setdefault(key, []).append((f"{struct}.{m.group(1)}", f.name, k))
                elif not line.startswith((" ", "\t")) and line.strip():
                    struct = None
    stems = {}
    for p_ in tree:
        stems.setdefault(pathlib.PurePosixPath(p_).name, []).append(p_)
        stems.setdefault(pathlib.PurePosixPath(p_).stem, []).append(p_)
    dirs = {d.rstrip("/") for p_ in tree for d in ["/".join(p_.split("/")[:i]) for i in range(1, p_.count("/") + 1)]}
    i = s.find('<section id="sec:index"')
    body, rest = s[:i], s[i:]
    done, amb = [0], []

    def para(pm):
        text = pm.group(0)
        tags = re.findall(r'href="#tag-([A-Z]\d+)"', text)
        files = [f for t in tags for f in tagfiles.get(t, [])]
        hintdirs = {f.rsplit("/", 1)[0] for f in files}

        def one(cm):
            name = html.unescape(cm.group(1)).strip()
            url = None
            cands = idx.get(name, [])
            if cands:
                pick = [c for c in cands if c[1] in files] or [c for c in cands if c[1].rsplit("/", 1)[0] in hintdirs] or cands
                if len({(c[1], c[2]) for c in pick}) == 1:
                    url = f"{GH}/blob/{COMMIT}/{pick[0][1]}#L{pick[0][2]}"
                else:
                    amb.append(f"{name} ({len(pick)} places)")
            elif name.rstrip("/") in dirs:
                url = f"{GH}/tree/{COMMIT}/{name.rstrip('/')}"
            elif "/" in name and len([d for d in dirs if d.endswith("/" + name.rstrip("/"))]) == 1:
                url = f"{GH}/tree/{COMMIT}/" + [d for d in dirs if d.endswith("/" + name.rstrip("/"))][0]
            elif name in stems or name.split("/")[-1] in stems:
                ps = stems.get(name) or stems.get(name.split("/")[-1])
                ps = [p_ for p_ in ps if p_.endswith(name) or pathlib.PurePosixPath(p_).stem == name] or ps
                pick = [p_ for p_ in ps if p_ in files] or ps
                if len(set(pick)) == 1:
                    url = f"{GH}/blob/{COMMIT}/{pick[0]}"
                else:
                    amb.append(f"{name} ({len(set(pick))} files)")
            if not url and name in ymfiles:
                url = f"{YM_GH}/{ymfiles[name]}"
            if not url and not cands and name in ymidx and re.fullmatch(r"[A-Za-z_][\w.']*", name) and name not in WORDS:
                c = ymidx[name]
                if len({(x[1], x[2]) for x in c}) == 1:
                    url = f"{YM_GH}/{c[0][1]}#L{c[0][2]}"
                else:
                    amb.append(f"{name} (construction, {len(c)} places)")
            if not url:
                return cm.group(0)
            done[0] += 1
            return f'<a class="cl" href="{url}">{cm.group(0)}</a>'
        # leave existing links alone
        parts = re.split(r"(<a\b[^>]*>.*?</a>)", text, flags=re.S)
        return "".join(q if q.startswith("<a") else re.sub(r"<code>([^<]*)</code>", one, q) for q in parts)
    body = re.sub(r"<(p|li|td)\b[^>]*>.*?</\1>", para, body, flags=re.S)
    return body + rest, done[0], amb


def coverage(pages):
    """tag -> (url, chunk title) from data-tags="..." on elements with an id in Explainer pages.
    The title is the chunk's Physics-level heading (the Explainer's foundation layer)."""
    cov = {}
    for name, text in pages.items():
        for m in re.finditer(r'<(?:article|section|div)\b[^>]*\bid="([^"]+)"[^>]*\bdata-tags="([^"]+)"[^>]*>', text):
            h = re.search(r'<h[23] class="ph[^"]*">(.*?)</h[23]>', text[m.end():m.end() + 4000], re.S)
            title = re.sub(r"<[^>]+>", "", h.group(1)).strip() if h else m.group(1)
            for t in m.group(2).split():
                cov.setdefault(t, (f"{name}#{m.group(1)}", f"{EXPLAINERS.get(name, ('',))[0]} {title}".strip()))
    return cov


def brace_arg(s, i):
    """s[i] == '{': return (content, index after the matching brace)."""
    depth, j = 0, i
    while True:
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1


def build_manuscript(sec_tags, cov, smlab):
    lab = aux_labels(MS / "manuscript.aux")
    tex = (MS / "manuscript.tex").read_text(encoding="utf-8")
    tex = tex.split(r"\clearpage")[0] + "\n\\end{document}\n"          # drop the attached SM PDF
    for cmd, title in (("ack", "Acknowledgments"), ("funding", "Funding"),
                       ("roles", "Author contributions"), ("data", "Data availability")):
        k = tex.find("\\" + cmd + "{")
        if k >= 0:
            body, e = brace_arg(tex, k + len(cmd) + 1)
            tex = tex[:k] + "\\section*{" + title + "}\n" + body + "\n" + tex[e:]
    tex = tex.replace("\\begin{abstract}", "\\section*{Abstract}\\label{abstract}\n").replace("\\end{abstract}", "")
    tex = re.sub(r"\\(articletype|title|affil|email|keywords)\{(?:[^{}]|\{[^{}]*\})*\}", "", tex)
    tex = re.sub(r"\\author\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\}", "", tex)
    s = pandoc_fragment(tex, MS / "references.bib")

    def ref(m):
        key = m.group(1)
        return f'<a href="#{key}" class="xref">{lab[key][0] if key in lab else m.group(2)}</a>'
    s = re.sub(r'<a href="#([^"]+)"\s+data-reference-type="ref"\s+data-reference="[^"]*">([^<]*)</a>', ref, s)

    def head(m):
        sid, lvl, title = m.group(1), m.group(3), m.group(4)
        num = lab.get(sid, ("", 0))[0]
        return (f'<section id="{sid}" class="level{m.group(2)}">\n<h{lvl}>'
                f'<a class="hn" href="#{sid}">{num}</a> {title}</h{lvl}>')
    s = re.sub(r'<section id="([^"]+)" class="level(\d)">\s*<h(\d)>(.*?)</h\3>', head, s, flags=re.S)
    def eqspan(m):   # display equations carrying a label get an id, so (n) links can land on them
        k = re.search(r"\\label\{(eq:[^}]*)\}", m.group(1))
        return f'<span class="math display" id="{k.group(1)}">' if k else m.group(0)
    s = re.sub(r'<span class="math display">(?=((?:(?!</span>).)*))', eqspan, s, flags=re.S)
    s = re.sub(r'<a href="#(eq:[^"]+)"\s+data-reference-type="eqref"\s+data-reference="[^"]*">[^<]*</a>',
               lambda m: f'<a href="#{m.group(1)}" class="xref">({lab[m.group(1)][0] if m.group(1) in lab else "?"})</a>', s)
    s = re.sub(r"\\label\{(eq:[^}]*)\}", lambda m: f"\\tag{{{lab[m.group(1)][0]}}}" if m.group(1) in lab else "", s)

    # figures
    (OUT / "figures").mkdir(parents=True, exist_ok=True)
    for fig in re.findall(r'<embed src="figures/([^".]+)\.pdf" />', s):
        subprocess.check_call(["pdftoppm", "-png", "-r", "160", "-singlefile",
                               str(MS / "figures" / f"{fig}.pdf"), str(OUT / "figures" / fig)])
        s = s.replace(f'<embed src="figures/{fig}.pdf" />', f'<img src="figures/{fig}.png" alt="Figure: {fig.replace("_", " ")}" />')
    for m in re.finditer(r'<figure id="([^"]+)">', s):
        if m.group(1) in lab:
            s = re.sub(r'(<figure id="' + re.escape(m.group(1)) + r'">.*?<figcaption>)',
                       lambda q: q.group(1) + f'<b>Figure {lab[m.group(1)][0]}.</b> ', s, count=1, flags=re.S)

    # "Supplementary Materials, section S6" -> link
    sm_by_num = {v[0]: k for k, v in smlab.items() if k.startswith("sec:")}
    s = re.sub(r"(Supplementary Materials,?\s+(?:section|sections)\s+)(S\d+)",
               lambda m: m.group(1) + (f'<a href="supplement.html#{sm_by_num[m.group(2)]}">{m.group(2)}</a>'
                                       if m.group(2) in sm_by_num else m.group(2)), s)

    # one-to-many link bars: section -> Explainer chunks, SM section, code tags
    def tagl(t):
        ex = cov.get(t)
        return (f'<a class="tag{" ex" if ex else ""}" href="{ex[0] if ex else "supplement.html#tag-" + t}" '
                f'title="{html.escape(ex[1]) if ex else "Explainer chunk to come; opens the code index"}">{t}</a>')
    for ms_id, sm_id in MS2SM.items():
        tags = sec_tags.get(sm_id, [])
        chunks = []
        for t in tags:
            if t in cov and cov[t] not in chunks:
                chunks.append(cov[t])
        order = list(dict.fromkeys(cov.values()))
        chunks.sort(key=order.index)
        exl = (" · ".join(f'<a href="{u}">{html.escape(ti)}</a>' for u, ti in chunks)
               if chunks else '<span class="todo">to come</span>')
        bar = (f'<div class="down"><span><b>Explainer ↓</b> {exl}</span>'
               f'<span><b>Supplement ↓</b> <a href="supplement.html#{sm_id}">{smlab[sm_id][0]}</a></span>'
               f'<span><b>Code ↓</b> {" ".join(tagl(t) for t in tags)}</span></div>')
        s = re.sub(r'(<section id="' + re.escape(ms_id) + r'" class="level1">\n<h1>.*?</h1>)',
                   lambda m: m.group(1) + "\n" + bar, s, count=1, flags=re.S)
    for pid, (u, ti) in MS2EX.items():
        s, k = re.subn(r'(<span id="' + re.escape(pid) + r'"[^>]*>\s*</span>)',
                       lambda m: m.group(1) + f' <a class="exl" href="{u}">↓ {ti}</a>', s, count=1)
        if not k:
            s, k = re.subn(r'(<em>[^<]*</em>)(\s*<span[^>]*id="' + re.escape(pid) + r'"[^>]*></span>)',
                           lambda m: m.group(1) + m.group(2) + f' <a class="exl" href="{u}">↓ {ti}</a>', s, count=1)
        if not k:
            s, k = re.subn(r'(<section id="' + re.escape(pid) + r'" class="level2">\n<h2>.*?</h2>)',
                           lambda m: m.group(1) + f'\n<p class="exp"><a class="exl" href="{u}">↓ Explainer: {ti}</a></p>', s, count=1, flags=re.S)
        if not k:
            s, k = re.subn(r'(<section id="' + re.escape(pid) + r'" class="level1">\n<h1>.*?</h1>)',
                           lambda m: m.group(1) + f'\n<p class="exp"><a class="exl" href="{u}">↓ Explainer: {ti}</a></p>', s, count=1, flags=re.S)
        if not k:
            print("warning: no anchor for", pid)
    return s, lab


CSS = """
:root{--ink:#10131a;--mute:#4a5160;--rule:#d9dde5;--pale:#f3f5f9;--acc:#8a3b12;--link:#0b4f8a}
*{box-sizing:border-box}
body{margin:0;color:var(--ink);background:#ffffff;font:17px/1.6 Charter,"Bitstream Charter","Sitka Text",Cambria,Georgia,serif}
main{max-width:46rem;margin:0 auto;padding:1rem 1.2rem 4rem}
a{color:var(--link)}
.bridge{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:0;border-bottom:1px solid var(--rule);background:var(--pale);font:14px/1.4 system-ui,sans-serif}
.bridge a{display:block;padding:.6rem .9rem;text-decoration:none;color:var(--ink);border-right:1px solid var(--rule)}
.bridge a:last-child{border-right:0}
.bridge a.here{background:#fff}
.bridge b{display:block;color:var(--acc);font-size:12px;text-transform:uppercase;letter-spacing:.05em}
@media (max-width:640px){.bridge{grid-template-columns:1fr}.bridge a{border-right:0;border-bottom:1px solid var(--rule)}}
h1.title{font-size:1.9rem;line-height:1.2;margin:1.5rem 0 .3rem}
.sub{color:var(--mute);margin:0 0 1.5rem}
section.level1>h1{font-size:1.45rem;margin:2.4rem 0 .6rem;border-top:1px solid var(--rule);padding-top:1rem}
section.level2>h2{font-size:1.15rem;margin:1.6rem 0 .4rem}
a.hn{color:var(--acc);text-decoration:none;font-weight:700}
p.rh{position:relative}
a.pl{position:absolute;left:-1.1em;color:var(--rule);text-decoration:none;opacity:0}
p.rh:hover a.pl,p.rh:target a.pl{opacity:1}
:target{scroll-margin-top:1rem}
p:target,tr:target{background:#fff3c4;outline:4px solid #fff3c4}
a.tag{font:600 .8em system-ui,sans-serif;text-decoration:none;white-space:nowrap}
.note{background:var(--pale);border-left:3px solid var(--acc);padding:.5rem .8rem;font-size:.95em}
code{font-size:.86em;overflow-wrap:anywhere}
table{border-collapse:collapse;width:100%;font-size:.86em;margin:1rem 0;display:block;overflow-x:auto}
th,td{border-bottom:1px solid var(--rule);padding:.3rem .5rem;vertical-align:top;text-align:left}
caption{caption-side:top;text-align:left;font-size:.95em;padding-bottom:.4rem;color:var(--mute)}
figure{margin:1.5rem 0}figure img{max-width:100%;height:auto}
figcaption{font-size:.9em;color:var(--mute)}
mjx-container[display="true"]{overflow-x:auto;overflow-y:hidden}
#refs{font-size:.9em}
.down{display:flex;flex-wrap:wrap;gap:.3rem 1.2rem;font:13px/1.5 system-ui,sans-serif;background:var(--pale);border:1px solid var(--rule);border-radius:6px;padding:.45rem .7rem;margin:.2rem 0 1rem}
.down b{color:var(--acc);font-weight:600;margin-right:.25rem}
a.tag.ex{background:#e3efe0;border-radius:3px;padding:0 .2em}
.todo{color:var(--mute);font-style:italic}
a.exl{font:600 12px system-ui,sans-serif;text-decoration:none;white-space:nowrap;margin-left:.3em}
.abstract{background:var(--pale);padding:.6rem 1rem;border-radius:6px;margin:1rem 0}
.cov{font:14px/1.5 system-ui,sans-serif}
p.exp{margin:-.2rem 0 .6rem}
.upd{color:var(--mute);font-size:.9em}a.cl{text-decoration:none}.up{margin:.2em 0 .6em;font:14px/1.4 system-ui,sans-serif}.up a{text-decoration:none}a.cl code{color:var(--link);border-bottom:1px solid var(--rule)}
footer{color:var(--mute);font-size:.85em;border-top:1px solid var(--rule);margin-top:3rem;padding-top:1rem}
"""


def bridge(here):
    items = [("paper", "manuscript.html", "Paper", "Preprints.org v2, as a web page"),
             ("supp", "supplement.html", "Supplementary Materials", "what each result rests on"),
             ("expl", "explainer.html", "Explainer", "§3 and §8 as checked chunks, paper to code"),
             ("code", f"{GH}/tree/{COMMIT}", "Code", f"GitHub, commit {COMMIT}")]
    items = [i for i in items if i[0] != here]
    return '<nav class="bridge" style="grid-template-columns:repeat(' + str(len(items)) + ',minmax(0,1fr))" aria-label="Paper, supplement, explainer and code">' + "".join(
        f'<a href="{u}"><b>{t}</b>{d}</a>' for k, u, t, d in items) + "</nav>"


MATHJAX = ('<script>window.MathJax={tex:{tags:"none"},svg:{fontCache:"global"},startup:{pageReady:()=>MathJax.startup.defaultPageReady().then(()=>{const t=location.hash&&document.getElementById(decodeURIComponent(location.hash.slice(1)));if(t)t.scrollIntoView();})}};</script>\n'
           '<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-svg.js"></script>')


def page(title, body, here, math=False, src="the LaTeX sources"):
    return f"""<!DOCTYPE html>
<html lang="en-GB">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title}</title>
<style>{CSS}</style>
{MATHJAX if math else ""}
</head>
<body>
{bridge(here)}
<main>
{body}
<footer>© 2026 Douglas Steele. Text licensed under <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>.
Generated from {src} by <code>build_webpages.py</code>;
the PDF of the preprint (Preprints.org v2, <a href="{DOI}">{DOI_TXT}</a>) is the version of record.</footer>
</main>
</body>
</html>
"""


def build_explainer(src):
    s = src.read_text(encoding="utf-8")
    n = 0

    def supp(m):
        nonlocal n
        name = m.group(2)
        n += 1
        return f'<a class="lk" href="supplement.html#s6-{slug(name)}">{m.group(1)}'
    s = re.sub(r'<a class="lk" href="https://doi\.org/10\.20944/preprints202612\.0774\.v1">'
               r'(↑ Supplement S6 “([^”]+)”[^<]*)', supp, s)
    s = s.replace("Supplementary Materials S6 (PDF p. 23)", "Supplementary Materials S6 (web page)")
    s = s.replace('href="https://dsteele3141.github.io/Dynamic-Theory-YM/webpages/', 'href="')
    return s, n


def main():
    expl = pathlib.Path(sys.argv[1])
    if len(sys.argv) > 2:
        tree = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8").split()
    else:
        tree = subprocess.check_output(
            ["gh", "api", f"repos/dsteele3141/Dynamic-Theory-YM/git/trees/{COMMIT}?recursive=1",
             "--jq", '.tree[]|select(.type=="blob")|.path'], text=True).split()
    OUT.mkdir(exist_ok=True)

    e, n = build_explainer(expl)
    pages = {"explainer.html": e}
    for name, (_, rel) in EXPLAINERS.items():
        if rel:
            pages[name] = build_explainer(expl.parent / rel)[0]
    cov = coverage(pages)

    body, miss, sec_tags, alltags, smlab = build_supplement(tree, cov)
    title = ('<h1 class="title">The Standard Model sector of Dynamic Theory beyond tree level</h1>\n'
             '<p class="sub">Supplementary Materials · Douglas Steele · web version with anchors; '
             f'section, table and equation numbers are those of the <a href="{DOI}">PDF</a> (Preprints.org v2)</p>')
    toc = "".join(f'<li><a href="#{m.group(1)}">{m.group(2)}</a> {re.sub(r"<[^>]+>", "", m.group(3))}</li>'
                  for m in re.finditer(r'<section id="([^"]+)" class="level1">\n<h1><a class="hn" href="#[^"]+">([^<]*)</a> (.*?)</h1>', body))
    (OUT / "supplement.html").write_text(
        page("Supplementary Materials: The Standard Model sector of Dynamic Theory beyond tree level",
             title + f'<nav aria-label="Contents"><ol style="list-style:none;padding:0">{toc}</ol></nav>\n' + body,
             "supp", math=True, src="the LaTeX source of the Supplementary Materials"), encoding="utf-8", newline="\n")

    msbody, mslab = build_manuscript(sec_tags, cov, smlab)
    mstitle = ('<h1 class="title">The Standard Model sector of Dynamic Theory beyond tree level</h1>\n'
               '<p class="sub">Douglas Steele, University of Dundee '
               '(<a href="https://orcid.org/0000-0002-9822-8753">ORCID 0000-0002-9822-8753</a>) · '
               f'Preprints.org version 2, <a href="{DOI}">{DOI_TXT}</a> (<a href="{PREPRINT}">preprint page</a>) · '
               'web version with anchors; numbering as in the PDF. Under each section, '
               '<b>Explainer ↓</b>, <b>Supplement ↓</b> and <b>Code ↓</b> lead down to the explanation, '
               'the evidence and the code; green tags have an Explainer chunk.</p>')
    mstoc = "".join(f'<li><a href="#{m.group(1)}">{m.group(2)}</a> {re.sub(r"<[^>]+>", "", m.group(3))}</li>'
                    for m in re.finditer(r'<section id="([^"]+)" class="level1">\n<h1><a class="hn" href="#[^"]+">([^<]*)</a> (.*?)</h1>', msbody)
                    if m.group(2))
    (OUT / "manuscript.html").write_text(
        page("The Standard Model sector of Dynamic Theory beyond tree level (v2)",
             mstitle + f'<nav aria-label="Contents"><ol style="list-style:none;padding:0">{mstoc}</ol></nav>\n' + msbody,
             "paper", math=True, src="the LaTeX source of the manuscript"), encoding="utf-8", newline="\n")

    for name, text in pages.items():
        (OUT / name).write_text(text, encoding="utf-8", newline="\n")

    done = [t for t in alltags if t in cov]
    todo = [t for t in alltags if t not in cov]
    rows = "".join(
        f'<tr><td><a href="manuscript.html#{ms}">§{mslab[ms][0]}</a></td>'
        f'<td><a href="supplement.html#{sm}">{smlab[sm][0]}</a></td>'
        f'<td>{" ".join(("<a class=\"tag ex\" href=\"" + cov[t][0] + "\">" + t + "</a>") if t in cov else ("<a class=\"tag\" href=\"supplement.html#tag-" + t + "\">" + t + "</a>") for t in sec_tags.get(sm, []))}</td></tr>'
        for ms, sm in MS2SM.items())
    cited = {t for sm in MS2SM.values() for t in sec_tags.get(sm, [])}
    other = [t for t in alltags if t not in cited]
    if other:
        rows += ('<tr><td>—</td><td><a href="supplement.html#sec:index">S10</a> (tooling and audits)</td><td>'
                 + " ".join((f'<a class="tag ex" href="{cov[t][0]}">{t}</a>' if t in cov else
                             f'<a class="tag" href="supplement.html#tag-{t}">{t}</a>') for t in other) + "</td></tr>")
    idx = f"""<h1 class="title">The Standard Model sector of Dynamic Theory beyond tree level</h1>
<p class="sub">Web pages that go with the preprint and this repository. Each layer compresses the one below it: the paper compresses the Supplementary Materials, which compress the code. The links run top-down, one to many.</p>
<ul>
<li><a href="manuscript.html"><b>The paper</b></a> (Preprints.org v2, <a href="{DOI}">{DOI_TXT}</a>): the argument, without code. Under each section, links lead down to its Explainer chunks, its supplement section and its code.</li>
<li><a href="supplement.html"><b>Supplementary Materials</b></a>: what each result rests on, with a code index (tags L, S, M, T, G, N, Q, E) linking every tag to its file and to its Explainer chunk.</li>
<li><a href="explainer.html"><b>Explainer</b></a>: the code explained before you read it, as a hierarchy of short statements, each tied to a paragraph of the paper and to the Lean theorem or script it stands for, at three reading levels (Physics first; Everyday and Lean as alternatives). So far: <a href="construction.html">what the imported Yang–Mills construction proves</a>, <a href="colour.html">§3, the constructed colour sector</a>, <a href="mass-axis.html">§4, the mass axis</a>, <a href="truncation.html">§5, the truncation ansatz</a>, <a href="quarks.html">§6, quarks</a>, <a href="electroweak.html">§7, the electroweak sector</a>, and <a href="explainer.html">§8, the mass gap</a>.</li>
<li><a href="{GH}/tree/{COMMIT}"><b>The code</b></a>: Lean, SageMath, Python and C, at commit {COMMIT}.</li>
</ul>
<h2>For mathematicians</h2>
<p>What is proved is stated in Lean. The Explainer’s Lean level shows each statement abridged, with a link to the full statement and all its hypotheses. Every Lean result uses only Lean’s three standard logical axioms (<code>propext</code>, propositional extensionality; <code>Classical.choice</code>, the axiom of choice; <code>Quot.sound</code>, soundness of quotients) and no <code>sorry</code> (Lean’s placeholder for a missing proof, which compiles with a warning): the bridge’s audit fails its build otherwise, and the lattice and continuum-gap results are checked by axiom audits (supplement S1, S9). This checks the logic, not the modelling: which inputs are adopted rather than derived is listed in each Explainer page, and a hypothesis can be strong without adding an axiom, so the statements and definitions still need reading. What the imported Yang–Mills construction proves, its definitions set beside the Wightman and Osterwalder–Schrader axioms, is on <a href="construction.html">its own page</a>. For the mass gap, the one open hypothesis H and the conclusion are <a href="explainer.html#h-written-out">written out in conventional notation</a>. Where to start: the strong-coupling clustering theorem <a href="{GH}/blob/{COMMIT}/lean/lgt-su3/LGT/MassGap/SU3Averaged.lean#L592"><code>su3_mass_gap_4d_of_lt_19</code></a> (paper §8, supplement S6, <a href="explainer.html#step-a">Explainer step A</a>) and the conditional continuum gap <a href="{GH}/blob/{COMMIT}/lean/ym-gap/ConditionalGap.lean#L1497"><code>constructed_conditional_gap</code></a>, whose one open hypothesis H is <a href="{GH}/blob/{COMMIT}/lean/ym-gap/ConditionalGap.lean#L671"><code>ClusterHypothesis</code></a>. The Physics-level sentence of each main card in the Explainer was checked against its Lean statement by a round trip: an independent model, given the vocabulary but not the statement, wrote a Lean statement from the sentence alone, and Lean derived each statement from the other (each card says whether it passed; a few cards built from others were not tested separately). The identifications that connect DT to the construction, and the construction’s consequences for DT, are explained in <a href="colour.html">§3</a>, starting from the endpoint <a href="{GH}/blob/{COMMIT}/01_code/lean/bridge/YangMillsBridge/Existence.lean#L135"><code>dt_pure_colour_sector</code></a>. A Lean check certifies the formal statements; whether the definitions mean what their names say is argued in the supplement (S1, S3).</p>
<h2>Coverage: which code is explained so far</h2>
<p class="cov">A tag (L1, G4, …) is the supplement’s label for one piece of code: a Lean file, a SageMath or Python script, or a results file. {len(done)} of {len(alltags)} code-index tags have an Explainer chunk (green){"; the rest are listed in the supplement’s code index and are to come" if len(done) < len(alltags) else ": every piece of code the paper cites is explained"}.</p>
<table class="cov"><tr><th>Paper</th><th>Supplement</th><th>Code tags</th></tr>{rows}</table>
"""
    (OUT / "index.html").write_text(page("Dynamic Theory YM: paper, supplement, explainer, code", idx, "index"),
                                    encoding="utf-8", newline="\n")
    print(f"manuscript.html, supplement.html, explainer.html ({n} supplement links rewritten), index.html")
    print(f"coverage: {len(done)}/{len(alltags)} tags explained: {' '.join(done)}")
    print(f"to come: {' '.join(todo)}")
    orphan = sorted(set(cov) - set(alltags))
    if orphan:
        sys.exit(f"Explainer tags not in the code index: {orphan}")
    if miss:
        print("unresolved code-index names:", "; ".join(miss))
    check_links()


# Files deliberately left without a direct link: Lean import-only roots (no mathematics).
NO_LINK_NEEDED = {"lean/lgt-su3/LGT.lean", "01_code/lean/bridge/YangMillsBridge.lean"}


def check_links():
    """Fail on broken internal anchors; fail if a code file the supplement links is not
    linked from any Explainer page; report code files linked from nowhere (a link to a
    containing folder counts)."""
    pages = {f.name: f.read_text(encoding="utf-8") for f in OUT.glob("*.html")}
    ids = {n: set(re.findall(r'\bid="([^"]+)"', t)) for n, t in pages.items()}
    bad = []
    for n, t in pages.items():
        for tgt, anc in re.findall(r'href="(?:https://dsteele3141\.github\.io/Dynamic-Theory-YM/webpages/)?'
                                   r'([a-z0-9-]+\.html)#([^"]+)"', t):
            if tgt in pages and "${" not in anc and html.unescape(anc) not in ids[tgt]:
                bad.append(f"{n} -> {tgt}#{anc}")
        for anc in re.findall(r'href="#([^"]+)"', t):
            if anc and "${" not in anc and html.unescape(anc) not in ids[n]:
                bad.append(f"{n} -> #{anc}")
    if bad:
        sys.exit("broken internal links:\n  " + "\n  ".join(sorted(set(bad))))
    if not SRC:
        print("note: DTYM_SRC not given, code-link coverage not checked")
        return
    root = pathlib.Path(SRC)
    code = sorted(str(f.relative_to(root)).replace("\\", "/") for f in root.rglob("*")
                  if f.suffix in (".lean", ".py", ".sage", ".c") and ".lake" not in f.parts)
    lk = re.compile(r'href="https://github\.com/dsteele3141/Dynamic-Theory-YM/(?:blob|tree)/[^/"]+/([^"#]+)')
    targets = {n: set(lk.findall(t)) for n, t in pages.items()}
    expl = set().union(*(v for n, v in targets.items() if n in EXPLAINERS))
    anywhere = set().union(*targets.values())
    def linked(f, among):
        return f in among or any(f.startswith(d.rstrip("/") + "/") for d in among)
    sm_only = [f for f in code if f in targets.get("supplement.html", set()) and not linked(f, expl)]
    if sm_only:
        sys.exit("code files linked by the supplement but by no Explainer page:\n  " + "\n  ".join(sm_only))
    nowhere = [f for f in code if f not in NO_LINK_NEEDED and not linked(f, anywhere)]
    print(f"link check: anchors OK; {len(code) - len(nowhere)}/{len(code)} code files linked"
          + (f"; linked from nowhere: {', '.join(nowhere)}" if nowhere else ""))


if __name__ == "__main__":
    main()
