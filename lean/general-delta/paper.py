"""Check the numbered paper inventory against the PDF and the Lean registry.

PDF extraction is optional. The normal audit uses the digest-pinned table,
so building and replaying the Lean project needs neither the PDF nor pypdf.
"""
from collections import Counter
from pathlib import Path
import re

from audit import HERE, PREFIX, digest, headers, matches, read, require, tsv, write


PDF = "993D4744BF8C6022F3C044B3FDDD3CCE498A197996CA552EA84B8FA3110FBD30"
INDEX = "3495235752E1C662AD6C68409954714FFB3771BCC8C20E7C8DEE0410A7562A60"
FOLDER = HERE / "paper"
FIELDS = ["Number", "Status", "Statement", "Proof", "Supporting", "Scope"]
DEFAULTS = ("Paper.S5.DefaultTransversal", "Paper.S5.defaultTransversal")
EMPTY_ONLY = ("Paper.S5.EmptyOnlyFails", "Paper.S5.emptyOnlyFails")
PRIMITIVES = ("Paper.S6.Primitives", "Paper.S6.primitives")
SHORT = ("Paper.S6.Orders.ShortPotentials", "Paper.S6.Orders.shortPotentials")
UNRESTRICTED = ("Paper.S6.Orders.UnrestrictedFails", "Paper.S6.Orders.unrestrictedFails")
QUALIFICATIONS = {"5.8": (DEFAULTS, [EMPTY_ONLY]), "6.8": (PRIMITIVES, [SHORT, UNRESTRICTED])}


def headings():
    path = FOLDER / "headings.tsv"
    require(digest(path) == INDEX, "Numbered paper inventory changed. Recheck the source edition.")
    return list(tsv(path))


def check_pdf(path):
    import pypdf
    require(digest(path) == PDF, "The supplied paper is a different edition")
    doc = pypdf.PdfReader(path)
    found = {}
    for anchor, dest in doc.named_destinations.items():
        key = re.fullmatch(r"(theorem|lemma|proposition|corollary)\.(\d+\.\d+)", anchor)
        if not key:
            continue
        kind, num = key.groups()
        require(num not in found, f"Ambiguous PDF destination for {num}")
        found[num] = (kind.title(), doc.get_destination_page_number(dest) + 1)
    table = headings()
    require(found == {r["Number"]: (r["Kind"], int(r["Page"])) for r in table},
            "Number, kind or page differs from named destinations")
    texts = {}
    def compact(s):
        return "".join(s.split()).replace("∆", "Δ")
    for r in table:
        n = int(r["Page"])
        if n not in texts:
            texts[n] = compact(doc.pages[n-1].extract_text())
        title = r["Kind"] + r["Number"] + "(" + r["Title"] + ")"
        require(compact(title) in texts[n], f"Heading differs on page {n}: {title}")
    print(f"Matched {len(found)} destinations and printed headings in {len(doc.pages)} pages.")


def sections(loose=False):
    out = {}
    for path in sorted(FOLDER.glob("section*.tsv")):
        sec = path.stem.removeprefix("section")
        for r in tsv(path):
            require(list(r) == FIELDS and all(x and x.strip() == x for x in r.values()),
                    f"Malformed row in {path}: {r}")
            n = r["Number"]
            require(n.startswith(sec + ".") and n not in out, f"Misplaced or repeated number {n}")
            require(r["Status"] in {"PROVED", "QUALIFIED", "PARTIAL", "OPEN"}, f"Check status at {n}")
            require((n in QUALIFICATIONS) == (r["Status"] == "QUALIFIED"),
                    f"Check the qualification at {n}")
            if n in QUALIFICATIONS:
                primary, extra = QUALIFICATIONS[n]
                require((r["Statement"], r["Proof"]) == primary and
                        all(pair[1] in r["Supporting"].split() for pair in extra),
                        f"Keep the precise hypothesis and counterexample at {n}")
            require((r["Proof"] == "-") == (r["Statement"] == "-") == (r["Status"] == "OPEN"),
                    f"Supply both a statement and proof for a nonempty match at {n}")
            require("|" not in r["Scope"], f"Unescaped Markdown table separator at {n}")
            out[n] = r
    expected = [r["Number"] for r in headings()]
    require(not out.keys() - set(expected), f"Unexpected paper results {out.keys() - set(expected)}")
    if not loose:
        require(out.keys() == set(expected), f"Missing results {set(expected) - out.keys()}")
        require((out["1.3"]["Statement"], out["1.3"]["Proof"], out["1.3"]["Status"]) ==
                ("GeneralDelta", "generalDelta", "PROVED"), "Preserve the challenge match for 1.3")
    return out


def summary():
    return dict(Counter(r["Status"] for r in sections().values()))


def check(rows, reviews, refresh=False, loose=False, complete=False):
    mapping = sections(loose and not complete)
    stats = Counter(r["Status"] for r in mapping.values())
    print("Numbered results", dict(stats), "of", len(headings()))
    if complete:
        require(stats["PROVED"] == len(headings()) - len(QUALIFICATIONS) and
                stats["QUALIFIED"] == len(QUALIFICATIONS),
                "Resolve all headings, with proofs and counterexamples for 5.8 and 6.8(3)")
    if loose:
        return
    files = {n: f for f, n in reviews}
    registry = {(r["Statement"], r["Proof"]): r["Status"] for r in rows}

    def checked_pair(pair):
        require(registry.get(pair) == "PROVED", f"Missing direct proof for {pair}")
        for short in pair:
            full = PREFIX + short
            require(full in files and reviews[files[full], full]["Verdict"] == "MATCH",
                    f"Missing independent endpoint review of {short}")

    def link(name, kind="theorem"):
        if name == "-":
            return "—"
        f = files.get(PREFIX + name)
        require(f, f"Unreviewed paper reference {name}")
        loc = [line for line, local, typ in headers(f) if typ == kind and matches(PREFIX + name, local)]
        require(len(loc) == 1, f"Cannot find a unique {kind} for {name} in {f}")
        return f"[`{name}`]({f}#L{loc[0]})"

    remaining = (f"**{stats['PARTIAL']}** matches are partial and **{stats['OPEN']}** are open. "
                 if stats["PARTIAL"] or stats["OPEN"] else "")
    lines = ["# Strongly Polynomial Integer Linear Programming with Bounded Subdeterminants", "",
             "Jonathan Bodine and Phillip Kerger · 1 January 2027 · 104 pages", "",
             "The [standalone challenge](challenge-general-delta.lean) is the formal statement "
             "of Theorem 1.3. Its equivalence to [`GeneralDelta`](GeneralDeltaChallenges/Main.lean) "
             "is definitional.", "",
             f"The paper has **{len(mapping)} numbered results**. "
             f"**{stats['PROVED']}** have direct or stronger matches. "
             f"**Theorem 5.8** and **Lemma 6.8(3)** have qualified matches. {remaining}"
             "Only theorems, lemmas, propositions and corollaries count. "
             "Problem 1.4 is the [input and output contract](GeneralDeltaChallenges/Paper1.lean) "
             "of Theorem 1.5.", "",
             "The statement link opens a Lean proposition. The proof link opens a theorem of that "
             "type. The [full registry](STATEMENTS.md) also indexes the intermediate results. "
             "Supporting links point to selected steps. The [proof notes](DIFFERENCES.md) "
             "explain where the formalization takes a different route or uses a convention "
             "that matters for the statement.", "",
             f"The [source inventory](paper/headings.tsv) uses PDF SHA-256 `{PDF.lower()}`. "
             "To check all printed headings and destinations, run "
             "`python3 audit.py --paper-pdf /path/to/delta-modular-IP.pdf` with pypdf installed. "
             "See the [verification guide](verification/README.md) for the Lean replay.", ""]
    for _, extra in QUALIFICATIONS.values():
        for pair in extra:
            checked_pair(pair)
    lines += ["## The default condition in Theorem 5.8", "",
              "Under the convention from Paper I, each realized pattern has a zero-cost label "
              "and the empty pattern admits label zero at zero cost. With this assumption, "
              f"{link(DEFAULTS[1])} proves the transversal bound. "
              f"Lean also proves a [counterexample]({files[PREFIX + EMPTY_ONLY[1]]}) to the "
              f"weaker reading in {link(EMPTY_ONLY[0], 'definition')}. "
              "If only the empty pattern needs a free label, take the trivial group, "
              "give each selected vertex reward one and charge one per selected vertex "
              "using singleton terms. The uncrossing inequalities hold with zero slack, "
              "but every transversal must contain all the vertices. The proof of Theorem 1.3 "
              "is independent of this issue.", ""]
    lines += ["## Potentials inside a piece in Lemma 6.8(3)", "",
              "The DAG, radius and crossing bounds hold as stated. The parenthetical "
              "inference about potentials needs a restriction on the arcs. "
              f"{link(SHORT[1])} gives one potential that works simultaneously for all "
              "internal arcs shorter than ½. The assumption on nonzero-gain cycles does "
              f"not force consistency on longer arcs. In {link(UNRESTRICTED[1])}, two "
              "vertices are joined by a zero-length digon of gain zero and a parallel "
              "unit-length arc of gain one modulo two. Every nonzero-gain cycle has "
              "length at least one, yet no potential fits both parallel arcs. The Lean "
              "proof of Theorem 6.9 avoids the unrestricted assertion.", ""]
    previous = None
    for meta in headings():
        n = meta["Number"]
        sec = n.split(".")[0]
        if sec != previous:
            previous = sec
            lines += [f"## Section {sec}", "", "| Result and page | Status | Statement | Proof | Coverage |",
                      "| --- | --- | --- | --- | --- |"]
        r = mapping[n]
        stmt, proof = r["Statement"], r["Proof"]
        if r["Status"] != "OPEN":
            status = registry.get((stmt, proof))
            require(status in {"PROVED", "REDUCTION"}, f"Unregistered paper pair at {n}: {stmt}, {proof}")
            if r["Status"] in {"PROVED", "QUALIFIED"}:
                checked_pair((stmt, proof))
        support = r["Supporting"].split()
        note = r["Scope"]
        if support != ["-"]:
            note += " See " + ", ".join(link(name) for name in support) + "."
        name = f"**{meta['Kind']} {n}** (p. {meta['Page']})<br>{meta['Title']}"
        lines.append(f"| {name} | {r['Status']} | {link(stmt, 'definition')} | {link(proof)} | {note} |")
    doc = "\n".join(lines) + "\n"
    path = HERE / "PAPER.md"
    if refresh:
        write(path, doc)
    require(path.exists() and read(path) == doc, "Regenerate PAPER.md with audit.py --refresh")
