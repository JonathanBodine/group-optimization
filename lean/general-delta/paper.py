"""Audit the numbered results of the revised Δ-modular paper.

The normal Lean build uses the digest-pinned inventory. The optional source
checks take the compiled PDF and/or the corresponding paper directory.
"""
from collections import Counter
import hashlib
import re

from audit import HERE, PREFIX, declaration_line, digest, public_files, read, require, tsv, write


COMMIT = "a2c0146ea7b02a43ab36bee7d6e0aa689a24c7d9"
PDF = "F3B802313C54F46F8F569C53857F72E1AE1C64063DEF04D69D8516BF7A02C7FA"
INDEX = "E23D027E12FBFE9371098736C99B1622C786F5C68AD4B945A5FE16FCD1B7D58D"
FOLDER = HERE / "paper"
FIELDS = ["Number", "Status", "Statement", "Proof", "Supporting", "Scope"]
KINDS = {"theorem": "Theorem", "tooltheorem": "Theorem", "lemma": "Lemma",
         "corollary": "Corollary", "proposition": "Proposition", "observation": "Observation",
         "claim": "Claim", "stepclaim": "Claim"}
MAIN = ("Astra.LabelledIP", "Astra.labelledIP")


def headings():
    path = FOLDER / "headings.tsv"
    require(digest(path) == INDEX, "Numbered inventory changed. Recheck the source edition.")
    table = list(tsv(path))
    for key in ("Number", "Anchor", "Label", "StatementSHA256"):
        require(len({row[key] for row in table}) == len(table), f"Ambiguous heading {key}")
    return table


def codes():
    return {row["StatementSHA256"][:16]: row["Number"] for row in headings()}


def number(anchor):
    kind, n = anchor.split(".", 1)
    if kind in ("stepclaim", "tooltheorem"):
        s = n.split(".")
        n = ".".join(s[:-1] + [chr(64 + int(s[-1]))])
    return n


def check_pdf(path):
    import pypdf
    require(digest(path) == PDF, "The supplied paper is a different edition")
    doc = pypdf.PdfReader(path)
    found = []
    for key, dest in doc.named_destinations.items():
        kind = key.partition(".")[0]
        if kind in KINDS:
            found.append((doc.get_destination_page_number(dest) + 1, -float(dest.top),
                          key, number(key), KINDS[kind]))
    data = [(p, a, n, k) for p, _, a, n, k in sorted(found)]
    require(data == [(int(r["Page"]), r["Anchor"], r["Number"], r["Kind"]) for r in headings()],
            "Result number, type, order or page differs from the PDF destinations")
    print(f"Matched {len(found)} PDF destinations in {len(doc.pages)} pages.")


def check_tex(path):
    inputs = re.findall(r"\\input\{sections/(.*?)\}", read(path / "main.tex"))
    pattern = re.compile(r"\\begin\{(" + "|".join(KINDS) + r")\}(.*?)\\end\{\1\}", re.S)
    data = []
    for file in inputs:
        src = read(path / "sections" / (file + ".tex"))
        for m in pattern.finditer(src):
            body = m[2].strip()
            if body.startswith("["):
                depth = 0
                for i, ch in enumerate(body):
                    depth += (ch == "[") - (ch == "]")
                    if not depth:
                        body = body[i+1:].strip()
                        break
            label = re.match(r"\\label\{([^}]+)\}", body)
            require(label, f"Missing label in {file} near {body[:36]}")
            statement = body[label.end():].strip()
            data.append((file + ".tex", src.count("\n", 0, m.start()) + 1, m[1],
                         label[1], hashlib.sha256(statement.encode()).hexdigest()))
    require(data == [(r["File"], int(r["Line"]), r["Anchor"].split(".")[0], r["Label"],
                      r["StatementSHA256"]) for r in headings()],
            "The supplied TeX statements do not match the numbered source inventory")
    print(f"Matched {len(data)} statement hashes, labels and TeX source locations.")


def sections(loose=False):
    out = {}
    for path in sorted(FOLDER.glob("astra-*.tsv")):
        for r in tsv(path):
            require(list(r) == FIELDS and all(x and x.strip() == x for x in r.values()),
                    f"Malformed row in {path}: {r}")
            n = r["Number"]
            require(n not in out, f"Misplaced or repeated number {n}")
            require(r["Status"] in {"PROVED", "PARTIAL", "OPEN"}, f"Check status at {n}")
            require((r["Proof"] == "-") == (r["Statement"] == "-") == (r["Status"] == "OPEN"),
                    f"Supply both a statement and proof for a nonempty match at {n}")
            require("|" not in r["Scope"], f"Unescaped Markdown table separator at {n}")
            out[n] = r
    expected = [r["Number"] for r in headings()]
    require(not out.keys() - set(expected), f"Unexpected paper results {out.keys() - set(expected)}")
    if not loose:
        require(out.keys() == set(expected), f"Missing results {set(expected) - out.keys()}")
        require((out["1.1"]["Statement"], out["1.1"]["Proof"], out["1.1"]["Status"]) ==
                (*MAIN, "PROVED"), "Preserve the challenge match for 1.1")
    return out


def checked(mapping):
    """Bind each independent statement review to this text and both Lean names."""
    expected = {r["Number"]: r["StatementSHA256"] for r in headings()}
    records = {}
    keys = ["Number", "StatementSHA256", "Statement", "Proof", "Verdict", "Scope"]
    for path in sorted(FOLDER.glob("checked-*.tsv")):
        for i, row in enumerate(tsv(path), 2):
            require(list(row) == keys, f"Unexpected fields in {path}:{i}")
            n = row["Number"]
            require(n in mapping and n not in records, f"Unexpected or repeated review at {n}")
            require(row["StatementSHA256"] == expected[n] and
                    all(row[k] == mapping[n][k] for k in ("Statement", "Proof")),
                    f"The text or Lean names have changed since the review of {n}")
            require(row["Verdict"] == "MATCH" and row["Scope"].strip(),
                    f"Missing or unresolved review of {n}")
            records[n] = f"paper/{path.name}#L{i}"
    require(records.keys() == set(mapping), f"Missing reviews {set(mapping) - records.keys()}")
    return records


def summary():
    return dict(Counter(r["Status"] for r in sections().values()))


def check(rows, reviews, refresh=False, loose=False, complete=False):
    mapping = sections(loose and not complete)
    stats = Counter(r["Status"] for r in mapping.values())
    print("Numbered results", dict(stats), "of", len(headings()))
    if complete:
        require(stats["PROVED"] == len(headings()), "All numbered claims must be proved")
    if loose:
        return
    review_links = checked(mapping)
    files = public_files(reviews)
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
        line = declaration_line(f, PREFIX + name, kind)
        return f"[`{name}`]({f}#L{line})"

    remaining = (f"**{stats['PARTIAL']}** matches are partial and **{stats['OPEN']}** are open. "
                 if stats["PARTIAL"] or stats["OPEN"] else "")
    lines = ["# A Strongly Polynomial Algorithm for Δ-Modular Integer Programming", "",
             "Jonathan Bodine and Phillip Kerger · 507 pages", "",
             "The [standalone challenge](challenge-general-delta.lean) expands **Theorem 1.1**. "
             "Its definitional equality to [the labelled IP statement](GeneralDeltaChallenges/AstraMain.lean) "
             "is checked independently of [the proof](GeneralDeltaIP/AstraMain/Theorem.lean).", "",
             f"Of **{len(mapping)} numbered results**, **{stats['PROVED']}** have direct, equivalent "
             f"or stronger Lean matches. {remaining}"
             "This includes Theorems A, B and C, the numbered claims within proofs and Observation D.32. "
             "Definitions, remarks and open questions are outside the result count.", "",
             "Each statement link opens a Lean proposition. Its proof link opens a theorem of exactly "
             "that type. The coverage column identifies changes of representation and links supporting "
             "lemmas. The status links to the independent statement review. "
             "See the [proof notes](DIFFERENCES.md) for changes of proof and the "
             "[statement index](STATEMENTS.md) for the rest of the library.", "",
             f"The [inventory](paper/headings.tsv) records the PDF destination and TeX source for each "
             f"result at manuscript revision `{COMMIT}`. The PDF SHA-256 is `{PDF.lower()}`. "
             "With a manuscript checkout, run `python3 audit.py --paper-pdf "
             "output/pdf/Astra-Delta-Modular-IP.pdf --paper-tex paper` using the paths from "
             "that checkout. The PDF check uses pypdf. The [Lean replay](verification/README.md) "
             "needs neither the paper nor pypdf.", ""]
    previous = None
    for meta in headings():
        n = meta["Number"]
        sec = n.split(".")[0] if "." in n else "3"
        if sec != previous:
            previous = sec
            part = "Section" if sec.isdigit() else "Appendix"
            lines += [f"## {part} {sec}", "", "| Result and page | Status | Statement | Proof | Coverage |",
                      "| --- | --- | --- | --- | --- |"]
        r = mapping[n]
        stmt, proof = r["Statement"], r["Proof"]
        if r["Status"] != "OPEN":
            status = registry.get((stmt, proof))
            require(status in {"PROVED", "REDUCTION"}, f"Unregistered paper pair at {n}: {stmt}, {proof}")
            if r["Status"] == "PROVED":
                checked_pair((stmt, proof))
        support = r["Supporting"].split()
        note = r["Scope"]
        if support != ["-"]:
            note += " See " + ", ".join(link(name, None) for name in support) + "."
        name = f"<a name=\"result-{n}\"></a>**{meta['Kind']} {n}** (p. {meta['Page']})"
        if meta["Title"] != "—":
            name += "<br>" + meta["Title"]
        lines.append(f"| {name} | [{r['Status']}]({review_links[n]}) | "
                     f"{link(stmt, 'definition')} | {link(proof)} | {note} |")
    doc = "\n".join(lines) + "\n"
    path = HERE / "PAPER.md"
    if refresh:
        write(path, doc)
    require(path.exists() and read(path) == doc, "Regenerate PAPER.md with audit.py --refresh")
