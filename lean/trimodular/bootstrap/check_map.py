"""Check the released TeX and Appendix D against the audited statement index."""
from pathlib import Path
import re
import sys

PROJECT = Path(__file__).resolve().parents[1]
PAPER = PROJECT.parents[1] / "trimodular-ip"
sys.path.insert(0, str(PROJECT))
import audit


def mapping():
    saved = list(audit.tex_inventory())
    audit.PAPER = PAPER / "source"
    current = list(audit.tex_inventory())
    cols = ("Label", "Kind", "Title", "Number", "Section")
    for a, b in zip(saved, current, strict=True):
        if any(a[col] != b[col] for col in cols):
            raise SystemExit(f"Inventory mismatch at {a['Label']}")
    index = (PROJECT / "STATEMENTS.md").read_text(encoding="utf-8").splitlines()
    appendix = (audit.PAPER / "sections/appendix.tex").read_text(encoding="utf-8")
    table = re.findall(r"^(Theorem|Proposition|Corollary)~\\ref\{([^}]+)\} & "
                       r"\\texttt\{([^}]+)\} & \\texttt\{([^}]+)\}", appendix, re.M)
    expected, links = [], []
    for row in current:
        n, kind, label = row["Number"], row["Kind"], row["Label"]
        line, = (line for line in index if line.startswith(f"| [{n}]("))
        statement, solution = line.split("|")[3].strip().split("<br>")
        name, path = re.fullmatch(r"\[`([^`]+)`\]\(([^)]+)\)", statement).groups()
        filename = path.split("#")[0].removeprefix("TrimodularChallenges/")
        if kind in {"theorem", "proposition", "corollary"}:
            expected.append((kind.title(), label, name, filename))
        src = f"source/sections/{row['Section']}.tex#L{row['Line']}"
        pair = [x.replace("](", "](../lean/trimodular/") for x in (statement, solution)]
        title = "Claim" if kind == "stepclaim" else kind.title()
        links.append(f"| [{title} {n}]({src}) | {pair[0]} | {pair[1]} |")
    if len(current) != 72 or len(expected) != 15 or table != expected:
        raise SystemExit("Check the result count and Appendix D table")
    return "\n".join(links) + "\n"


if __name__ == "__main__":
    text = mapping()
    if text not in (PAPER / "SCOPE.md").read_text(encoding="utf-8"):
        raise SystemExit("Current manuscript links in SCOPE.md are stale")
    print("Matched 72 result identifiers and all 15 Appendix D entries.")
