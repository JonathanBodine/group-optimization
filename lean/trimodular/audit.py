"""Check manuscript links, endpoint types and dependencies, and statement reviews.

Adapted from the formal/manuscripts audit workflow at 3f6c55eeac03.
Run in trimodular/ with Python 3.10+. --refresh updates the Markdown index,
the umbrella imports and the independent statement printer. --write-report archives the results of a strict
kernel replay. Other outputs are under .lake/trimodular-audit.
"""

import argparse
from collections import Counter, defaultdict
import csv
from graphlib import CycleError, TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

import evidence

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "manuscripts/trimodular-ip"
AUDIT = HERE / ".lake/trimodular-audit"
ALL = HERE / "TrimodularIP/All.lean"
PREFIX = "GroupOptimization.TrimodularIP."
STATUSES = ("PROVED", "CONDITIONAL", "PARTIAL", "STATED", "OPEN")
TRUSTED = evidence.TRUSTED


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def tsv(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()[:16].upper()


def read(path):
    return path.read_text(encoding="utf-8")


def write(path, contents):
    data = contents.encode("utf-8")
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def tex_inventory():
    """Reproduce the counters for this manuscript's TeX conventions."""
    preamble = read(PAPER / "shared/preamble.tex")
    shared = ("lemma", "corollary", "proposition", "claim", "observation",
              "definition", "example", "remark")
    expected = {r"\newtheorem{theorem}{Theorem}[section]",
                r"\newtheorem{stepclaim}{Claim}[section]",
                *(rf"\newtheorem{{{k}}}[theorem]{{{k.capitalize()}}}" for k in shared)}
    counters = set(re.findall(r"^\\newtheorem[^\n]*", preamble, re.M))
    require(counters == expected and
            r"\renewcommand{\thestepclaim}{\thesection.\Alph{stepclaim}}" in preamble,
            "Check TeX theorem counters against the preamble")
    main = read(PAPER / "main.tex")
    order = re.findall(r"^\\input\{sections/([^}]+)\}", main, re.M)
    require(order and order[-1].removesuffix(".tex") == "appendix", "Check TeX section order")
    environments = "|".join(("theorem", "stepclaim", *shared))
    begin = rf"\\begin\{{({environments})\}}"
    pattern = re.compile(begin + r"\[([^\]]+)\]\s*\\label\{([^}]+)\}")
    for number, filename in enumerate(order, 1):
        section = filename.removesuffix(".tex")
        path = PAPER / "sections" / (section + ".tex")
        contents = read(path)
        records = list(pattern.finditer(contents))
        require(len(re.findall(begin, contents)) == len(records),
                f"Missing title or label of a counted environment in {path}")
        if section == "appendix":
            require(not records, "Check result numbering in the appendix")
            continue
        require(contents.startswith(r"\section{") and len(re.findall(
                r"^\\section\{", contents, re.M)) == 1, f"Check section numbering in {path}")
        normal = letters = 0
        for match in records:
            kind, title, label = match.groups()
            if kind == "stepclaim":
                letters += 1
                require(letters <= 26, "Lettered claim counter overflow")
                suffix = chr(64 + letters)
            else:
                normal += 1
                suffix = str(normal)
            yield dict(Number=f"{number}.{suffix}", Kind=kind, Title=title,
                       Label=label, Section=section, SHA=digest(path),
                       Line=str(1 + contents.count("\n", 0, match.start(3))))


def inventory():
    results = {}
    records = list(tex_inventory())
    reviewed = list(tsv(HERE / "reviews/inventory.tsv"))
    require(len(records) == len(reviewed),
            f"Inventory size differs from TeX ({len(records)} found)")
    for entry, row in zip(records, reviewed, strict=True):
        label = entry["Label"]
        require(label not in results, f"Duplicate label {label}")
        for field, value in entry.items():
            require(value == row[field], f"Check {field} for {label} against TeX")
        results[label] = dict(row, Status="OPEN", Endpoints="", Scope="")
    labels = list(results)
    seen = set()
    register = evidence.register()
    require([r["Label"] for r in register] == labels, "The result register differs from TeX order")
    for row in register:
        k = row["Label"]
        require(k in results and k not in seen, f"Unknown or duplicate result {k}")
        require(row["Status"] in STATUSES[:-1] and row["Endpoints"], f"Invalid entry {k}")
        results[k].update(row)
        seen.add(k)
    return results


def modules():
    return {p.relative_to(HERE).as_posix(): digest(p)
            for root in ("TrimodularIP", "TrimodularChallenges")
            for p in sorted((HERE / root).rglob("*.lean")) if p != ALL}


def local_imports(text):
    """Scan the simple import headers used in this project, up to the first command."""
    token = re.compile(r"\s+|--[^\n]*|/-|[\w']+(?:\.[\w']+)*|.", re.S)
    block = re.compile(r"/-|\-/")
    pos = 0
    module = False
    while pos < len(text):
        match = token.match(text, pos)
        pos, word = match.end(), match.group()
        if word.isspace() or word.startswith("--"):
            continue
        if word == "/-":
            depth = 1
            while depth:
                marker = block.search(text, pos)
                require(marker, "Unclosed comment in import header")
                depth += 1 if marker.group() == "/-" else -1
                pos = marker.end()
            continue
        if word in ("public", "private", "meta", "all", "module", "prelude"):
            continue
        if word == "import":
            module = True
        elif module:
            if word.startswith(("TrimodularChallenges.", "TrimodularIP.")):
                yield word
            module = False
        else:
            return


def check_imports(files):
    """Fast check for cycles and solution imports. Lean checks the actual graph."""
    modules = {path[:-5].replace("/", "."): path for path in files}
    graph = {}
    for name, file in modules.items():
        deps = list(local_imports(read(HERE / file)))
        for dep in deps:
            require(dep in modules, f"Unknown local import {dep} in {file}")
            require(not name.startswith("TrimodularChallenges.") or
                    dep.startswith("TrimodularChallenges."),
                    f"Public statement {name} imports {dep}")
        graph[name] = deps
    try:
        list(TopologicalSorter(graph).static_order())
    except CycleError as exc:
        raise SystemExit("Local import cycle: " + " -> ".join(exc.args[1])) from exc


def umbrella(files):
    names = sorted(p[:-5].replace("/", ".") for p in files)
    return ("-- Generated by audit.py --refresh. Import every local module together.\n"
            + "".join(f"import {name}\n" for name in names))


def statement_list(files, rows):
    modules = sorted(p[:-5].replace("/", ".") for p in files
                     if p.startswith("TrimodularChallenges/"))
    contents = ["-- Generated by audit.py --refresh. Print every paper statement independently.",
                "import Lean", *(f"import {m}" for m in modules), "",
                "open Lean Elab Command in", "run_cmd do",
                "  for m in (← getEnv).header.moduleNames do",
                '    if m.toString.startsWith "TrimodularIP." || m == `TrimodularExpected then',
                '      throwError "The public statements import {m}"']
    for label, row in rows.items():
        kind = "Claim" if row["Kind"] == "stepclaim" else row["Kind"].capitalize()
        contents.extend(["", f"-- {kind} {row['Number']} ({label})",
                         f"#print {PREFIX}{row['Statement']}"])
    return "\n".join(contents) + "\n"


def reviews(files, labels):
    expected = {PREFIX + r[key]: r["Label"] for r in evidence.register()
                for key in ("Statement", "Theorem")}
    candidates = defaultdict(list)
    for path in sorted((HERE / "reviews").glob("*.tsv")):
        if path.stem == "inventory":
            continue
        for line, row in enumerate(tsv(path), start=2):
            if files.get(row["File"]) != row["SHA"]:
                continue
            require(row["Label"] in labels, f"Unknown review label in {path}: {row['Label']}")
            require(row["Verdict"] in {"HELPER", "MATCH", "PARTIAL"},
                    f"Check review {row['Name']} in {path}")
            row["review"] = f"reviews/{path.name}#L{line}"
            candidates[row["File"], row["Name"]].append(row)
    entries = {}
    for key, options in candidates.items():
        # On a public pair, cite the scope match for that exact paper label
        # first, even if there is also a general-purpose helper review.
        chosen = next((r for r in reversed(options) if r["Label"] == expected.get(key[1])
                       and r["Verdict"] == "MATCH"), options[-1])
        chosen["other_reviews"] = [r["review"] for r in options if r is not chosen]
        entries[key] = chosen
    return entries

# A source-side cross-check. Replay also inspects private and generated
# definitions using Lean's inventory, independent of this textual scan.
HEAD = re.compile(r"^(?:@\[[^\n]*?\]\s*)?(?:(?:private|noncomputable|protected|"
                  r"public|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|structure|"
                  r"inductive|class|axiom)\s+([^\s\(\[\{:]+)", re.M)


KINDS = {"theorem": "theorem", "lemma": "theorem", "def": "definition",
         "abbrev": "definition", "structure": "inductive", "inductive": "inductive",
         "class": "inductive", "axiom": "axiom"}
CHALLENGE = "challenge-trimodular.lean"
CHALLENGE_HEADERS = [("challengeTrimodular", "definition"), ("challengeTrimodular_eq", "theorem")]


def headers(path):
    content = read(HERE / path)
    declarations = [(content.count("\n", 0, m.start(2)) + 1, m[2], KINDS[m[1]])
                    for m in HEAD.finditer(content)]
    if path == CHALLENGE:
        require(list(local_imports(content)) == ["TrimodularChallenges.Main"],
                "The standalone challenge must only use the public Main module")
        require([(name, kind) for _, name, kind in declarations] == CHALLENGE_HEADERS and
                not re.search(r"^\s*example\s*:", content, re.M),
                "Expected a standalone definition and a named equality theorem")
    yield from declarations


def check_challenge_reviews(checks):
    """Protect the expanded public challenge in addition to the numbered pair."""
    for (name, _), status in zip(CHALLENGE_HEADERS, ("MATCH", "HELPER"), strict=True):
        check = checks.get((CHALLENGE, name))
        require(check and check["Label"] == "thm:main" and check["Verdict"] == status,
                f"Expected a current {status} review for {name} under thm:main")


def matches(full, local):
    return full == local or full.endswith("." + local)


def source_audit(files, checks):
    missed = []
    by_file = defaultdict(list)
    for path, name in checks:
        by_file[path].append(name)
    for file in files:
        unused = set(by_file[file])
        # A name written with its namespace constrains the match more than
        # a short name. Lean resolves any equal suffixes during --verify.
        for line, local, _ in sorted(headers(file), key=lambda h: -h[1].count(".")):
            candidates = sorted(n for n in unused if matches(n, local))
            if candidates:
                unused.remove(candidates[0])
            else:
                missed.append(f"{file}:{line}\t{local}")
        missed.extend(f"{file}\tUnexpected review of {n}" for n in sorted(unused))
    write(AUDIT / "ReviewPending.tsv", "".join(m + "\n" for m in missed))
    return missed


def jsonlines(path):
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line)


def module_path(module):
    return module.replace(".", "/") + ".lean"


def link_line(path, name):
    lines = [line for line, local, _ in headers(path) if matches(name, local)]
    require(len(lines) == 1, f"Ambiguous or missing link for {name} in {path}")
    return lines[0]


def compiled_audit(files, checks, table, strict):
    """Resolve reviewed declarations against the compiler, including private names."""
    locations = defaultdict(list)
    ranges = {}
    for raw, name, module, line, kind, end in jsonlines(AUDIT / "Sources.jsonl"):
        path = module_path(module)
        locations[path, line].append((name, kind, raw))
        require(raw not in ranges, f"Duplicate source record for {raw}")
        ranges[raw] = (path, name, line, end)
    found = {}
    for path in files:
        for line, local, kind in headers(path):
            candidates = [(name, raw) for name, k, raw in locations[path, line]
                          if k == kind and matches(name, local)]
            require(len(candidates) == 1, f"{path}:{line} cannot resolve {local}: {candidates}")
            name, raw = candidates[0]
            require((path, name) not in found, f"Duplicate declaration {name} in {path}")
            found[path, name] = (line, kind, raw)
    # Check the converse too. Every located compiler declaration must be
    # a reviewed header or part of a reviewed structure or inductive, including
    # projections, constructors, recursors and their generated definitions.
    seen = {raw for _, _, raw in found.values()}
    types = defaultdict(list)
    for (path, name), (line, kind, raw) in found.items():
        if kind == "inductive":
            types[path].append((name + ".", line, ranges[raw][3]))
    for raw, (path, name, line, _) in ranges.items():
        if raw not in seen:
            require(any(name.startswith(prefix) and first <= line <= last
                        for prefix, first, last in types[path]),
                    f"Unaccounted compiler declaration {name} at {path}:{line}")
    print(f"Matched {len(ranges) - len(seen)} generated names to reviewed inductives.")
    for line, name, kind in headers(CHALLENGE):
        found[CHALLENGE, name] = (line, kind, name)
    if strict:
        require(found.keys() == checks.keys(),
                f"Unreviewed declarations: {sorted(found.keys() - checks.keys())[:5]}\n"
                f"Unmatched reviews: {sorted(checks.keys() - found.keys())[:5]}")
    for name, info in table.items():
        path = module_path(info["module"])
        require(found.get((path, name)) == (info["line"], info["kind"], name),
                f"Source and endpoint location differ for {name}")
        require(1 <= info["first_line"] <= info["line"] <= info["last_line"] <=
                len(read(HERE / path).splitlines()), f"Invalid compiler range for {name}")
        if strict:
            require(link_line(path, name) == info["line"], f"Incorrect source link for {name}")
    print(f"Resolved {len(found) - 2} compiled headers and checked both challenge entries.")
    return found


def endpoints(rows):
    return sorted({PREFIX + ep for row in rows.values() for ep in row["Endpoints"].split()})


def check_coverage(rows, files, checks):
    """Require independent MATCH reviews for both members of each public pair."""
    owners = defaultdict(list)
    for (path, name), check in checks.items():
        if path in files:
            owners[name].append((path, check))
    for label, row in rows.items():
        for short in row["Supporting"].split():
            name = PREFIX + short
            require(len(owners[name]) == 1,
                    f"Missing or ambiguous supporting review for {label} at {name}")
            path = owners[name][0][0]
            link_line(path, name)
        for field, root, kind in (("Statement", "TrimodularChallenges/", "definition"),
                                  ("Theorem", "TrimodularIP/", "theorem")):
            name = PREFIX + row[field]
            require(len(owners[name]) == 1, f"Missing or ambiguous {field} for {label}")
            path, review = owners[name][0]
            require(review["Label"] == label and review["Verdict"] == "MATCH" and
                    path.startswith(root) and
                    any(k == kind and matches(name, local) for _, local, k in headers(path)),
                    f"Check {kind}, module or MATCH review for {label} at {name}")
        require(evidence.CONTRACTS[PREFIX + row["Theorem"]] == PREFIX + row["Statement"],
                f"Inconsistent comparison target for {label}")


def report(rows, files, checks):
    body = [
        "# Manuscript and Lean statements",
        "",
        "Generated by `python3 audit.py --refresh`. Numbering follows the TeX source,",
        "including the lettered claims. See [review criteria](reviews/README.md).",
        "",
        "A **proved** result has a proof of the stated mathematical claims.",
        "A **conditional** result still has explicit inputs from other results.",
        "A **partial** result covers only the indicated part. **Stated** means",
        "a proposition has been defined. **Open** means no endpoint is claimed.",
        "The status is a scope assessment. Use the audit commands in the",
        "[README](README.md) for the Lean checks and exact signatures.",
        "",
        "The first two Lean links give a proposition and a theorem of exactly that type.",
        "The proposition is independent of the solution library. Supporting links include",
        "proof steps, alternative arguments and checks on the manuscript wording.",
        "Read [differences from the manuscript](DIFFERENCES.md) with the scope notes.",
        "",
        "| Paper | Result | Lean statement and proof | Scope | Supporting Lean declarations |",
        "| --- | --- | --- | --- | --- |",
    ]
    for label, row in rows.items():
        links = []
        for ep in row["Endpoints"].split():
            name = PREFIX + ep
            owners = [p for p, n in checks if n == name]
            if not owners:
                links.append(f"`{ep}` (review pending)")
                continue
            require(len(owners) == 1, f"More than one reviewed module for {ep}")
            path = owners[0]
            line = link_line(path, name)
            links.append(f"[`{ep}`]({path}#L{line})")
        paper = f"../manuscripts/trimodular-ip/sections/{row['Section']}.tex#L{row['Line']}"
        title = row["Title"].replace("|", r"\|")
        body.append(f"| [{row['Number']}]({paper}) | {title} (`{label}`) | "
                    f"{links[0]}<br>{links[1]} | **{row['Status'].title()}** {row['Scope']} | "
                    f"{'<br>'.join(links[2:]) or '—'} |")
    return "\n".join(body) + "\n"


def verify(rows, files, checks, args):
    def run(*args, env=None):
        subprocess.run(args, cwd=HERE, check=True, env=env)

    names = endpoints(rows)
    write(AUDIT / "Endpoints", "".join(name + "\n" for name in names))
    run("lake", "build", "TrimodularIP.All")
    # Compile the public statement separately. The solution then uses
    # the actual compiled proposition. Never re-elaborate it with extra
    # imports in scope, and include the application in the kernel replay.
    standalone = AUDIT / "TrimodularStandalone.lean"
    acceptance = AUDIT / "TrimodularAcceptance.lean"
    standalone.write_bytes((HERE / CHALLENGE).read_bytes())
    write(acceptance, "import TrimodularStandalone\nimport TrimodularIP.Main\n\n"
          "theorem challengeAccepted : challengeTrimodular := " +
          PREFIX + "trimodular\n#print axioms challengeAccepted\n")
    search = os.pathsep.join(filter(None, [str(AUDIT), os.environ.get("LEAN_PATH")]))
    for path in (standalone, acceptance):
        run("lake", "env", "lean", "-R", str(AUDIT), "-o", str(path.with_suffix(".olean")),
            str(path), env=dict(os.environ, LEAN_PATH=search))
    with (AUDIT / "Statements.txt").open("wb") as dump:
        subprocess.run(["lake", "env", "lean", "challenge-results.lean"], cwd=HERE,
                       stdout=dump, check=True)
    run("lake", "env", "lean", "tools/Inspect.lean", env=dict(os.environ, LEAN_PATH=search))
    table = {r["name"]: r for r in json.loads(read(AUDIT / "Endpoints.json"))}
    require(set(names) == set(table), "Missing or unexpected inspected endpoint")
    for name, row in table.items():
        extra = set(row["axioms"]) - TRUSTED
        require(not extra, f"{name} depends on {extra}")
    for row in rows.values():
        kinds = {table[PREFIX + name]["kind"] for name in row["Endpoints"].split()}
        if row["Status"] in {"PROVED", "CONDITIONAL"}:
            require("theorem" in kinds, f"{row['Label']} has no theorem endpoint")
    found = compiled_audit(files, checks, table, args.strict)
    types = evidence.source_types(AUDIT, found, table, jsonlines)
    # In both modes, require literal named types in the compiled environment.
    # Compiler locations have just been checked against the reviewed source.
    write(AUDIT / "Contracts", "".join(
        f"{prop}\t{table[prop]['module']}\t{name}\t{table[name]['module']}\n"
        for name, prop in evidence.CONTRACTS.items()))
    env = dict(os.environ, TRIMODULAR_CHALLENGE_DIR=str(AUDIT))
    if args.replay:
        env.update(TRIMODULAR_REPLAY_INVENTORY=str(AUDIT / "Declarations.jsonl"),
                   TRIMODULAR_PROOF_GRAPH=str(AUDIT / "Dependencies.jsonl"))
        run("lake", "env", "lean", "--run", "tools/Replay.lean", "TrimodularIP.All",
            "--endpoints-file", str(AUDIT / "Endpoints"), env=env)
    else:
        run("lake", "env", "lean", "--run", "tools/Replay.lean", "TrimodularIP.All",
            "--challenge-only", env=env)
    require(files == modules(), "Sources changed while checking")
    print(f"Checked {len(names)} endpoints. Empty-kernel replay requested: {args.replay}")
    return table, found, types


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true", help="rewrite the index and imports")
    parser.add_argument("--strict", action="store_true", help="require all results proved and reviewed")
    parser.add_argument("--verify", action="store_true", help="build and inspect mapped endpoints")
    parser.add_argument("--replay", action="store_true", help="verify and recheck in an empty kernel")
    parser.add_argument("--write-report", action="store_true",
                        help="save evidence in verification/ after a strict replay")
    parser.add_argument("--check-report", action="store_true",
                        help="compare the archived report with files on disk without running Lean")
    parser.add_argument("--trace", metavar="NAME", help="trace a reviewed dependency in the report")
    parser.add_argument("--start", metavar="NAME", help="trace from this declaration instead of Theorem 1.1")
    args = parser.parse_args()
    if args.start and not args.trace:
        parser.error("--start requires --trace")
    if args.trace:
        args.check_report = True
    if args.write_report and not (args.strict and args.replay):
        parser.error("--write-report requires --strict --replay")
    if args.check_report and (args.verify or args.replay or args.refresh):
        parser.error("--check-report is a separate offline comparison")
    if args.check_report:
        args.strict = True
    AUDIT.mkdir(exist_ok=True, parents=True)
    rows = inventory()
    evidence.comparison_config()
    evidence.comparison_config(all_three=True)
    evidence.comparison_config(all_results=True)
    files = modules()
    check_imports(files)
    checked_files = {**files, CHALLENGE: digest(HERE / CHALLENGE)}
    labels = set(re.findall(r"\\label\{([^}]+)\}", "\n".join(
        read(p) for p in (PAPER / "sections").glob("*.tex"))))
    checks = reviews(checked_files, labels)
    missed = source_audit(checked_files, checks)
    print(f"{len(files)} modules, {len(rows)} manuscript results, {len(checks)} current reviews")
    print(" ".join(f"{s}={k}" for s, k in Counter(r["Status"] for r in rows.values()).items()))
    if missed:
        print(f"{len(missed)} pending source declarations in {AUDIT / 'ReviewPending.tsv'}")
    for file, text in ((ALL, umbrella(files)),
                       (HERE / "challenge-results.lean", statement_list(files, rows)),
                       (HERE / "STATEMENTS.md", report(rows, files, checks))):
        if args.refresh:
            write(file, text)
        else:
            require(file.exists() and read(file) == text, f"Stale file {file}. Run --refresh")
    if args.strict:
        require(not missed, "Pending independent statement reviews")
        require(all(row["Status"] == "PROVED" for row in rows.values()),
                "The register contains results without complete coverage")
        check_challenge_reviews(checks)
        check_coverage(rows, files, checks)
    if args.verify or args.replay:
        inputs = evidence.sources()
        if args.write_report:
            dependency = evidence.release()
            packages = evidence.pins()
        table, found, types = verify(rows, files, checks, args)
        evidence.verify_inputs(inputs)
        if args.write_report:
            evidence.record(audit=AUDIT, inputs=inputs, dependency=dependency, packages=packages,
                            found=found, checks=checks, table=table, rows=rows,
                            module_count=len(files), lines=jsonlines, types=types)
    elif args.check_report:
        evidence.check(endpoints(rows), checks, len(rows), len(files), TRUSTED)
        if args.trace:
            evidence.trace(args.start or evidence.MAIN, args.trace)


if __name__ == "__main__":
    main()
