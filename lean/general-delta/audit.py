#!/usr/bin/env python3
"""Map research records to named Lean propositions, review their sources and verify proofs.

Use --refresh to regenerate tracked indexes and --record to save a replay. Without a flag this checks the
source and review inventory. --verify adds Lean elaboration, exact type checks
and transitive axiom inspection. --replay also runs the empty-kernel checker.
Uses only Python 3.10+ and the local Lake project. Adapted from trimodular/audit.py.
"""
import argparse
import collections
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
AUDIT = HERE / ".lake" / "general-delta-audit"
PIN = "47f8d695bc6f4745e9f77fc7c26aa6b2c878c701"
REMOTE = "https://github.com/JonathanBodine/strongly-polynomial-lp"
PREFIX = "GroupOptimization.GeneralDeltaIP."
STANDALONE = "challenge-general-delta.lean"
CHALLENGE = {"challengeGeneralDelta": "definition", "challengeGeneralDelta_eq": "theorem"}
ALL = "GeneralDeltaIP/All.lean"
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}
# Pinned Papers I and II declarations needed for data in intermediate statements.
# The standalone challenge has a separate, exact import check below.
PAPER_DATA = {"GroupOptimization.Statements.FenceTraversals",
              "GroupOptimization.Statements.OrderedReturns",
              "GroupOptimization.Statements.OuterReturns",
              "GroupOptimization.Statements.BrambleWall",  # wall subdivisions
              "GroupOptimization.Statements.LinkageWall",  # linkages and common contacts
              "GroupOptimization.Statements.RootedWall",  # ring vertices and SCCs after deletion
              "GroupOptimization.Statements.SignedSums",  # TU factors and separation types
              "GroupOptimization.Statements.TriangleSums",  # virtual triangle interface
              "GroupOptimization.Statements.StarRefinement",  # signed star bags and links
              "GroupOptimization.Statements.LaminarTrees",  # signed sum tree output
              "GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Data",  # Joint
              "GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot",  # Greedy.extend
              "GraphMinor.Compute.Specs9",  # encoded subwall inputs and outputs
              "GraphMinor.Compute.GM13SocietyDivisionRead",  # multigraph rural-division decoder
              "GroupOptimization.Assembly.Branch",  # Rooted.down
              "GroupOptimization.Minimization.Programs",  # Env and SP
              "GroupOptimization.Minimization.Lists",  # Value.list encoding
              "GroupOptimization.Statements.TreePaths",  # labelled paths and endpoints
              "GroupOptimization.CongruencySubmodular.Data.Families"}  # RingFamily
KINDS = {"theorem": "theorem", "lemma": "theorem", "def": "definition",
         "abbrev": "definition", "structure": "inductive", "inductive": "inductive",
         "class": "inductive", "instance": "instance"}
HEAD = re.compile(r"^(?:@\[[^\n]*?\][ \t]*)?(?:(?:private|noncomputable|protected|public|local)\s+)*"
                  r"(" + "|".join(KINDS) + r")\s+(?:\(priority\s*:=\s*\w+\)\s+)?"
                  r"([^\s\(\[\{:]+|(?=[\(\[\{:]))", re.M)
IMPORT = re.compile(r"^(?:public\s+)?import\s+(?:all\s+)?([\w.]+)\s*$", re.M)


def require(test, message):
    if not test:
        raise SystemExit(message)


def read(path):
    return path.read_text(encoding="utf-8")


def write(path, text):
    if not path.exists() or path.read_bytes() != text.encode("utf-8"):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode("utf-8"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest().upper()


def tsv(path):
    with path.open(encoding="utf-8", newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")


def jsonlines(path):
    with path.open(encoding="utf-8") as f:
        for line in f:
            yield json.loads(line)


def modules():
    return {p.relative_to(HERE).as_posix(): digest(p)
            for folder in ("GeneralDeltaChallenges", "GeneralDeltaIP")
            for p in sorted((HERE / folder).rglob("*.lean"))
            if p.relative_to(HERE).as_posix() != ALL}


def module(path):
    return path.removesuffix(".lean").replace("/", ".")


def source(path):
    # Remove nested comments but retain line numbers. The compiler independently
    # checks every location, including unnamed instances and private declarations.
    text = read(HERE / path)
    comment = re.compile(r"/-(?:(?!/-|-/)[\s\S])*-/" + r"|--[^\n]*")
    while True:
        partial, count = comment.subn(lambda m: " " + "\n" * m[0].count("\n"), text)
        if count == 0:
            return text
        text = partial


def headers(path):
    text = source(path)
    return [(text.count("\n", 0, m.start(1)) + 1, m[2], KINDS[m[1]]) for m in HEAD.finditer(text)]


def matches(full, name):
    return full == name or full.endswith("." + name) or (not name and ".inst" in full)


def public_files(checks):
    """Resolve duplicate user-facing names across files for the two indexes."""
    paths = collections.defaultdict(list)
    for file, name in checks:
        paths[name].append(file)
    result = {}
    for name, options in paths.items():
        if len(options) > 1:
            # A private helper can have the same user name as a public theorem.
            options = [f for f in options if any(
                matches(name, m[2]) and not re.search(r"\bprivate\b", m[0])
                for m in HEAD.finditer(source(f)))]
        if len(options) == 1:
            result[name] = options[0]
    return result


def declaration_line(file, full, kind=None):
    """Resolve a Markdown link offline. Verification checks it against the compiler."""
    candidates = {line: local for line, local, item in headers(file)
                  if (kind is None or item == kind) and matches(full, local)}
    if len(candidates) > 1:
        # Some files have parallel proofs, e.g. Host.coordinates and Host.Code.coordinates.
        stack = []
        for i, line in enumerate(source(file).splitlines(), 1):
            opener = re.match(r"^(?:noncomputable )?(namespace|section)\b\s*(\S*)", line)
            if opener:
                stack.append(opener[2] if opener[1] == "namespace" else "")
            elif re.match(r"^end\b", line) and stack:
                stack.pop()
            if i in candidates and ".".join(filter(None, [*stack, candidates[i]])) != full:
                del candidates[i]
    require(len(candidates) == 1, f"Cannot link {full} in {file} at {list(candidates)}")
    return next(iter(candidates))


def sources(files):
    edges = {}
    names = {module(f) for f in files}
    banned = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|sorryAx|"
                        r"implemented_by|extern|trustCompiler|run_tac|run_cmd|opaque)\b")
    for file in [*files, STANDALONE]:
        text = source(file)
        bad = banned.search(text)
        require(not bad, f"Check declaration or tactic in {file}: {bad}")
        deps = IMPORT.findall(text)
        if file == STANDALONE:
            require(deps == ["GeneralDeltaChallenges.AstraMain"] and
                    [(n, k) for _, n, k in headers(file)] == list(CHALLENGE.items()),
                    "Standalone challenge changed shape or imports")
        if file.startswith("GeneralDeltaChallenges/"):
            for dep in deps:
                require(dep == "Mathlib" or dep in PAPER_DATA or dep.startswith((
                    "GeneralDeltaChallenges.", "Challenges.", "TrimodularChallenges.", "Mathlib.")),
                        f"Unexpected statement dependency in {file}: {dep}")
        edges[module(file)] = sorted(dep for dep in deps if dep.startswith("GeneralDelta"))
        for dep in edges[module(file)]:
            require(dep in names, f"Missing local import {dep} in {file}")
    write(AUDIT / "Imports.json", json.dumps(edges, indent=2, sort_keys=True) + "\n")


def registry():
    rows = list(tsv(HERE / "results.tsv"))
    seen = set()
    for r in rows:
        require(r["Status"] in {"PROVED", "REDUCTION", "OPEN"} and
                (r["Status"] == "OPEN") == (r["Proof"] == "-"), f"Invalid status {r}")
        for name in [r["Statement"], r["Proof"]]:
            if name == "-":
                continue
            require(name not in seen and name.strip(), f"Repeated or empty endpoint {name}")
            seen.add(name)
        require(re.fullmatch("[a-f0-9]{16}", r["Source"]) and r["Scope"].strip(),
                f"Missing research record or scope for {r['Result']}")
    require(rows and rows[0]["Statement"] == "Astra.LabelledIP" and
            rows[0]["Status"] in {"OPEN", "PROVED"},
            "List Astra.LabelledIP first. A conditional reduction needs its own entry.")
    return rows


def git(*args):
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=HERE)


def records(ids):
    result = {"commit": PIN, "facts": {}}
    for fid in sorted(ids):
        data = git("show", f"{PIN}:facts/{fid}.md")
        ledger = json.loads(git("show", f"{PIN}:ledger/facts/{fid}.json"))
        h = hashlib.sha256(data).hexdigest()
        require(h == ledger["fact_sha256"], f"Record and ledger hashes differ for {fid}")
        result["facts"][fid] = {"sha256": h, "title": ledger["title"]}
    return result


def reviews(files, loose):
    checks = {}
    pending = []
    for path in sorted((HERE / "reviews").glob("*.tsv")):
        for r in tsv(path):
            file = r["File"]
            key = file, r["Name"]
            require(file in files and key not in checks, f"Repeated or stale scope check {key}")
            require(r["Verdict"] in {"MATCH", "HELPER"} and r["Scope"].strip() and
                    re.fullmatch("[a-f0-9]{16}", r["Label"]), f"Unresolved review {key}")
            if r["SHA"] != files[file][:16]:
                pending.append(f"{file}\tOutdated review of {r['Name']}")
                continue
            checks[key] = {**r, "Batch": path.name}
    for f in files:
        unused = {n for file, n in checks if file == f}
        for line, local, _ in sorted(headers(f), key=lambda h: -h[1].count(".")):
            options = sorted(n for n in unused if matches(n, local))
            if options:
                unused.remove(options[0])
            else:
                pending.append(f"{f}:{line}\t{local}")
        pending.extend(f"{f}\tUnexpected review of {n}" for n in sorted(unused))
    write(AUDIT / "ReviewPending.tsv", "".join(line + "\n" for line in pending))
    if pending:
        print("\n".join(pending[:12]))
        require(loose, f"{len(pending)} pending entries. See {AUDIT / 'ReviewPending.tsv'}")
        print(f"Development check only. {len(pending)} pending entries.")
    return checks


def generated(files, rows, refs, refresh):
    # Every project module is imported, including the proofs of auxiliary
    # results that are not dependencies of any particular headline theorem.
    umbrella = "".join(f"import {module(p)}\n" for p in sorted(files))
    umbrella += "\n/-! All local modules. Generated by audit.py --refresh. -/\n"
    view = ("import GeneralDeltaIP.All\n\n"
            "/-! Public contracts. OPEN goals have no theorem counterpart. -/\n")
    names = list(CHALLENGE)
    for r in rows:
        label = r["Result"]
        view += f"\n-- {label} ({r['Status']})\n#print {PREFIX}{r['Statement']}\n"
        names.append(PREFIX + r["Statement"])
        if r["Status"] != "OPEN":
            name = PREFIX + r["Proof"]
            names.append(name)
            view += f"#check {name}\n#print axioms {name}\n"
    write(AUDIT / "Endpoints", "\n".join(names) + "\n")
    indexed = {ALL: umbrella, "challenge-results.lean": view}
    source_path = HERE / "sources.json"
    if refs != set(json.loads(read(source_path))["facts"] if source_path.exists() else []):
        require(refresh, "Run audit.py --refresh with access to the pinned research commit")
        write(source_path, json.dumps(records(refs), ensure_ascii=False, indent=2) + "\n")
    require(json.loads(read(source_path))["commit"] == PIN, "Wrong research snapshot")
    for fn, text in indexed.items():
        path = HERE / fn
        if refresh:
            write(path, text)
        require(path.exists() and read(path) == text, f"Run audit.py --refresh for {fn}")
    return names


def report(rows, checks, refresh):
    import paper
    targets = paper.codes()
    by_name = public_files(checks)
    def link(name, folder, kind):
        if name == "-":
            return "—"
        file = by_name.get(PREFIX + name)
        require(file and file.startswith(folder + "/"), f"Expected {name} in {folder}, found {file}")
        line = declaration_line(file, PREFIX + name, kind)
        return f"[`{name}`]({file}#L{line})"
    status_text = ("**The general theorem is open in this Lean project.** "
                   if rows[0]["Status"] == "OPEN" else
                   "**The registry includes a proof of the general theorem.** ")
    lines = ["# General Δ statement index", "",
             "For the manuscript, start with the [numbered result index](PAPER.md).", "",
             status_text +
             "The [expanded challenge](challenge-general-delta.lean) is definitionally equal "
             "to `Astra.LabelledIP`.", "",
             "Each proof has exactly the named proposition as its type. "
             "A **reduction** proves the indicated implication. Its hypotheses need separate proofs. "
             "An **open** entry has no proof column link. The table describes the scope of the "
             "Lean result, which can cover just part of a research record.", "",
             f"Research links use [this snapshot]({REMOTE}/tree/{PIN}). "
             "See [the proof notes](DIFFERENCES.md) for variants and "
             "[the review directory](reviews/) for the declaration-level checks.", ""]
    for status, heading in [("OPEN", "Open goals"), ("REDUCTION", "Proved reductions"),
                            ("PROVED", "Proved statements and special cases")]:
        lines += ["## " + heading, "", "| Result | Statement | Proof | Coverage |",
                  "| --- | --- | --- | --- |"]
        for r in rows:
            if r["Status"] != status:
                continue
            if r["Source"] in targets:
                url = f"PAPER.md#result-{targets[r['Source']]}"
            else:
                url = f"{REMOTE}/blob/{PIN}/facts/{r['Source']}.md"
            goal = link(r['Statement'], "GeneralDeltaChallenges", "definition")
            result = link(r['Proof'], "GeneralDeltaIP", "theorem")
            lines.append(f"| [{r['Result']}]({url}) | {goal} | {result} | {r['Scope']} |")
        lines.append("")
    doc = "\n".join(lines)
    path = HERE / "STATEMENTS.md"
    if refresh:
        write(path, doc)
    require(path.exists() and read(path) == doc, "Run audit.py --refresh for STATEMENTS.md")


def compiled(files, checks, loose):
    locations = collections.defaultdict(list)
    ranges = {}
    for raw, name, mod, line, kind, end in jsonlines(AUDIT / "Sources.jsonl"):
        path = mod.replace(".", "/") + ".lean"
        locations[path, line].append((name, kind, raw))
        require(raw not in ranges, f"Repeated compiler record {raw}")
        ranges[raw] = (path, name, line, end)
    found = {}
    for path in files:
        for line, local, kind in headers(path):
            options = [(name, raw) for name, k, raw in locations[path, line]
                       if (k == kind or (kind == 'instance' and k in {'definition', 'theorem'}))
                       and matches(name, local)]
            require(len(options) == 1, f"{path}:{line} could not resolve {local} to {options}")
            name, raw = options[0]
            require((path, name) not in found, f"Duplicate header {name} in {path}")
            if kind == 'instance':
                kind = next(k for _, k, c in locations[path, line] if c == raw)
            found[path, name] = (line, kind, raw)
    seen = {raw for _, _, raw in found.values()}
    types = collections.defaultdict(list)
    for (path, name), (line, kind, raw) in found.items():
        if kind == "inductive":
            types[path].append((name + ".", line, ranges[raw][3]))
    for raw, (path, name, line, _) in ranges.items():
        if raw not in seen:
            require(any(name.startswith(prefix) and first <= line <= last
                        for prefix, first, last in types[path]),
                    f"Unaccounted compiler declaration {name} at {path}:{line}")
    for line, name, kind in headers(STANDALONE):
        found[STANDALONE, name] = (line, kind, name)
    if not loose:
        require(found.keys() == checks.keys(),
                f"Missing reviews {sorted(found.keys() - checks.keys())[:5]}\n"
                f"Unmatched reviews {sorted(checks.keys() - found.keys())[:5]}")
        for doc in ["STATEMENTS.md", "PAPER.md"]:
            links = re.findall(r"\[`([^`]+)`\]\((GeneralDelta\w+/[^)]+\.lean)#L(\d+)\)", read(HERE / doc))
            require(links, f"No Lean declaration links in {doc}")
            for short, file, line in links:
                target = found.get((file, PREFIX + short))
                require(target and target[0] == int(line) and target[2] == PREFIX + short,
                        f"{doc} points to the wrong declaration for {short} at {file}:{line}")
            print(f"Checked {len(links)} {doc} links against Lean declaration ranges.")
    print(f"Matched {len(found)} source declarations and {len(ranges) - len(seen)} generated names.")
    return found


def run(*args, env=None, log=None):
    print("+", " ".join(str(a) for a in args), flush=True)
    if log:
        with (AUDIT / log).open("w", encoding="utf-8") as handle:
            with subprocess.Popen(args, cwd=HERE, env=env, text=True, encoding="utf-8",
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
                for line in p.stdout:
                    handle.write(line)
                    handle.flush()
                    if not line.startswith(("⚠", "ℹ", "✔", "warning:", "info:")):
                        print(line, end="", flush=True)
            require(p.returncode == 0, f"Failed. See {AUDIT / log}")
    else:
        subprocess.run(args, cwd=HERE, env=env, check=True)


def verify(args, files, checks, rows, names):
    import bootstrap
    if args.record:
        import evidence
        snapshot = evidence.inputs()
    deps = bootstrap.check()
    print("Verified dependency variant", deps["variant"], deps["tree"])
    write(AUDIT / "Libraries.json", json.dumps(deps, indent=2) + "\n")
    if not args.built:
        run("lake", "build", "GeneralDeltaIP.All", log="Build.log")
    path = AUDIT / "GeneralDeltaStandalone.lean"
    path.write_bytes((HERE / STANDALONE).read_bytes())
    search = os.pathsep.join(filter(None, [str(AUDIT), os.environ.get("LEAN_PATH")]))
    env = dict(os.environ, LEAN_PATH=search)
    run("lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
        "-R", str(AUDIT), "-o", str(path.with_suffix(".olean")), str(path), env=env,
        log="Challenge.log")
    with (AUDIT / "Statements.txt").open("wb") as dump:
        subprocess.run(["lake", "env", "lean", "challenge-results.lean"],
                       cwd=HERE, stdout=dump, check=True)
    run("lake", "env", "lean", "tools/Inspect.lean", env=env)
    table = {r["name"]: r for r in json.loads(read(AUDIT / "Endpoints.json"))}
    require(set(table) == set(names), "Missing or unexpected endpoints")
    found = compiled(files, checks, args.development)
    for name, r in table.items():
        require(not (set(r["axioms"]) - TRUSTED), f"Unexpected axioms on {name}")
        file = STANDALONE if name in CHALLENGE else r["module"].replace(".", "/") + ".lean"
        require(found.get((file, name)) == (r["line"], r["kind"], name),
                f"Header and environment differ at {name}")
    pairs = []
    for r in rows:
        p = PREFIX + r["Statement"]
        t = "-" if r["Proof"] == "-" else PREFIX + r["Proof"]
        pairs.append("\t".join([p, table[p]["module"], t, table[t]["module"] if t != "-" else "-",
                               r["Status"]]))
    write(AUDIT / "Contracts", "\n".join(pairs) + "\n")
    env.update(GENERAL_DELTA_CHALLENGE_DIR=str(AUDIT),
               GENERAL_DELTA_REPLAY_INVENTORY=str(AUDIT / "Declarations.jsonl"))
    if args.graph:
        env.update(GENERAL_DELTA_PROOF_GRAPH=str(AUDIT / "Dependencies.jsonl"))
    mode = ["--endpoints-file", str(AUDIT / "Endpoints")] if args.replay else ["--check-only"]
    run("lake", "env", "lean", "--run", "tools/Replay.lean", "GeneralDeltaIP.All",
        *mode, env=env, log="Replay.log" if args.replay else "Check.log")
    require(bootstrap.check() == deps, "Dependencies changed during verification")
    require(files == modules() and path.read_bytes() == (HERE / STANDALONE).read_bytes(),
            "Lean sources changed during verification")
    sigs = {s[0]: s for s in jsonlines(AUDIT / "SourceTypes.jsonl")}
    records = []
    for (f, name), (line, kind, raw) in sorted(found.items()):
        require(raw in sigs, f"Missing compiler signature {raw}")
        records.append({"name": name, "file": f, "line": line, "kind": kind, "raw": raw,
                        "signature": sigs[raw][-1], "review": checks.get((f, name), {}).get("Batch")})
    write(AUDIT / "Reviewed.jsonl", "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in records))
    print(f"Checked {len(rows)} contracts. Empty-kernel replay completed: {args.replay}")
    if args.record:
        evidence.archive(snapshot, files, rows, checks, names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper-tex", type=Path, help="check the TeX statement hashes and labels")
    parser.add_argument("--paper-pdf", type=Path, help="check the inventory against the source PDF")
    parser.add_argument("--require-paper", action="store_true",
                        help="require a checked proof for every numbered manuscript result")
    parser.add_argument("--refresh", action="store_true", help="regenerate the public index and imports")
    parser.add_argument("--check-sources", action="store_true", help="read the pinned records from Git")
    parser.add_argument("--verify", action="store_true", help="check the compiled Lean development")
    parser.add_argument("--replay", action="store_true", help="also replay its full logical closure")
    parser.add_argument("--graph", action="store_true", help="export proof dependencies during verification")
    parser.add_argument("--built", action="store_true", help="use an already built matching project")
    parser.add_argument("--development", action="store_true", help="allow pending independent reviews")
    parser.add_argument("--record", action="store_true", help="build, replay, and save compact reports")
    parser.add_argument("--check-record", action="store_true", help="check saved reports without running Lean")
    args = parser.parse_args()
    if args.record:
        require(not args.built and not args.development, "Recording needs a normal build and full reviews")
        args.graph = args.replay = True
    if args.check_record:
        require(not args.development and not args.record, "Check a saved replay separately")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    import paper
    if args.paper_tex:
        paper.check_tex(args.paper_tex)
    if args.paper_pdf:
        paper.check_pdf(args.paper_pdf)
    require(not (args.require_paper and args.development), "Full coverage needs strict checks")
    AUDIT.mkdir(parents=True, exist_ok=True)
    files = modules()
    sources(files)
    rows = registry()
    checked = {**files, STANDALONE: digest(HERE / STANDALONE)}
    checks = reviews(checked, args.development)
    paper.check(rows, checks, args.refresh, args.development, args.require_paper)
    refs = {r["Source"] for r in rows} | {r["Label"] for r in checks.values()}
    # Revision-specific labels are hashes of individual numbered TeX statements.
    # Supporting library results continue to use their pinned research records.
    refs.difference_update(paper.codes())
    names = generated(files, rows, refs, args.refresh)
    if args.check_sources:
        require(records(refs) == json.loads(read(HERE / "sources.json")),
                "Metadata changed since the pinned research commit")
    if not args.development or all(
            PREFIX + field in {n for _, n in checks}
            for r in rows for field in (r["Statement"], r["Proof"]) if field != "-"):
        report(rows, checks, args.refresh)
    print(f"{len(files)} project modules and one standalone challenge. "
          f"{len(checks)} current statement reviews.")
    print("Registry:", dict(collections.Counter(r["Status"] for r in rows)))
    print("LabelledIP registry status:", rows[0]["Status"])
    if args.check_record:
        import evidence
        evidence.check(files, rows, checks, names)
    if args.verify or args.replay:
        verify(args, files, checks, rows, names)


if __name__ == "__main__":
    main()
