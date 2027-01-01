"""Compact reports for the general-delta empty-kernel replay.

Called by audit.py. The full transitive graph stays under .lake. Keep all
local logical edges, the owner modules of direct external dependencies,
each named signature, and hashes of the sources and reports.
"""
from collections import Counter
import hashlib
import json
import re

from audit import (ALL, AUDIT, CHALLENGE, HERE, PIN, PREFIX, STANDALONE, TRUSTED,
                   digest, jsonlines, module, modules, read, require, write)


DEST = HERE / "verification"
OUTPUTS = ["Endpoints.json", "Signatures.jsonl", "Local.jsonl", "Imports.json", "Replay.log"]


def inputs():
    paths = {ALL, STANDALONE, "challenge-results.lean", "lakefile.toml", "lake-manifest.json",
             "lean-toolchain", "audit.py", "evidence.py", "bootstrap.py", "tools/Inspect.lean",
             "tools/Replay.lean", "sources.json", "results.tsv", "STATEMENTS.md",
             "PAPER.md", "paper.py", "vendor/README.md", "vendor/LICENSE",
             "vendor/GraphMinor-LICENSE"}
    paths.update(p.relative_to(HERE).as_posix() for p in (HERE / "paper").glob("*.tsv"))
    paths.update(p.relative_to(HERE).as_posix() for p in (HERE / "reviews").glob("*.tsv"))
    return {**modules(), **{p: digest(HERE / p) for p in paths}}


def dump(obj):
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def lines(items):
    return "".join(json.dumps(i, sort_keys=True, ensure_ascii=False) + "\n" for i in items)


def extract_graph():
    local = {n: (m, kind, owner) for n, m, kind, owner in jsonlines(AUDIT / "Declarations.jsonl")}
    logical = {n for n, (_, _, owner) in local.items() if not owner}
    graph = {}
    origins = {}
    hashes = []
    for name, mod, edges in jsonlines(AUDIT / "Dependencies.jsonl"):
        require(name not in origins, f"Duplicate in replay closure {name}")
        origins[name] = mod
        if name in logical:
            graph[name] = sorted(edges)
        hashes.append(hashlib.sha256(json.dumps([name, mod, sorted(edges)]).encode()).digest())
    require(graph.keys() == logical, "Incomplete replay graph")
    records = []
    for name, (mod, kind, owner) in sorted(local.items()):
        rec = dict(name=name, module=mod, kind=kind)
        if owner:
            require(owner in logical and name not in origins, f"Unexpected runtime copy {name}")
            rec["runtime_of"] = owner
        else:
            require(origins[name] == mod, f"Conflicting module for {name}")
            rec["local"] = [n for n in graph[name] if n in logical]
            rec["external_modules"] = sorted({origins[n] for n in graph[name] if n not in logical})
        records.append(rec)
    write(DEST / "Local.jsonl", lines(records))
    return dict(closure_sha256=hashlib.sha256(b"".join(sorted(hashes))).hexdigest().upper(),
                transitive_declarations=len(origins), local_logical_declarations=len(logical),
                local_logical_theorems=sum(local[n][1] == "theorem" for n in logical),
                runtime_copies=len(local) - len(logical))


def check_log(log, names, rows):
    require([l[9:] for l in log.splitlines() if l.startswith("replayed ")] == names,
            "Incomplete endpoint replay")
    for r in rows:
        p = PREFIX + r["Statement"]
        proof = PREFIX + r["Proof"]
        line = f"Open goal {p}." if r["Status"] == "OPEN" else f"Checked {proof} against {p}."
        require(line in log.splitlines(), f"Replay did not report {p}")
    def number(pattern):
        hits = re.findall(pattern, log, re.M)
        require(len(hits) == 1, f"Missing replay record {pattern}")
        return int(hits[0])
    require(number(r"^Checked (\d+) independent propositions") == len(rows),
            "Wrong number of independent propositions")
    return dict(challenge_closure=number(r"^Verified the independent challenge and equality \((\d+)"),
                init_foundations=number(r"^Matched (\d+) foundational declarations against Init\."),
                transitive_declarations=number(r"^Extended kernel replay: (\d+) declarations$"),
                local_logical_declarations=number(r"^Full inventory: (\d+) logical"),
                local_logical_theorems=number(r"^Full inventory: \d+ logical declarations, (\d+) theorems"),
                runtime_copies=number(r"^Full inventory: .+theorems, (\d+) runtime copies$"))


def summary(files, rows, checks, names):
    import paper
    return dict(research_snapshot=PIN, lean=read(HERE / "lean-toolchain").strip(),
                numbered_results=paper.summary(),
                module_count=len(files), standalone=STANDALONE,
                named_declarations=len(checks), endpoints=len(names),
                results=dict(Counter(r["Status"] for r in rows)),
                reviews=dict(Counter(r["Verdict"] for r in checks.values())),
                challenge_status=rows[0]["Status"], allowed_axioms=sorted(TRUSTED),
                **check_log(read(DEST / "Replay.log"), names, rows))


def report_hashes():
    return {p: digest(DEST / p) for p in OUTPUTS}


def archive(snapshot, files, rows, checks, names):
    require(snapshot == inputs(), "Files changed during the build or replay")
    log = read(AUDIT / "Replay.log")
    check_log(log, names, rows)
    write(DEST / "Replay.log", log)
    write(DEST / "Imports.json", read(AUDIT / "Imports.json"))
    write(DEST / "Endpoints.json", dump(json.loads(read(AUDIT / "Endpoints.json"))))
    write(DEST / "Signatures.jsonl", read(AUDIT / "Reviewed.jsonl"))
    graph = extract_graph()
    report = summary(files, rows, checks, names)
    require(all(report[k] == v for k, v in graph.items() if k in report),
            "Counts differ between kernel log and graph")
    report.update(graph, inputs=snapshot, reports=report_hashes(),
                  dependencies=json.loads(read(AUDIT / "Libraries.json")))
    write(DEST / "Replay.json", dump(report))
    check(files, rows, checks, names)


def check(files, rows, checks, names):
    from bootstrap import (check_topology, check_graph_minor, TRIM_REV, TRIM_TREES, RELEASE,
                           ORIGINAL, PARTITION)
    require((DEST / "Replay.json").is_file(), "No recorded kernel replay in verification/")
    report = json.loads(read(DEST / "Replay.json"))
    require(report["inputs"] == inputs(), "Sources or checks differ from the recorded replay")
    require(report["reports"] == report_hashes(), "Replay report hashes differ")
    require(all(report[k] == v for k, v in summary(files, rows, checks, names).items()),
            "Recorded totals do not agree with the current statement inventory")
    dep = report["dependencies"]
    require(dep["graph_minor"] == check_graph_minor(), "Mismatch in Graph Minors sources")
    require(dep["schoenflies"] == check_topology(), "Mismatch in Jordan–Schönflies sources")
    require((dep["trimodular"], dep["source_trees"], dep["papers"]) ==
            (TRIM_REV, TRIM_TREES, RELEASE) and dep["tree"] in {ORIGINAL, PARTITION},
            "Unknown dependency snapshot in replay record")
    require(read(DEST / "Imports.json") == read(AUDIT / "Imports.json"), "Import graph differs")
    local = {r["name"]: r for r in jsonlines(DEST / "Local.jsonl")}
    logical = {n for n, r in local.items() if "runtime_of" not in r}
    require(len(logical) == report["local_logical_declarations"] and
            sum(local[n]["kind"] == "theorem" for n in logical) == report["local_logical_theorems"] and
            len(local) - len(logical) == report["runtime_copies"], "Local inventory counts differ")
    for n, r in local.items():
        require((r["runtime_of"] in logical if "runtime_of" in r else set(r["local"]) <= logical),
                f"Unknown local dependency of {n}")
    signatures = list(jsonlines(DEST / "Signatures.jsonl"))
    require(len(signatures) == len(checks) and
            {(s["file"], s["name"]) for s in signatures} == checks.keys(), "Review coverage differs")
    for s in signatures:
        f, name, raw = s["file"], s["name"], s["raw"]
        origin = "GeneralDeltaStandalone" if f == STANDALONE else module(f)
        require(raw in logical and local[raw]["module"] == origin and local[raw]["kind"] == s["kind"]
                and checks[f, name]["Batch"] == s["review"] and s["signature"].strip(),
                f"Mismatch in signature record of {name}")
    table = json.loads(read(DEST / "Endpoints.json"))
    require(len(table) == len(names) and {r["name"] for r in table} == set(names),
            "Endpoint names differ")
    for ep in table:
        n = ep["name"]
        require(n in logical and local[n]["module"] == ep["module"] and
                (n not in CHALLENGE or ep["kind"] == CHALLENGE[n]) and
                not set(ep["axioms"]) - TRUSTED, f"Mismatch at endpoint {n}")
    print(f"Record matches {len(checks)} signatures and {len(names)} endpoints. "
          f"Recorded closure: {report['transitive_declarations']} declarations.")
