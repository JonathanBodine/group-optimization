"""Trace a checked proof through compiler-generated declarations and imported libraries.

The local declaration index suffices for most paper questions. This tool
uses the full replay graph when a path continues into another project.
It accepts either the original JSON Lines file or a gzip copy of it.
"""

import argparse
from collections import Counter, deque
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "verification"
GRAPH = ROOT / ".lake/trimodular-audit/Dependencies.jsonl"


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def load_graph(path, counts):
    require(path.is_file(), f"Missing {path}. Run the strict replay with --write-report.")
    read = gzip.open if path.suffix == ".gz" else open
    digest = hashlib.sha256()
    modules, edges = {}, {}
    with read(path, "rb") as f:
        for data in f:
            digest.update(data)
            name, module, deps = json.loads(data)
            require(name not in edges, f"Repeated declaration {name}")
            modules[name], edges[name] = module, deps
    require(digest.hexdigest() == counts["dependencies_sha256"],
            "Dependency file differs from this replay report")
    require(len(edges) == counts["replayed"] and
            all(d in edges for deps in edges.values() for d in deps),
            "Inconsistent dependency closure")
    return modules, edges


def search(edges, roots):
    """Predecessors in a breadth-first search, with one entry per reachable name."""
    prev = dict.fromkeys(roots)
    pending = deque(prev)
    while pending:
        v = pending.popleft()
        for w in edges[v]:
            if w not in prev:
                prev[w] = v
                pending.append(w)
    return prev


def reverse(edges):
    parents = {n: [] for n in edges}
    for n, deps in edges.items():
        for d in deps:
            parents[d].append(n)
    return parents


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--graph", type=Path, help="raw or gzip-compressed Dependencies.jsonl")
    cli.add_argument("--start", help="source declaration, defaulting to Theorem 1.1")
    choice = cli.add_mutually_exclusive_group()
    choice.add_argument("--to", help="target name or unique suffix, including private declarations")
    choice.add_argument("--module", help="all endpoints reaching this exact imported module")
    args = cli.parse_args()
    subprocess.run([sys.executable, "-B", "audit.py", "--check-report"], cwd=ROOT, check=True)
    report = json.loads((OUT / "Replay.json").read_text(encoding="utf-8"))
    table = json.loads((OUT / "Endpoints.json").read_text(encoding="utf-8"))
    names = {x["name"] for x in table}
    counts, theorem = report["proof_graph"], report["main"]
    path = args.graph or (GRAPH if GRAPH.exists() else GRAPH.with_suffix(".jsonl.gz"))
    modules, edges = load_graph(path, counts)

    def resolve(name):
        for candidate in (name, theorem.rsplit(".", 1)[0] + "." + name):
            if candidate in edges:
                return candidate
        hits = [n for n in edges if n.endswith("." + name)]
        require(len(hits) == 1, f"{name} matches {len(hits)} declarations. Use an exact compiler name.")
        return hits[0]

    proof = search(edges, [theorem])
    for name, record in counts["contracts"].items():
        prop = record["statement"]
        statement = search(edges, [prop])
        require(prop in edges[name] and name in names and prop in names and
                len(statement) == record["statement_closure"] and
                not any(modules[n].startswith("TrimodularIP.") for n in statement) and
                len(search(edges, [name])) == record["proof_closure"],
                f"Contract graph differs from the report for {name}")
    require(len(proof) == counts["main_closure"] and
            Counter(modules[n].split(".")[0] for n in proof) == counts["main_by_module_root"] and
            {x["name"] for x in table if x["in_main_proof"]} == names.intersection(proof) and
            len(search(edges, names)) == counts["mapped_closure"],
            "Replay graph disagrees with the signature archive or report")
    print(f"Checked graph of {len(edges)} declarations against {report['papers']['variant']} report.")
    start = resolve(args.start) if args.start else theorem
    prev = proof if start == theorem else search(edges, [start])
    print(f"{start} reaches {len(prev)} declarations including itself.")
    if args.module:
        targets = {n for n, module in modules.items() if module == args.module}
        require(targets, f"Unknown module in this replay graph: {args.module}")
        touched = names.intersection(search(reverse(edges), targets))
        print(f"{len(touched)} of {len(names)} endpoints depend on {args.module}.")
        for name in sorted(touched):
            print(" ", name)
    elif args.to:
        targets = {resolve(args.to)}
    else:
        return
    target = next((n for n in prev if n in targets), None)
    require(target is not None, f"No path from {start} to the requested target")
    trail = []
    while target is not None:
        trail.append(target)
        target = prev[target]
    print(f"Shortest path of {len(trail)-1} edges")
    for i, name in enumerate(reversed(trail)):
        print(f"{i:3}  {name}  [{modules[name]}]")


if __name__ == "__main__":
    main()
