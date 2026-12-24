"""Replay the part of this project that avoids Paper II's SeymourDecomp.

The usual build and replay include the whole proof. This additional,
deliberately partial check uses the original release, even on a machine
that cannot elaborate its largest private finite decision proofs.
"""

import argparse
from functools import cache
import hashlib
import json
import os
import re
import subprocess
import sys

import audit
import evidence
import papers

ROOT = audit.HERE
WORK = ROOT / ".lake/trimodular-original"
MODULE = "GroupOptimization.Matroid.SeymourDecomp"
REPORT = "Original.json"


def select(files):
    """Follow the imports in the two source trees. Lean will also check
    the actual imported module list before any result is recorded.
    """
    imports = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)", re.M)

    @cache
    def direct(mod):
        for root in (ROOT, papers.PAPERS):
            path = root / audit.module_path(mod)
            if path.is_file():
                return imports.findall(audit.read(path))
        return []

    @cache
    def depends(mod):
        return mod == MODULE or any(depends(d) for d in direct(mod))

    modules = {p[:-5].replace("/", ".") for p in files}
    keep = {m for m in modules if not depends(m)}
    roots = keep - {d for m in keep for d in direct(m)}
    return sorted(roots), keep, sorted(modules - keep)


def identity(inputs):
    return hashlib.sha256(evidence.render(inputs).encode()).hexdigest()


def targets(rows, excluded):
    names = set(audit.endpoints(rows))
    # Every advertised name is uniquely located by the source review.
    files = audit.modules()
    labels = set(re.findall(r"\\label\{([^}]+)\}", "\n".join(
        audit.read(p) for p in (audit.PAPER / "sections").glob("*.tex"))))
    reviewed = audit.reviews(files, labels)
    owners = [(n, path[:-5].replace("/", ".")) for path, n in reviewed if n in names]
    audit.require(set(dict(owners)) == names and len(owners) == len(names),
                  "Expected one reviewed source per endpoint")
    skip = sorted(n for n, m in owners if m in excluded)
    incomplete = [k for k, row in rows.items()
                  if any(audit.PREFIX + x in skip for x in row["Endpoints"].split())]
    return dict(sorted((n, m) for n, m in owners if m not in excluded)), skip, incomplete


def run(*args, env=None):
    subprocess.run(args, check=True, cwd=ROOT, env=env)


def replay(roots, keep, names):
    WORK.mkdir(parents=True, exist_ok=True)
    run("lake", "build", *roots)
    module = "TrimodularOriginal"
    source = WORK / (module + ".lean")
    check = 'import Lean\n' + ''.join(f'import {m}\n' for m in sorted(keep))
    check += """
open Lean Elab Command in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  let names := String.intercalate "\\n" (mods.toList.map Name.toString)
  IO.FS.writeFile ".lake/trimodular-original/Imports" names
"""
    audit.write(source, check)
    run("lake", "env", "lean", "-R", str(WORK), "-o", str(source.with_suffix(".olean")),
        str(source))
    imports = set(audit.read(WORK / "Imports").splitlines())
    present = {m for m in imports if m.startswith(("TrimodularIP.", "TrimodularChallenges."))}
    audit.require(present == keep and MODULE not in imports, "Unexpected compiler import list")
    env = os.environ.copy()
    env.pop("TRIMODULAR_CHALLENGE_DIR", None)
    env.update(LEAN_PATH=os.pathsep.join(filter(None, [str(WORK), env.get("LEAN_PATH")])),
               TRIMODULAR_REPLAY_INVENTORY=str(WORK / "Declarations.jsonl"),
               TRIMODULAR_PROOF_GRAPH=str(WORK / "Dependencies.jsonl"))
    audit.write(WORK / "Endpoints", "".join(name + "\n" for name in names))
    run("lake", "env", "lean", "--run", "tools/Replay.lean", module,
        "--endpoints-file", str(WORK / "Endpoints"), env=env)
    deps, edges = {}, {}
    for n, mod, used in audit.jsonlines(WORK / "Dependencies.jsonl"):
        audit.require(n not in deps, f"Duplicate graph node {n}")
        deps[n], edges[n] = mod, used
    audit.require(all(d in deps for ds in edges.values() for d in ds), "Incomplete proof graph")
    local = {n for n, _, _, owner in audit.jsonlines(WORK / "Declarations.jsonl") if not owner}
    audit.require(local <= deps.keys() and all(deps.get(n) == mod for n, mod in names.items()) and
                  MODULE not in deps.values(), "Unexpected declaration closure")
    return len(deps), len(local)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument("--write-report", action="store_true",
                       help="save a supplementary report after the original-dependency replay")
    modes.add_argument("--check-report", action="store_true",
                       help="compare the scope and inputs offline, without running Lean")
    args = cli.parse_args()
    run(sys.executable, "-B", "audit.py", "--strict")
    inputs = evidence.sources()
    files = audit.modules()
    rows = audit.inventory()
    if args.check_report:
        report = json.loads(audit.read(evidence.OUT / REPORT))
        excluded = report["excluded_modules"]
        all_modules = {p[:-5].replace("/", ".") for p in files}
        audit.require(excluded == sorted(set(excluded)) and set(excluded) <= all_modules,
                      "Unknown or duplicate excluded modules")
        if papers.PAPERS.exists() and evidence.release()["variant"] == "original":
            audit.require(select(files)[2] == excluded, "Original import closure differs")
            print("Checked the subset against the pinned import graph.")
        else:
            print("Original dependency absent. Checking recorded scope internally only.")
        version = audit.read(ROOT / "lean-toolchain").strip().split(":v")[-1]
        audit.require(report.get("lean", "").startswith(f"Lean (version {version},") and
                      report.get("replayed", 0) >= report.get("local_logical", 0) >=
                      report.get("endpoints", 0) > 0, "Invalid version or missing counts")
    else:
        release = evidence.release()
        audit.require(release["variant"] == "original", "Run in the original project after papers.py")
        packages = evidence.pins()
        roots, keep, excluded = select(files)

    names, skip, incomplete = targets(rows, excluded)
    audit.require(evidence.MAIN in skip, "Expected the main theorem outside this subset")
    scope = {
        "command": "python3 original.py --write-report",
        "inputs_sha256": identity(inputs),
        "commit": papers.REV,
        "original_tree": papers.TREE,
        "omitted_dependency": MODULE,
        "excluded_modules": excluded,
        "excluded_endpoints": skip,
        "labels_with_excluded_endpoints": incomplete,
        "modules": len(files) - len(excluded),
        "endpoints": len(names),
        "results_with_all_endpoints": len(rows) - len(incomplete),
    }
    print(f"Original release subset of {scope['modules']} modules and {len(names)} endpoints.")
    print("The main theorem is outside this additional check.")
    if args.check_report:
        audit.require(all(report.get(k) == v for k, v in scope.items()),
                      "Original-dependency scope or inputs differ from the report")
        print("Archived subset matches these inputs. No new Lean check.")
        return
    total, local = replay(roots, keep, names)
    evidence.verify_inputs(inputs)
    audit.require(release == evidence.release() and packages == evidence.pins(),
                  "Dependencies changed during verification")
    print(f"Replayed {total} declarations including {local} local logical declarations.")
    if args.write_report:
        result = dict(scope, replayed=total, local_logical=local,
                      lean=evidence.text(["lake", "env", "lean", "--version"]))
        evidence.OUT.mkdir(exist_ok=True)
        evidence.save(REPORT, evidence.render(result))
        print(f"Saved {evidence.OUT / REPORT}")


if __name__ == "__main__":
    main()
