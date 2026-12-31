#!/usr/bin/env python3
"""Prepare the two earlier papers and check the local trimodular dependency.

The default build uses the original release. --low-memory prepares a separate
copy with the same private proof partition used by the trimodular project.
--check verifies either variant without writing or requiring Git.
"""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TRIM = HERE.parent / "trimodular"
TRIM_REV = "cf98bf2cb95a51aec74b015222ebb02f5e083db8"
TRIM_TREES = {"TrimodularIP": "721e0b1252553a80bdd954258cb966716022eeea",
              "TrimodularChallenges": "8e62cadb6fed29019bbead80b8cd8d4e1c88e00f"}
RELEASE = "b26a0a2c1f6b689299b1797341abae60898c7f29"
ORIGINAL = "1a7cf50dbcd7c3c29ae3bdec5c1bc6264f57c1c1"
PARTITION = "2e25da637ad8ad5c3f48a0c2f766eab496687de6"
if not (TRIM / "papers.py").is_file():
    raise SystemExit("Expected the trimodular project next to general-delta")
# Do not shadow this project's audit and evidence modules with the sibling's.
sys.path.insert(0, str(TRIM))
try:
    import papers
    import low_memory
finally:
    sys.path.pop(0)


def check(project=TRIM):
    if (papers.REV, papers.TREE, low_memory.TREE) != (RELEASE, ORIGINAL, PARTITION):
        raise SystemExit("Dependency pins in the trimodular checkout changed")
    for folder, expected in TRIM_TREES.items():
        actual = papers.snapshot(project / folder)[0]
        if actual != expected:
            raise SystemExit(f"{folder} has changed since {TRIM_REV}. Review before changing pins.")
    if (project / "lean-toolchain").read_text().strip() != (HERE / "lean-toolchain").read_text().strip():
        raise SystemExit("The two Lake packages need the same Lean version")
    dep = project / ".lake" / "papers"
    if not dep.exists():
        raise SystemExit("Run python3 -B bootstrap.py before building")
    actual, files = papers.snapshot(dep)
    if actual not in {ORIGINAL, PARTITION}:
        raise SystemExit(f"Unrecognized dependency tree {actual}")
    return {"trimodular": TRIM_REV, "source_trees": TRIM_TREES, "papers": RELEASE,
            "tree": actual, "files": files, "variant": "original" if actual == ORIGINAL
            else "partitioned private proofs"}


def prepare_partition():
    if not (HERE / ".lake").exists():
        (HERE / ".lake").mkdir()
    dest = HERE / ".lake" / "partitioned"
    if dest.exists() or dest.is_symlink():
        raise SystemExit(f"An isolated copy already exists at {dest}. No files were overwritten.")
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        root = Path(tmp) / "partitioned"
        root.mkdir()
        low_memory.copy_snapshot(root)
        check(root / "trimodular")
        shutil.copytree(HERE, root / HERE.name,
                        ignore=shutil.ignore_patterns(".lake", "__pycache__", ".git"))
        root.rename(dest)
    print(f"Run the build and audit in {dest / HERE.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--low-memory", action="store_true")
    group.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.check:
        papers.main()
    print(json.dumps(check(), indent=2))
    if args.low_memory:
        prepare_partition()


if __name__ == "__main__":
    main()
