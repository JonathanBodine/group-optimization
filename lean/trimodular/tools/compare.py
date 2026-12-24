"""Run the pinned Lake comparator with a disposable expectation.

Papers I and II express the expected statement as a theorem hole in a
separate challenge export. Generate that fixture only for the comparator.
The public challenge is proof-free and the solution never imports the fixture.
"""

import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import evidence

SLOT = ROOT / ".lake" / "trimodular-comparator"
EXPECT = SLOT / "TrimodularExpected.lean"


def fixture(all_three=False, all_results=False):
    """The equality in the original challenge checks the expanded contract."""
    challenge = (ROOT / "challenge-trimodular.lean").read_bytes()
    names = [evidence.MAIN]
    imports = []
    if all_results:
        names = list(evidence.CONTRACTS)
        imports = [p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
                   for p in sorted((ROOT / "TrimodularChallenges").rglob("*.lean"))
                   if p != ROOT / "TrimodularChallenges/Main.lean"]
    elif all_three:
        names = list(evidence.HEADLINES)
        imports = ["TrimodularChallenges.Representative", "TrimodularChallenges.Weight"]
    preface = "".join(f"import {m}\n" for m in imports)
    expected = "\n\n-- Expected types only. Never imported by the proofs.\n"
    expected += "".join(f"\ntheorem {n} :\n    {evidence.CONTRACTS[n]} := by sorry\n"
                        for n in names)
    return preface.encode("utf-8") + challenge + expected.encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paranoid", action="store_true",
                        help="also run all external checkers bundled with this Lean toolchain")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--all-results", action="store_true",
                       help="compare all 72 numbered results including lettered claims")
    group.add_argument("--all-three", action="store_true",
                        help="include the structural theorems 1.2 and 1.3 with Theorem 1.1")
    args = parser.parse_args()
    target = evidence.comparison_config(args.all_three, args.all_results)
    command = ["lake", "comparator", "--config", target]
    if args.paranoid:
        command.append("--paranoid")
    SLOT.mkdir(parents=True, exist_ok=True)
    content = fixture(args.all_three, args.all_results)
    try:
        stream = EXPECT.open("xb")
    except FileExistsError as exc:
        raise SystemExit(f"Another run or existing fixture at {EXPECT}") from exc
    try:
        with stream:
            stream.write(content)
        print("Only the expected module contains theorem holes. The solution is checked separately.",
              flush=True)
        result = subprocess.run(command, cwd=ROOT)
    finally:
        if EXPECT.is_file() and not EXPECT.is_symlink() and EXPECT.read_bytes() == content:
            EXPECT.unlink()
    raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
