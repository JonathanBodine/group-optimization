"""Install the exact Papers I–II dependency from this public Git checkout."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
import papers

# The Lean sources match the original pin. Only the documentation and
# Dockerfile changed between the audited snapshot and the public release.
PUBLIC_TREE = "bf3c819ca6cfc7ed9583756667ef5d7d4af5c5a7"


def prepare():
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(temp) / "index"))

        def git(*args, data=None):
            return subprocess.check_output(["git", *args], input=data, cwd=ROOT, env=env)

        # In shallow clones, recover the original public tree from HEAD.
        if subprocess.run(["git", "cat-file", "-e", PUBLIC_TREE], cwd=ROOT,
                          stderr=subprocess.DEVNULL).returncode:
            entries = git("ls-tree", "-z", "HEAD:lean").split(b"\0")
            base = b"".join(row + b"\0" for row in entries if row and
                            row.split(b"\t", 1)[1] not in {b"trimodular", b"general-delta", b"manuscripts"})
            if git("mktree", "-z", data=base).decode().strip() != PUBLIC_TREE:
                raise SystemExit("Missing base tree. Fetch commit 81410d5878dd4a30d6e603abf8ede797bd66f9ae.")
        git("read-tree", "--prefix=release/lean/", PUBLIC_TREE)
        git("apply", "--cached", "--whitespace=nowarn", "--directory=release/lean",
            str(HERE / "papers.patch"))
        root = git("write-tree").decode().strip()
        if git("rev-parse", root + ":release/lean").decode().strip() != papers.TREE:
            raise SystemExit("Dependency does not match the archived Git tree")
    # Only this bootstrap process uses a locally constructed tree. The
    # verifier itself and its recorded source and dependency hashes stay intact.
    papers.REV = root
    papers.main()


if __name__ == "__main__":
    prepare()
