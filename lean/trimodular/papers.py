"""Materialize and verify the exact Paper I and II release used by this Lake project.

Run inside a clone of JonathanBodine/strongly-polynomial-lp. This command
only reads Git objects. It never switches branches or replaces edited files.
"""

import hashlib
import io
import ntpath
from pathlib import Path, PureWindowsPath
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REV = "b26a0a2c1f6b689299b1797341abae60898c7f29"
TREE = "1a7cf50dbcd7c3c29ae3bdec5c1bc6264f57c1c1"
PAPERS = HERE / ".lake" / "papers"


def git(*args, data=None):
    return subprocess.check_output(["git", *args], cwd=HERE, input=data)


def manifest():
    """Read repository-root-relative paths, even from a nested project directory."""
    tracked = {}
    for entry in git("ls-tree", "--full-tree", "-rz", TREE).split(b"\0"):
        if not entry:
            continue
        meta, name = entry.split(b"\t", 1)
        mode, kind, oid = meta.split()
        path = name.decode()
        if kind != b"blob" or mode != b"100644":
            raise SystemExit(f"Unexpected Git entry {path}")
        reserved = (ntpath.isreserved(path) if hasattr(ntpath, "isreserved")
                    else any(PureWindowsPath(part).is_reserved() for part in path.split("/")))
        if (reserved or "\\" in path or ":" in path or path in tracked or
                any(part in {"", ".", ".."} or part.lower() == ".git" or
                    part.endswith((" ", ".")) for part in path.split("/"))):
            raise SystemExit(f"Unsafe dependency path {path!r}")
        tracked[path] = oid.decode()
    if not tracked:
        raise SystemExit("Empty release tree")
    return tracked


def materialize(dest):
    """Read raw Git blobs. Checkouts and archives may apply line-ending filters."""
    tracked = manifest()
    request = "".join(oid + "\n" for oid in tracked.values()).encode("ascii")
    stream = io.BytesIO(git("cat-file", "--batch", data=request))
    for path, oid in tracked.items():
        header = stream.readline().split()
        if (len(header) != 3 or header[:2] != [oid.encode("ascii"), b"blob"]
                or not header[2].isdigit()):
            raise SystemExit(f"Unexpected Git blob header for {path}")
        size = int(header[2])
        data = stream.read(size)
        if len(data) != size or stream.read(1) != b"\n":
            raise SystemExit(f"Incomplete Git blob for {path}")
        target = dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as out:
            out.write(data)
    if stream.read(1):
        raise SystemExit("Unexpected trailing data from git cat-file")


def check(root):
    """Verify every tracked source, including ancillary data, by its Git object ID."""
    tracked = manifest()
    for rel, expected in tracked.items():
        p = root / rel
        if not p.is_file() or p.is_symlink():
            raise SystemExit(f"Missing or linked dependency file {rel}")
        data = p.read_bytes()
        actual = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
        if actual != expected:
            raise SystemExit(f"Local dependency differs from the pin in {rel}")
    extras = [str(p) for p in root.rglob("*.lean")
              if ".lake" not in p.relative_to(root).parts
              and p.relative_to(root).as_posix() not in tracked]
    if extras:
        raise SystemExit(f"{len(extras)} untracked Lean sources, including {extras[0]}")
    return len(tracked)


def snapshot(root):
    """Compute a snapshot's Git tree, treating all release files as 100644."""
    count = 0

    def object_id(tag, data):
        header = tag + b" " + str(len(data)).encode() + b"\0"
        return hashlib.sha1(header + data).digest()

    def visit(directory):
        nonlocal count
        entries = []
        for p in directory.iterdir():
            if directory == root and p.name == ".lake":
                continue
            if p.is_symlink():
                raise SystemExit(f"Unexpected symlink {p}")
            name = p.name.encode()
            if p.is_dir():
                key, mode, oid = name + b"/", b"40000", visit(p)
            elif p.is_file():
                data = p.read_bytes()
                key, mode, oid = name, b"100644", object_id(b"blob", data)
                count += 1
            else:
                raise SystemExit(f"Unexpected dependency entry {p}")
            entries.append((key, mode + b" " + name + b"\0" + oid))
        return object_id(b"tree", b"".join(b for _, b in sorted(entries)))

    return visit(root).hex(), count


def main():
    try:
        tree = git("rev-parse", "--verify", REV + ":release/lean").decode().strip()
    except subprocess.CalledProcessError as exc:
        raise SystemExit(f"Missing release. Run git fetch origin {REV} and retry.") from exc
    if tree != TREE:
        raise SystemExit(f"Unexpected release tree {tree}")
    if PAPERS.is_symlink():
        raise SystemExit(f"Linked dependency directory {PAPERS}")
    if not PAPERS.exists():
        PAPERS.parent.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=PAPERS.parent) as temp:
            dest = Path(temp) / "papers"
            dest.mkdir()
            materialize(dest)
            if snapshot(dest) != (TREE, check(dest)):
                raise SystemExit("Unexpected contents of the staged release")
            dest.rename(PAPERS)
    count = check(PAPERS)
    if snapshot(PAPERS) != (TREE, count):
        raise SystemExit("Unexpected contents of the release snapshot")
    print(f"Verified {count} files in release/lean at {REV}.")


if __name__ == "__main__":
    main()
