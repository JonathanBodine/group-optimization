"""Offline bootstrap tests. Run python3 -B tools/test_papers.py in the source clone."""

import hashlib
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
try:
    import papers
finally:
    sys.path.pop(0)


class Bootstrap(unittest.TestCase):
    def setUp(self):
        scratch = ROOT / ".lake"
        scratch.mkdir(exist_ok=True)
        temp = tempfile.TemporaryDirectory(prefix="pin-", dir=scratch)
        self.addCleanup(temp.cleanup)
        self.project = Path(temp.name) / "project"
        self.project.mkdir()
        self.dest = self.project / ".lake" / "papers"
        for name, value in (("HERE", self.project), ("PAPERS", self.dest)):
            override = patch.object(papers, name, value)
            override.start()
            self.addCleanup(override.stop)

    def test_nested_clone_with_checkout_filters(self):
        # Real local Git objects. Avoid network access and any Git configuration edits.
        settings = {"GIT_NO_LAZY_FETCH": "1", "GIT_ALLOW_PROTOCOL": "file",
                    "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "core.autocrlf",
                    "GIT_CONFIG_VALUE_0": "true"}
        with patch.dict(os.environ, settings):
            papers.main()
            self.assertEqual(papers.snapshot(self.dest), (papers.TREE, len(papers.manifest())))
            target = self.dest / "lakefile.toml"
            self.assertEqual(target.read_bytes(), papers.git("cat-file", "blob",
                                                             papers.TREE + ":lakefile.toml"))
            target.write_bytes(b"local edits\n")
            with self.assertRaisesRegex(SystemExit, "differs from the pin"):
                papers.main()
            self.assertEqual(target.read_bytes(), b"local edits\n")

    def test_unsafe_tree_entry(self):
        for name in ("../escape", "/absolute", "X:/drive", "..\\escape",
                     "safe/../escape", "safe//file", "file:stream", ".git/config", "NUL.txt"):
            with self.subTest(name=name):
                entry = b"100644 blob " + b"a" * 40 + b"\t" + name.encode() + b"\0"
                with patch.object(papers, "git", return_value=entry):
                    with self.assertRaisesRegex(SystemExit, "Unsafe dependency path"):
                        papers.manifest()

    def test_altered_content_never_installed(self):
        # A batch can have valid framing and still differ from the pinned blob.
        oid = hashlib.sha1(b"blob 4\0true").hexdigest()
        frame = oid.encode() + b" blob 4\nfake\n"
        with patch.object(papers, "manifest", return_value={"proof.lean": oid}), \
                patch.object(papers, "git", side_effect=[papers.TREE.encode(), frame]):
            with self.assertRaisesRegex(SystemExit, "differs from the pin"):
                papers.main()
        self.assertFalse(self.dest.exists())

    def test_batch_protocol(self):
        data = b"\0\r\nnot a header\n"
        oid = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
        frame = oid.encode() + b" blob %d\n" % len(data) + data + b"\n"
        with patch.object(papers, "manifest", return_value={"a": oid, "b": oid}):
            with patch.object(papers, "git", return_value=frame * 2):
                papers.materialize(self.project)
            for name in ("a", "b"):
                self.assertEqual((self.project / name).read_bytes(), data)
            for bad in (frame[:-1], frame.replace(b" blob ", b" tree "), b"missing\n"):
                with patch.object(papers, "git", return_value=bad):
                    with self.assertRaises(SystemExit):
                        papers.materialize(self.project)


if __name__ == "__main__":
    unittest.main()
