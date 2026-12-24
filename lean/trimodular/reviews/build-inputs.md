# Independent check of replay and release inputs

This is a source comparison with read-only checks on Windows. It does
not record a new build, test-suite run or kernel replay.

## Replay

[audit.py](../audit.py) writes the sorted, deduplicated endpoint names
used by inspection. [original.py](../original.py) writes the keys of the
same filtered name-to-module map it uses to check the proof graph. Each
passes its own absolute file path as one subprocess argument. At review
time, the two lists contained 630 and 605 ASCII names, respectively.
With one separator per name they occupied 35,413 and 34,095 characters.
Either list alone exceeded the Windows process command-line limit.
The separate list of 72 build roots occupied 2,490 characters.

In [Replay.lean](../tools/Replay.lean), file mode preserves order and
passes the names through the same `String.toName`, declaration checks,
closure traversal and kernel replay as direct arguments. It additionally
rejects empty input, blank lines, whitespace, option prefixes, anonymous
names and duplicate Lean names. A line cannot select challenge-only mode.
The inventory and alternate-proof checks are unchanged by the transport.

Use Python, Lake and Lean from the same operating system so absolute
paths and search-path separators agree. The generated files use UTF-8
and LF. The review identified a pre-existing CRLF file that could survive
a text comparison because Python normalizes newlines on reading.
[Inspect.lean](../tools/Inspect.lean) splits on LF. A remaining carriage
return could cause a missing-name error.

**Follow-up.** The writer now compares raw bytes. The
[regression test](../tools/test_audit.py) starts with a CRLF list and
checks that the next write produces the intended LF bytes.

## Release bootstrap

[papers.py](../papers.py) checks the commit's release subtree, enumerates
paths relative to that tree and reads length-framed raw blobs. On the
local pin I independently checked all 2,758 batch frames and blob IDs
(24,206,721 content bytes), found no case-folding collisions and matched
the existing snapshot to tree `1a7cf50dbcd7c3c29ae3bdec5c1bc6264f57c1c1`.
Staging verifies the bytes and tree before renaming. Existing installations
are checked in place. The snapshot excludes the root Lake build directory.

[test_papers.py](../tools/test_papers.py) covers the nested clone with
checkout conversion enabled, preservation of an edited file, unsafe paths,
binary payloads, repeated blob IDs and malformed batch responses. The
integration test needs the release objects locally.

**Follow-up.** A further test now supplies a valid batch frame containing
altered bytes. It checks that the bootstrap rejects the frame before
installing a dependency tree.
