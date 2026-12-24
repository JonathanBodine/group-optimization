"""Offline source checks. Run python3 -B tools/test_audit.py from trimodular/."""

import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
try:
    import audit
    import evidence
finally:
    sys.path.pop(0)


class Scratch(unittest.TestCase):
    def setUp(self):
        scratch = ROOT / ".lake"
        scratch.mkdir(exist_ok=True)
        temp = tempfile.TemporaryDirectory(prefix="audit-tests-", dir=scratch)
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for module, attr, value in ((audit, "HERE", self.root), (evidence, "ROOT", self.root),
                                    (audit, "ALL", self.root / "TrimodularIP/All.lean")):
            override = patch.object(module, attr, value)
            override.start()
            self.addCleanup(override.stop)

    def put(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


STMT = "TrimodularChallenges/Claim.lean"
PROOF = "TrimodularIP/Proof.lean"


class GeneratedFiles(Scratch):
    def test_repair_crlf_endpoints(self):
        path = self.root / "Endpoints"
        path.write_bytes(b"Proof.one\r\nProof.two\r\n")
        audit.write(path, "Proof.one\nProof.two\n")
        self.assertEqual(path.read_bytes(), b"Proof.one\nProof.two\n")


class Challenge(Scratch):
    source = ("import TrimodularChallenges.Main\n"
              "def challengeTrimodular : Prop := TrimodularIP.Trimodular\n"
              "theorem challengeTrimodular_eq : challengeTrimodular = TrimodularIP.Trimodular := rfl\n")

    def test_named_check(self):
        self.put(audit.CHALLENGE, self.source)
        self.assertEqual(list(audit.headers(audit.CHALLENGE)),
                         [(2, "challengeTrimodular", "definition"),
                          (3, "challengeTrimodular_eq", "theorem")])

    def test_unaccounted_or_anonymous(self):
        for source in (self.source.replace("theorem challengeTrimodular_eq", "example"),
                       self.source + "theorem extra : True := trivial\n",
                       self.source + "example : True := trivial\n"):
            self.put(audit.CHALLENGE, source)
            with self.assertRaisesRegex(SystemExit, "named equality"):
                list(audit.headers(audit.CHALLENGE))

    def test_unexpected_import(self):
        self.put(audit.CHALLENGE, "import TrimodularIP.Main\n" + self.source)
        with self.assertRaisesRegex(SystemExit, "public Main"):
            list(audit.headers(audit.CHALLENGE))

    def test_named_reviews(self):
        checks = {(audit.CHALLENGE, n): {"Label": "thm:main", "Verdict": v}
                  for n, v in [("challengeTrimodular", "MATCH"),
                               ("challengeTrimodular_eq", "HELPER")]}
        audit.check_challenge_reviews(checks)
        for key, entry in checks.items():
            for bad in [dict(entry, Verdict="PARTIAL"), dict(entry, Label="thm:other")]:
                with self.assertRaisesRegex(SystemExit, "thm:main"):
                    audit.check_challenge_reviews({**checks, key: bad})


class SourceSignatures(Scratch):
    def test_cycles_and_missing_roots(self):
        edges = {"A": ["B", "propext"], "B": ["A", "Classical.choice"],
                 "propext": [], "Classical.choice": [], "C": ["B"], "unused": []}
        axioms = evidence.axiom_dependencies(edges, ["C", "unused"], evidence.TRUSTED)
        self.assertEqual(axioms, {"C": ["Classical.choice", "propext"], "unused": []})
        with self.assertRaisesRegex(SystemExit, "Missing reviewed"):
            evidence.axiom_dependencies(edges, ["absent"], evidence.TRUSTED)

    def test_private_names_and_ranges(self):
        self.put(PROOF, "private theorem prop : True := by\n  trivial\n")
        raw, name = "_private.Proof.prop", "Proof.prop"
        found = {(PROOF, name): (1, "theorem", raw)}
        row = [raw, name, "TrimodularIP.Proof", 1, "theorem", 1, 2, "Proof.prop : True"]

        def inspect(data):
            return evidence.source_types(self.root, found, {}, lambda _: data)

        types = inspect([row])
        self.assertEqual(types[raw]["source"], PROOF + "#L1")
        for bad in [[], [row, row], [[raw, "wrong", *row[2:]]],
                    [[*row[:5], 1, 3, "bad"]], [[*row[:-1], " "]]]:
            with self.assertRaises(SystemExit):
                inspect(bad)
        with self.assertRaisesRegex(SystemExit, "Graph and Lean disagree"):
            evidence.signature_index(found, types, {raw: []}, {raw: {"axioms": ["propext"]}})

    def test_archived_rows(self):
        self.put(PROOF, "theorem prop : True := trivial\n")
        rows = {2: dict(Declaration="prop", Source=PROOF + "#L1", Kind="theorem")}
        entry = dict(name="prop", compiler_name="prop", source=PROOF + "#L1", kind="theorem",
                     row=2, axioms=[], signature="prop : True", first_line=1, last_line=1)

        def check(items):
            self.put(evidence.LOCAL_TYPES, "".join(json.dumps(i) + "\n" for i in items))
            with patch.object(evidence, "OUT", self.root):
                evidence.check_signatures(rows, {}, [], evidence.TRUSTED)

        check([entry])
        for bad in [[], [entry, entry], [dict(entry, axioms=["sorryAx"])],
                    [dict(entry, last_line=2)], [dict(entry, row=3)]]:
            with self.assertRaises(SystemExit):
                check(bad)


class TeXCoverage(Scratch):
    def setUp(self):
        super().setUp()
        counter = audit.read(audit.PAPER / "shared/preamble.tex")
        self.put("shared/preamble.tex", counter)
        self.put("main.tex", "\\input{sections/one}\n\\input{sections/two}\n"
                 "\\input{sections/appendix}\n")
        self.put("sections/appendix.tex", r"\appendix")
        self.one = (r"\section{First}" "\n"
                    r"\begin{theorem}[Main]\label{thm:one}" "\n"
                    r"\end{theorem}" "\n"
                    r"\begin{stepclaim}[Intermediate]\label{clm:left}" "\n"
                    r"\end{stepclaim}" "\n"
                    r"\begin{lemma}[Support]\label{lem:two}" "\n"
                    r"\end{lemma}")
        self.put("sections/one.tex", self.one)
        self.put("sections/two.tex", r"\section{Second}" "\n"
                 r"\begin{stepclaim}[Other]\label{clm:right}\end{stepclaim}" "\n"
                 r"\begin{corollary}[Consequence]\label{cor:one}\end{corollary}")
        change = patch.object(audit, "PAPER", self.root)
        change.start()
        self.addCleanup(change.stop)

    def test_separate_counters(self):
        self.assertEqual([(r["Number"], r["Label"], r["Line"]) for r in audit.tex_inventory()],
                         [("1.1", "thm:one", "2"), ("1.A", "clm:left", "4"),
                          ("1.2", "lem:two", "6"), ("2.A", "clm:right", "2"),
                          ("2.1", "cor:one", "3")])

    def test_missing_heading_or_label(self):
        for remove in ("[Main]", r"\label{clm:left}"):
            self.put("sections/one.tex", self.one.replace(remove, ""))
            with self.assertRaisesRegex(SystemExit, "Missing title or label"):
                list(audit.tex_inventory())

    def test_appendix_has_only_deferred_proofs(self):
        self.put("sections/appendix.tex", self.one)
        with self.assertRaisesRegex(SystemExit, "numbering in the appendix"):
            list(audit.tex_inventory())

    def test_counter_change(self):
        preamble = audit.read(self.root / "shared/preamble.tex")
        self.put("shared/preamble.tex", preamble.replace(r"\Alph{stepclaim}", r"\arabic{stepclaim}"))
        with self.assertRaisesRegex(SystemExit, "theorem counters"):
            list(audit.tex_inventory())


class Imports(Scratch):
    def test_missing(self):
        self.put(PROOF, "import TrimodularIP.Missing\n")
        with self.assertRaisesRegex(SystemExit, "Missing"):
            audit.check_imports(audit.modules())

    def test_cycle(self):
        self.put(PROOF, "import TrimodularIP.Other\n")
        self.put("TrimodularIP/Other.lean", "import TrimodularIP.Proof\n")
        with self.assertRaisesRegex(SystemExit, "cycle"):
            audit.check_imports(audit.modules())

    def test_statements_cannot_import_proofs(self):
        self.put(PROOF, "")
        for prefix in ("import", "   import", "public meta import", "import all",
                       "import Lean import", "  import Lean public import all"):
            with self.subTest(prefix=prefix):
                self.put(STMT, prefix + " TrimodularIP.Proof\n")
                with self.assertRaisesRegex(SystemExit, "TrimodularIP.Proof"):
                    audit.check_imports(audit.modules())

    def test_comments_and_allowed_direction(self):
        self.put(STMT, "/- Outer /- Inner -/\nimport TrimodularIP.Proof\n-/\n"
                       "import Lean -- import TrimodularIP.Missing\n"
                       'def label := "import TrimodularIP.Proof"\n')
        self.put(PROOF, "import TrimodularChallenges.Claim\n")
        audit.check_imports(audit.modules())

    def test_unclosed_comment(self):
        self.put(STMT, "/- Outer /- Inner -/\nimport TrimodularIP.Proof\n")
        with self.assertRaisesRegex(SystemExit, "Unclosed comment"):
            audit.check_imports(audit.modules())


class Coverage(Scratch):
    def setUp(self):
        super().setUp()
        self.put(STMT, "def Claim : Prop := True\n")
        self.put(PROOF, "import TrimodularChallenges.Claim\ntheorem claim : Claim := trivial\n")
        self.put("results.tsv", "Label\tStatement\tTheorem\tSupporting\n"
                 "thm:claim\tClaim\tclaim\t\n")
        self.rows = {"thm:claim": evidence.register()[0]}
        contracts = patch.object(evidence, "CONTRACTS", {audit.PREFIX + "claim": audit.PREFIX + "Claim"})
        contracts.start()
        self.addCleanup(contracts.stop)
        self.review("a", STMT, "Claim")
        self.review("b", PROOF, "claim")

    def review(self, batch, file, name, verdict="MATCH", label="thm:claim"):
        sha = audit.digest(self.root / file)
        self.put(f"reviews/{batch}.tsv", "File\tSHA\tName\tLabel\tVerdict\tScope\n"
                 f"{file}\t{sha}\t{audit.PREFIX}{name}\t{label}\t{verdict}\tTest\n")

    def check(self):
        files = audit.modules()
        checks = audit.reviews(files, {"thm:claim", "lem:other"})
        audit.check_coverage(self.rows, files, checks)
        return checks

    def test_public_match_precedence(self):
        self.review("c", PROOF, "claim", "HELPER")
        self.review("d", PROOF, "claim", label="lem:other")
        self.review("e", STMT, "Claim", "PARTIAL")
        checks = self.check()
        chosen = checks[PROOF, audit.PREFIX + "claim"]
        self.assertEqual(chosen["review"], "reviews/b.tsv#L2")
        self.assertCountEqual(chosen["other_reviews"], ["reviews/c.tsv#L2", "reviews/d.tsv#L2"])

    def test_both_endpoints_need_exact_match(self):
        for batch, file, name in (("a", STMT, "Claim"), ("b", PROOF, "claim")):
            for verdict, label in (("HELPER", "thm:claim"), ("PARTIAL", "thm:claim"),
                                   ("MATCH", "lem:other")):
                with self.subTest(file=file, verdict=verdict, label=label):
                    self.review(batch, file, name, verdict, label)
                    with self.assertRaisesRegex(SystemExit, "MATCH"):
                        self.check()
                    self.review(batch, file, name)

    def test_stale_hash(self):
        self.check()
        self.put(PROOF, "theorem claim : Claim := by trivial\n")
        with self.assertRaisesRegex(SystemExit, "Theorem"):
            self.check()

    def test_duplicate_owners(self):
        other = "TrimodularIP/Other.lean"
        self.put(other, "theorem claim : Claim := trivial\n")
        self.review("c", other, "claim")
        with self.assertRaisesRegex(SystemExit, "ambiguous"):
            self.check()

    def test_wrong_kind(self):
        self.put(PROOF, "def claim : Claim := trivial\n")
        self.review("b", PROOF, "claim")
        with self.assertRaisesRegex(SystemExit, "theorem"):
            self.check()

    def test_supporting_link_needs_review_and_source(self):
        self.rows["thm:claim"]["Supporting"] = "helper"
        with self.assertRaisesRegex(SystemExit, "supporting review"):
            self.check()
        other = "TrimodularIP/Helper.lean"
        self.put(other, "theorem unrelated : True := trivial\n")
        self.review("c", other, "helper", "HELPER")
        with self.assertRaisesRegex(SystemExit, "missing link"):
            self.check()
        self.put(other, "theorem helper : True := trivial\n")
        self.review("c", other, "helper", "HELPER")
        self.check()


class Comparator(Scratch):
    scopes = (
        ("challenge-trimodular.json", {}, "Main", 1),
        ("challenge-headlines.json", {"all_three": True}, "All", 3),
        ("challenge-results.json", {"all_results": True}, "All", 72),
    )

    def test_published_configs(self):
        for file, flags, solution, count in self.scopes:
            with self.subTest(file=file):
                text = (ROOT / file).read_text(encoding="utf-8")
                self.put(file, text)
                self.assertEqual(json.loads(text), {
                    "challenge_module": "TrimodularExpected",
                    "solution_module": "TrimodularIP." + solution,
                    "theorem_names": list(evidence.CONTRACTS)[:count],
                    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                })
                self.assertEqual(evidence.comparison_config(**flags), file)

    def test_tampering(self):
        for file, flags, _, _ in self.scopes:
            original = json.loads((ROOT / file).read_text(encoding="utf-8"))
            for field, value in (("challenge_module", "Other"), ("solution_module", "Other"),
                                 ("theorem_names", original["theorem_names"][:-1]),
                                 ("permitted_axioms", original["permitted_axioms"] + ["sorryAx"])):
                with self.subTest(file=file, field=field):
                    self.put(file, json.dumps({**original, field: value}))
                    with self.assertRaisesRegex(SystemExit, "Unexpected comparison"):
                        evidence.comparison_config(**flags)

    def test_conflicting_scopes(self):
        with self.assertRaisesRegex(SystemExit, "scope"):
            evidence.comparison_config(all_three=True, all_results=True)


if __name__ == "__main__":
    unittest.main()
