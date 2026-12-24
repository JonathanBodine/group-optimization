"""Create a separate copy for checking Paper II with smaller kernel decisions.

Run after papers.py. The source tree and its dependency remain untouched.
This does not use native_decide, modify a public statement, or trust an
external solver. The Lean kernel still verifies every finite check.
"""

import argparse
import hashlib
from pathlib import Path
import re
import shutil
import tempfile

import papers

SOURCE = "1c76dabdc0ff651096f0d4795f57d2a4360b509b9b0d030bb8f2c3ec49b0b551"
RESULT = "0704a4cd0e634845f11cd115427ea61a69a991f0df73ac72004a15305006fd3c"
MODULE = Path("GroupOptimization/Matroid/SeymourDecomp.lean")
TREE = "2e25da637ad8ad5c3f48a0c2f766eab496687de6"


def partition(data):
    """Split the original decidable tables without changing their inputs."""
    if hashlib.sha256(data).hexdigest() != SOURCE:
        raise ValueError("SeymourDecomp.lean does not match the pinned source")
    s = data.decode("utf-8")

    def split(name, args, cases, step):
        nonlocal s
        k = s.index('private theorem ' + name + ' ' + args + ' :')
        i = s.rindex('\n\n', 0, k) + 2
        match = re.match(r'(private theorem \w+ .+? :)(.+? := by)\n  .*?decide(?: \+kernel)?\n', s[k:], flags=re.S)
        a = s[k:k+match.end()]
        head = a.split(' := by\n')[0]
        kind = head.split(args + ' :',1)[1]
        init = s[i:k]
        assert init and all(line.startswith('set_option ') for line in init.splitlines())
        out = []
        for j, case in enumerate(cases):
            expr = kind
            for var, value in case.items():
                expr = re.sub(r'\b'+var+r'\b',value,expr)
            out += [init + f'private theorem {name}_part{j} :{expr} := by\n  decide +kernel\n\n']
        out += [init + head + ' := by\n  ' + step + '\n']
        out += [f'  · exact {name}_part{j}\n' for j in range(len(cases))]
        s = s[:i] + ''.join(out) + s[k+match.end():]

    for name in ['records_valid','single_cover','chart_choices','triple_cover','charts_valid']:
        split(name,'(w : Fin 10)',[{'w':f'({j} : Fin 10)'} for j in range(10)],'fin_cases w')
    split('root_table','(a : Bool) (b : Fin 17)',[{'a':a,'b':f'({b} : Fin 17)'} for a in ['false','true'] for b in range(17)],'cases a <;> fin_cases b')
    split('twin_table','(a : Fin 15)',[{'a':f'({j} : Fin 15)'} for j in range(15)],'fin_cases a')
    split('terminal_table','(i : Fin 64)',[{'i':f'({j} : Fin 64)'} for j in range(64)],'fin_cases i')

    def parts(name, size, task):
        init = 'set_option maxRecDepth 32000 in\nset_option maxHeartbeats 64000000 in\n'
        out = [f"""private def {name}Idx (i j : Fin {size}) : Fin {size**2} :=
  ⟨i.val * {size} + j.val, by omega⟩

"""]
        for i in range(size):
            kind = re.sub(r'\bk\b',f'({name}Idx {i} j)',task)
            out += [init+f"""private theorem {name}P{i} : ∀ j : Fin {size}, {kind} := by
  decide +kernel

"""]
        out += [init+f"""private theorem {name} (k : Fin {size**2}) : {task} := by
  have allparts (i j : Fin {size}) : {re.sub('(?<![a-z])k(?![a-z])',f'({name}Idx i j)',task)} := by
    fin_cases i
"""]
        out += [f'    · exact {name}P{i} j\n' for i in range(size)]
        out += [f"""  let a : Fin {size} := ⟨k.val / {size}, by omega⟩
  let b : Fin {size} := ⟨k.val % {size}, by omega⟩
  have e : {name}Idx a b = k := by ext; simp only [{name}Idx,a,b]; omega
  exact e ▸ allparts a b

"""]
        return ''.join(out)

    st=s.index('  have checked : ∀ k : Fin (2^6), let w := bits (n := 6) k')
    en=s.index(' := by decide\n', st)
    assert '(splitFiveCert k.val)' in s[st:en]
    part=parts('splitFiveTables',8,s[st:en].split('), ',1)[1])
    s=s[:en]+' := splitFiveTables\n'+s[en+len(' := by decide\n'):]
    idx=s.rindex('set_option maxRecDepth ',0,s.index('private theorem five_coextension_cases'))
    s=s[:idx]+part+s[idx:]
    st=s.index('private theorem bases_certified :')
    idx=s.rindex('set_option maxRecDepth ',0,st)
    s=s[:idx]+parts('bases_certified',32,'basesCertifies k = true')+s[s.index('\n',st)+1:]

    roots = list(map(int,re.findall(r'\d+',s.split('private def terminalRoots :',1)[1].split('#[',1)[1].split(']')[0])))
    assert len(roots)==64
    pre = """private abbrev terminalContinuation (k : Fin 64) (a : Fin 23) : Prop :=
  let P := atlas4 k
  let w := terminalRoots[k.val]!
  let i := Fin.ofNat 4 (w % 4)
  let Q := P.insert a
  OutsideLine Q i → TerminalSecond Q i (terminalEntry terminalRows0 w a)

"""
    init = 'set_option maxRecDepth 32000 in\nset_option maxHeartbeats 256000000 in\n'
    i = s.index(init + 'private theorem terminal_table_part0')
    s = s[:i]+pre+s[i:]
    for k,w in enumerate(roots):
        if w >= 2**320: continue
        st=s.index(init + f'private theorem terminal_table_part{k} :')
        en=s.index('  decide +kernel\n',st)
        out = [init + f'private theorem terminalPart{k}case{j} : terminalContinuation {k} {j} := by\n  decide +kernel\n\n' for j in range(23)]
        out += [s[st:en]+'''  refine ⟨by decide +kernel,?_⟩
  rw [TerminalFirst, ite_eq_right (by decide +kernel)]
  refine ⟨by decide +kernel,?_⟩
  intro a
  fin_cases a
''']
        out += [f'  · exact terminalPart{k}case{j}\n' for j in range(23)]
        s=s[:st]+''.join(out)+s[en+len('  decide +kernel\n'):]

    output = s.encode("utf-8")
    if hashlib.sha256(output).hexdigest() != RESULT:
        raise ValueError("Unexpected case partition")
    return output


def copy_snapshot(root):
    here = papers.HERE
    project = root / "trimodular"
    project.mkdir()
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "results.tsv",
                 "challenge-trimodular.lean", "challenge-trimodular.json", "challenge-headlines.json",
                 "challenge-results.json", "challenge-results.lean",
                 "audit.py", "original.py", "papers.py", "low_memory.py",
                 "evidence.py", "STATEMENTS.md", "DIFFERENCES.md", "README.md"):
        shutil.copy2(here / name, project / name)
    for name in ("TrimodularIP", "TrimodularChallenges", "reviews", "tools", "notes"):
        shutil.copytree(here / name, project / name)
    paper = Path("manuscripts/trimodular-ip")
    for tex in (here.parent / paper).rglob("*.tex"):
        dest = root / tex.relative_to(here.parent)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(tex, dest)

    dependency = project / ".lake/papers"
    shutil.copytree(papers.PAPERS, dependency, ignore=shutil.ignore_patterns(".lake"))
    papers.check(dependency)
    target = dependency / MODULE
    target.write_bytes(partition(target.read_bytes()))
    config = dependency / "lakefile.toml"
    line = 'name = "GroupOptimization"\n'
    contents = config.read_text(encoding="utf-8")
    if contents.count(line) != 1:
        raise ValueError("Unexpected Lake library configuration")
    config.write_text(contents.replace(line, line + 'weakLeanArgs = ["-DElab.async=false", "-M10240"]\n'),
                      encoding="utf-8", newline="\n")
    if papers.snapshot(dependency)[0] != TREE:
        raise SystemExit("Unexpected file changes in low-memory snapshot")
    (project / "BUILD-VARIANT.txt").write_text(
        f"Paper II private proofs split for memory use.\n{MODULE}\n"
        f"Original SHA256 {SOURCE}\nTransformed SHA256 {RESULT}\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="only verify the input and output hashes")
    args = parser.parse_args()
    papers.check(papers.PAPERS)
    partition((papers.PAPERS / MODULE).read_bytes())
    if args.check:
        print(f"Verified Paper II pin and partition {RESULT}.")
        return
    dest = papers.HERE / ".lake/low-memory"
    if dest.exists() or dest.is_symlink():
        raise SystemExit(f"Refusing to replace an existing snapshot at {dest}")
    with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
        root = Path(temp) / "low-memory"
        root.mkdir()
        copy_snapshot(root)
        root.rename(dest)
    print(f"Created independent build in {dest / 'trimodular'}.")


if __name__ == "__main__":
    main()
