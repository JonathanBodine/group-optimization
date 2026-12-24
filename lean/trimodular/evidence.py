"""Small, reproducible evidence files produced only after a successful strict replay."""

from collections import Counter, deque
import csv
import hashlib
import io
import json
from pathlib import Path
import subprocess

import low_memory
import papers

ROOT = papers.HERE
OUT = ROOT / "verification"
MAIN = "GroupOptimization.TrimodularIP.trimodular"
NAMESPACE = MAIN.rsplit(".", 1)[0] + "."
HEADLINES = {
    NAMESPACE + name: NAMESPACE + name[0].upper() + name[1:]
    for name in ("trimodular", "representingCongruence", "chargedRayWeight")
}
INDEX = "Declarations.tsv"
SIGNATURES = "Endpoints.json"
LOCAL_TYPES = "Signatures.jsonl"
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = "Replay.json"


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def sources():
    """The mathematical sources and audit inputs, independent of build products."""
    paths = [*ROOT.glob("*.py"), *ROOT.glob("*.lean"),
             ROOT / "results.tsv", ROOT / "STATEMENTS.md", ROOT / "lean-toolchain",
             ROOT / "lake-manifest.json", ROOT / "lakefile.toml", *ROOT.glob("challenge-*.json"),
             *(ROOT / "reviews").glob("*.tsv"), *(ROOT / "tools").glob("*.lean"),
             *(ROOT / "tools").glob("*.py")]
    for tree in ("TrimodularChallenges", "TrimodularIP"):
        paths.extend((ROOT / tree).rglob("*.lean"))
    result = {p.relative_to(ROOT).as_posix(): sha(p) for p in paths}
    for p in (ROOT.parent / "manuscripts/trimodular-ip").rglob("*.tex"):
        result["../" + p.relative_to(ROOT.parent).as_posix()] = sha(p)
    return result


def require(test, message):
    if not test:
        raise SystemExit(message)


def register():
    """A separate named statement and its solution for every TeX result."""
    with (ROOT / "results.tsv").open(encoding="utf-8-sig", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    for r in rows:
        pair = [r["Statement"], r["Theorem"]]
        names = [*pair, *r["Supporting"].split()]
        require(all(n and n.split() == [n] for n in pair) and len(set(names)) == len(names),
                f"Missing or repeated endpoint for {r['Label']}")
        r["Endpoints"] = " ".join(names)
    return rows


def contracts():
    rows = register()
    pairs = {NAMESPACE + r["Theorem"]: NAMESPACE + r["Statement"] for r in rows}
    require(len({r["Label"] for r in rows}) == len(pairs) == len(set(pairs.values()))
            == len(rows) == 72, "Expected 72 distinct statement and theorem pairs")
    require(list(pairs.items())[:3] == list(HEADLINES.items()), "Unexpected headline statements")
    return pairs


CONTRACTS = contracts()


def comparison_config(all_three=False, all_results=False):
    """Check both the selected theorem list and the permitted axioms before use."""
    require(not (all_three and all_results), "Choose one comparison scope")
    target = ("challenge-results.json" if all_results else
              "challenge-headlines.json" if all_three else "challenge-trimodular.json")
    actual = json.loads((ROOT / target).read_text(encoding="utf-8"))
    require(actual == {
        "challenge_module": "TrimodularExpected",
        "solution_module": "TrimodularIP.All" if all_three or all_results else "TrimodularIP.Main",
        "theorem_names": list(CONTRACTS) if all_results else list(HEADLINES) if all_three else [MAIN],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }, f"Unexpected comparison target or axiom policy in {target}")
    return target


def text(obj):
    return subprocess.check_output(obj, cwd=ROOT, encoding="utf-8").strip()


def release():
    tree, count = papers.snapshot(papers.PAPERS)
    require(tree in {papers.TREE, low_memory.TREE}, f"Unexpected Paper I and II tree {tree}")
    path = papers.PAPERS / low_memory.MODULE
    return {"commit": papers.REV, "pinned_tree": papers.TREE, "verified_tree": tree,
            "files": count, "variant": "original" if tree == papers.TREE else "low-memory",
            "seymour_sha256": sha(path)}


def pins():
    """Check the selected package commits and detect local edits to tracked files."""
    deps = {}
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for pkg in manifest["packages"]:
        if pkg["type"] == "path":
            require(pkg["dir"] == ".lake/papers" and pkg["name"] == "groupOptimization",
                    "Unexpected path dependency")
            continue
        name = pkg["name"]
        dest = ROOT / ".lake/packages" / name
        require((dest / ".git").exists(), f"Cannot check revision for {name}")
        command = ["git", "--no-optional-locks", "-C", str(dest)]
        rev = text([*command, "rev-parse", "HEAD"])
        require(rev == pkg["rev"], f"Wrong dependency commit for {name}")
        require(not text([*command, "status", "--porcelain", "--untracked-files=no"]),
                f"Tracked files in {name} changed")
        deps[name] = rev
    return deps


def verify_inputs(inputs):
    current = sources()
    changed = [p for p in current.keys() | inputs.keys() if current.get(p) != inputs.get(p)]
    require(not changed, f"{len(changed)} changed audit inputs, including {sorted(changed)[:5]}")


def closure(edges, roots):
    seen = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(edges[name])
    return seen


def reviewed_edges(edges, local, found, main, advertised, endpoints):
    """Contract paths through compiler-generated local declarations.

    A link stops at the first reviewed source declaration on each path.
    Imported constants are leaves for this projection. The full replay
    graph, including imports, is checked independently above.
    """
    names = {raw for _, _, raw in found.values() if raw in edges}
    standalone = {"challengeTrimodular", "challengeTrimodular_eq"}
    require(names - local.keys() == standalone, "Missing or unexpected standalone declaration")
    scope = local.keys() | standalone | {"challengeAccepted"}
    for src, deps in edges.items():
        if src not in scope:
            require(not any(v in scope for v in deps), f"Back edge into this project from {src}")
    result = {}
    for src in names:
        todo = list(edges[src])
        seen = {src}
        targets = set()
        while todo:
            v = todo.pop()
            if v not in scope or v in seen:
                continue
            seen.add(v)
            if v in names:
                targets.add(v)
            else:
                todo.extend(edges[v])
        result[src] = targets
    require(closure(result, [MAIN]) == main & names, "Wrong projected main dependencies")
    require(closure(result, endpoints) == advertised & names, "Wrong projected dependencies")
    return result


def graph(audit, endpoints, found, lines):
    """Summarize the complete replay graph and the subgraph used by Theorem 1.1."""
    modules, edges = {}, {}
    for name, module, needed in lines(audit / "Dependencies.jsonl"):
        require(name not in edges, f"Duplicate graph node {name}")
        modules[name] = module
        edges[name] = needed
    require(all(d in edges for ds in edges.values() for d in ds), "Incomplete proof graph")
    local = {name: kind for name, _, kind, owner in lines(audit / "Declarations.jsonl") if not owner}
    runtime = {name: owner for name, _, _, owner in lines(audit / "Declarations.jsonl") if owner}
    copies = list(lines(audit / "Declarations.jsonl.repeats"))
    require(local.keys() <= edges.keys(), "Missing local declarations from full replay")
    require(not runtime.keys() & edges.keys(), "Runtime declarations in proof graph")
    for (path, name), (_, kind, raw) in found.items():
        if path.startswith(("TrimodularIP/", "TrimodularChallenges/")):
            require(local.get(raw) == kind and modules[raw].replace(".", "/") + ".lean" == path,
                    f"Reviewed declaration {name} differs from the replay inventory")
    advertised = closure(edges, endpoints)
    main = closure(edges, [MAIN])
    accepted = closure(edges, ["challengeAccepted"])
    require({MAIN, "challengeTrimodular"} <= accepted, "Missing solution in challenge proof")
    eq_name = "challengeTrimodular_eq"
    equality = closure(edges, [eq_name])
    require({n for n in edges if modules[n] == "TrimodularStandalone"} ==
            {"challengeTrimodular", eq_name} and
            {"challengeTrimodular", CONTRACTS[MAIN]} <= set(edges[eq_name]) and
            all(not modules[n].startswith("TrimodularIP.") for n in equality),
            "Standalone equality differs from the public contract")
    contracts = {}
    for theorem, prop in CONTRACTS.items():
        require(theorem in endpoints and prop in endpoints and prop in edges[theorem],
                f"Missing theorem or proposition for {theorem}")
        statement = closure(edges, [prop])
        require(not any(modules[n].startswith("TrimodularIP.") for n in statement),
                f"Statement depends on the solution library for {theorem}")
        contracts[theorem] = {"statement": prop, "statement_closure": len(statement),
                              "proof_closure": len(closure(edges, [theorem]))}
    uses = reviewed_edges(edges, local, found, main, advertised, endpoints)
    return {
        "contracts": contracts,
        "dependencies_sha256": sha(audit / "Dependencies.jsonl"),
        "reviewed_edges": sum(len(ds) for ds in uses.values()),
        "challenge_proof_closure": len(accepted),
        "challenge_equality_closure": len(equality),
        "challenge_statement_closure": len(closure(edges, ["challengeTrimodular"])),
        "replayed": len(edges),
        "mapped_closure": len(advertised),
        "local_logical": len(local),
        "local_theorems": sum(kind == "theorem" for kind in local.values()),
        "runtime_copies_excluded": len(runtime),
        "repeated_occurrences": len(copies),
        "different_bodies": sum(row[3] for row in copies),
        "main_closure": len(main),
        "main_local": len(main & local.keys()),
        "main_by_module_root": dict(Counter(modules[n].split(".")[0] for n in main)),
    }, main, uses, axiom_dependencies(edges, (raw for _, _, raw in found.values()), TRUSTED)


def source_types(audit, found, table, lines):
    """Match the signatures in Lean's environment to the reviewed source and the register."""
    by_name = {raw: (path, name, line, kind)
               for (path, name), (line, kind, raw) in found.items()}
    require(len(by_name) == len(found), "Repeated compiler name in source inventory")
    sizes = {p: len((ROOT / p).read_text(encoding="utf-8").splitlines())
             for p in {path for path, _ in found}}
    result = {}
    for raw, name, mod, line, kind, first, last, text in lines(audit / "SourceTypes.jsonl"):
        if raw not in by_name:
            continue  # projections and other compiler-generated declarations
        path = ("challenge-trimodular.lean" if mod == "TrimodularStandalone"
                else mod.replace(".", "/") + ".lean")
        require(raw not in result and by_name[raw] == (path, name, line, kind),
                f"Incorrect signature name, location or kind for {raw}")
        require(1 <= first <= line <= last <= sizes[path] and text.strip(),
                f"Invalid source span or empty type for {raw}")
        if raw in table:
            item = table[raw]
            require((item["signature"], item["first_line"], item["last_line"]) ==
                    (text, first, last), f"Signature differs from endpoint record for {raw}")
        result[raw] = dict(compiler_name=raw, name=name, kind=kind, source=f"{path}#L{line}",
                           signature=text, first_line=first, last_line=last)
    require(result.keys() == by_name.keys(),
            f"Missing compiler signatures: {sorted(by_name.keys() - result.keys())[:5]}")
    print(f"Matched all {len(result)} reviewed signatures to compiled declarations.")
    return result


def axiom_dependencies(edges, roots, trusted):
    """Propagate each foundational axiom through its reverse dependency graph.

    The kernel replay has already rejected every other axiom. Avoid assuming
    a topological order, as an inductive and its constructors can form a cycle.
    """
    users = {n: [] for n in edges}
    for n, deps in edges.items():
        for d in deps:
            users[d].append(n)
    result = {n: [] for n in roots}
    require(result.keys() <= edges.keys(), "Missing reviewed declaration in proof graph")
    for ax in sorted(trusted & edges.keys()):
        for n in closure(users, [ax]):
            if n in result:
                result[n].append(ax)
    return result


def reviewed_headers(found):
    return sorted(found.items(), key=lambda item: (item[0][0], item[1][0], item[0][1]))


def signature_index(found, types, axioms, table):
    """One compact record per TSV line in the same order, including both challenge entries."""
    out = io.StringIO()
    for i, (_, (_, _, raw)) in enumerate(reviewed_headers(found), start=2):
        if raw in table:
            require(axioms[raw] == table[raw]["axioms"],
                    f"Graph and Lean disagree on transitive axioms for {raw}")
        row = dict(row=i, **types[raw], axioms=axioms[raw])
        out.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    return out.getvalue()


def check_signatures(rows, positions, table, trusted):
    """Check the archived alignment with every reviewed source and all endpoints."""
    seen = set()
    sizes = {}
    mapped = {positions[item["name"]]: item for item in table}
    with (OUT / LOCAL_TYPES).open(encoding="utf-8") as stream:
        for i, line in enumerate(stream, start=2):
            item = json.loads(line)
            raw = item["compiler_name"]
            require(i in rows and i == item["row"] and raw and raw not in seen and
                    item["name"] == rows[i]["Declaration"] and item["source"] == rows[i]["Source"] and
                    item["kind"] == rows[i]["Kind"], f"Signature and review differ at row {i}")
            seen.add(raw)
            path, pos = item["source"].rsplit("#L", 1)
            if path not in sizes:
                sizes[path] = len((ROOT / path).read_text(encoding="utf-8").splitlines())
            require(1 <= item["first_line"] <= int(pos) <= item["last_line"] <= sizes[path] and
                    item["signature"].strip() and item["axioms"] == sorted(set(item["axioms"])) and
                    set(item["axioms"]) <= trusted, f"Invalid source or axioms at row {i}")
            if i in mapped:
                require(raw == mapped[i]["name"] and
                        all(item[key] == mapped[i][key] for key in
                            ("kind", "first_line", "last_line", "signature", "axioms")),
                        f"Endpoint and reviewed type differ at row {i}")
    require(len(seen) == len(rows), "Incomplete source signature archive")


def index(found, checks, main, uses):
    stream = io.StringIO()
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(("Source", "Kind", "Declaration", "PaperLabel", "Verdict", "Review",
                     "OtherReviews", "UsesRows", "InMainProof"))
    ordered = reviewed_headers(found)
    rows = {raw: i for i, (_, (_, _, raw)) in enumerate(ordered, start=2)}
    require(len(rows) == len(found), "Repeated internal name in declaration index")
    for (path, name), (line, kind, raw) in ordered:
        r = checks[path, name]
        links = sorted(rows[d] for d in uses.get(raw, ()))
        writer.writerow((f"{path}#L{line}", kind, name, r["Label"], r["Verdict"], r["review"],
                         " ".join(r["other_reviews"]), " ".join(map(str, links)),
                         "yes" if raw in main else "no"))
    return stream.getvalue()


def save(name, content):
    (OUT / name).write_text(content, encoding="utf-8", newline="\n")


def render(obj):
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def record(*, audit, inputs, dependency, packages, found, checks, table, rows, module_count,
           lines, types):
    counts, main, uses, axioms = graph(audit, table.keys(), found, lines)
    verify_inputs(inputs)
    require(dependency == release(), "Paper I or II changed during verification")
    require(packages == pins(), "Dependency changed during verification")
    names = list(table)
    require(names == sorted(names) and MAIN in table, "Unexpected endpoint order or missing solution")
    output = [{"in_main_proof": n in main, **table[n]} for n in names]
    OUT.mkdir(exist_ok=True)
    signatures = signature_index(found, types, axioms, table)
    save(SIGNATURES, render(output))
    save(LOCAL_TYPES, signatures)
    save(INDEX, index(found, checks, main, uses))
    report = {
        "command": "python3 audit.py --strict --replay --write-report",
        "lean": text(["lake", "env", "lean", "--version"]),
        "papers": dependency,
        "packages": packages,
        "main": MAIN,
        "main_axioms": table[MAIN]["axioms"],
        "results": len(rows),
        "modules_excluding_umbrella": module_count,
        "endpoints": len(table),
        "reviewed_entries_including_challenge": len(found),
        "review_rows": sum(1 + len(row["other_reviews"]) for row in checks.values()),
        "reviewed_in_main": sum(raw in main for _, _, raw in found.values()),
        "reviewed_by_kind": dict(Counter(kind for _, kind, _ in found.values())),
        "proof_graph": counts,
        "outputs_sha256": {n: sha(OUT / n) for n in [INDEX, SIGNATURES, LOCAL_TYPES]},
        "inputs_sha256": inputs,
    }
    save(REPORT, render(report))
    print(f"Saved {dependency['variant']} verification evidence in {OUT}")


def check(names, checks, result_count, module_count, trusted):
    """Check the archived evidence offline, without invoking Lean."""
    path = OUT / REPORT
    require(path.is_file(), f"No replay report at {path}")
    report = json.loads(path.read_text(encoding="utf-8"))
    verify_inputs(report["inputs_sha256"])
    require(report["outputs_sha256"] == {n: sha(OUT / n) for n in [INDEX, SIGNATURES, LOCAL_TYPES]},
            "Archived output differs from its recorded fingerprint")
    require(report["main"] == MAIN and report["results"] == result_count and
            report["endpoints"] == len(names) and
            report["modules_excluding_umbrella"] == module_count,
            "Archived targets or counts differ from the current register")

    version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    require(report["lean"].startswith(f"Lean (version {version},"), "Unexpected Lean version")
    deps = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    require(report["packages"] == {p["name"]: p["rev"] for p in deps if p["type"] == "git"},
            "Archived package commits differ from the Lake manifest")
    info = report["papers"]
    variants = {"original": (papers.TREE, low_memory.SOURCE),
                "low-memory": (low_memory.TREE, low_memory.RESULT)}
    require(info["commit"] == papers.REV and info["pinned_tree"] == papers.TREE and
            variants.get(info["variant"]) == (info["verified_tree"], info["seymour_sha256"]),
            "Inconsistent Paper I and II build identification")

    with (OUT / INDEX).open(encoding="utf-8", newline="") as f:
        rows = dict(enumerate(csv.DictReader(f, delimiter="\t"), start=2))
    require(report["reviewed_entries_including_challenge"] == len(checks) == len(rows) and
            report["review_rows"] == sum(1 + len(r["other_reviews"]) for r in checks.values()),
            "Review counts differ from the current statements")
    require(report["reviewed_by_kind"] == Counter(r["Kind"] for r in rows.values()),
            "Reviewed declaration counts differ from the index")
    locations, main, graph = {}, set(), {}
    for i, row in rows.items():
        key = row["Source"].split("#L")[0], row["Declaration"]
        require(key in checks and key not in locations, f"Unexpected index entry {key}")
        locations[key] = i
        r = checks[key]
        require((row["Review"], row["Verdict"], row["PaperLabel"], row["OtherReviews"].split())
                == (r["review"], r["Verdict"], r["Label"], r["other_reviews"]),
                f"Indexed review differs for {key}")
        graph[i] = set(map(int, row["UsesRows"].split()))
        require(row["InMainProof"] in {"yes", "no"}, f"Invalid inclusion flag for {key}")
        if row["InMainProof"] == "yes":
            main.add(i)
    require(all(j in rows for neighbors in graph.values() for j in neighbors),
            "Unknown index row in the dependency graph")
    counts = report["proof_graph"]
    main_roots = counts["main_by_module_root"]
    contracts = counts["contracts"]
    require({name: a["statement"] for name, a in contracts.items()} == CONTRACTS and
            all(0 < a["statement_closure"] <= a["proof_closure"] <= counts["mapped_closure"]
                for a in contracts.values()) and
            contracts[MAIN]["proof_closure"] == counts["main_closure"],
            "Unexpected statement or proof counts in the manuscript register")
    fingerprint = counts.get("dependencies_sha256", "")
    require(len(fingerprint) == 64 and all(x in "0123456789abcdef" for x in fingerprint),
            "Missing or malformed dependency graph fingerprint")
    require(counts["reviewed_edges"] == sum(len(v) for v in graph.values()) and
            counts["replayed"] >= counts["mapped_closure"] >= counts["main_closure"] and
            counts["replayed"] >= counts["local_logical"] >= counts["local_theorems"] >= 1 and
            counts["replayed"] >= counts["challenge_proof_closure"] >= counts["main_closure"] and
            counts["challenge_proof_closure"] >= counts["challenge_statement_closure"] >= 1 and
            counts["replayed"] >= counts["challenge_equality_closure"] >
            counts["challenge_statement_closure"] and
            counts["main_closure"] == sum(main_roots.values()) and
            counts["main_local"] == main_roots["TrimodularIP"] + main_roots["TrimodularChallenges"],
            "Inconsistent proof graph counts")
    table = json.loads((OUT / SIGNATURES).read_text(encoding="utf-8"))
    require([r["name"] for r in table] == names, "Archived names differ from the current register")
    positions = {row["name"]: locations[row["module"].replace(".", "/") + ".lean", row["name"]]
                 for row in table}
    check_signatures(rows, positions, table, trusted)
    standalone = "challenge-trimodular.lean"
    expansion = locations[standalone, "challengeTrimodular"]
    equality = locations[standalone, "challengeTrimodular_eq"]
    require(rows[expansion]["Kind"] == "definition" and rows[equality]["Kind"] == "theorem" and
            {expansion, positions[CONTRACTS[MAIN]]} <= graph[equality] and
            all(not rows[i]["Source"].startswith("TrimodularIP/")
                for i in closure(graph, [equality])),
            "Wrong equality or dependency in the standalone challenge")
    for proof, stmt in CONTRACTS.items():
        i, j = positions[proof], positions[stmt]
        require(j in graph[i] and rows[i]["Kind"] == "theorem" and rows[j]["Kind"] == "definition"
                and rows[i]["Source"].startswith("TrimodularIP/")
                and rows[j]["Source"].startswith("TrimodularChallenges/"),
                f"Wrong statement or module in the archived declaration graph for {proof}")
    for entry in table:
        name = entry["name"]
        file = entry["module"].replace(".", "/") + ".lean"
        require((file, name) in locations, f"Missing endpoint {name} in index")
        i = locations[file, name]
        require(rows[i]["Source"] == f"{file}#L{entry['line']}" and
                rows[i]["Kind"] == entry["kind"] and entry["in_main_proof"] == (i in main),
                f"Inconsistent signature and index for {name}")
        require(1 <= entry["first_line"] <= entry["line"] <= entry["last_line"] <=
                len((ROOT / file).read_text(encoding="utf-8").splitlines()),
                f"Invalid signature source lines for {name}")
        require(set(entry["axioms"]) <= trusted, f"Unexpected axioms in {name}")
        if name == MAIN:
            require(entry["kind"] == "theorem" and report["main_axioms"] == entry["axioms"],
                    "Main theorem or its axioms differ from the signature archive")
            require(closure(graph, [i]) == main and len(main) == report["reviewed_in_main"],
                    "Archived dependencies of the main theorem disagree")
    print(f"Archived {info['variant']} report matches inputs. No new Lean check.")


def trace(start, target):
    """Show a shortest path in the reviewed (local) declaration graph."""
    with (OUT / INDEX).open(encoding="utf-8", newline="") as f:
        rows = dict(enumerate(csv.DictReader(f, delimiter="\t"), start=2))

    def resolve(name):
        for prefix in ("", MAIN.rsplit(".", 1)[0] + "."):
            ids = [i for i, r in rows.items() if r["Declaration"] == prefix + name]
            if len(ids) == 1:
                return ids[0]
        raise SystemExit(f"No unique declaration {name}. See verification/{INDEX}.")

    source, dest = resolve(start), resolve(target)
    queue = deque([source])
    via = {source: None}
    while queue and dest not in via:
        i = queue.popleft()
        for j in map(int, rows[i]["UsesRows"].split()):
            require(j in rows, f"Invalid declaration index {j}")
            if j not in via:
                queue.append(j)
                via[j] = i
    require(dest in via, f"No local dependency path from {start} to {target}.")
    path = []
    i = dest
    while i is not None:
        path.append(i)
        i = via[i]
    length = len(path) - 1
    label = "link" if length == 1 else "links"
    print(f"{length} {label} through reviewed declarations (type and proof dependencies)")
    for i in reversed(path):
        row = rows[i]
        print(f"{row['Declaration']}\n  {row['Source']}  {row['Review']}")
