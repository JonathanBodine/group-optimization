"""Generate a self-contained, offline view of a checked trimodular replay report."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "GroupOptimization.TrimodularIP."


def tsv(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def manuscript(inputs):
    """Index the embedded sections by the same paths and line numbers as the audit."""
    sections, labels = {}, {}
    for path in sorted(inputs):
        if not path.startswith("../manuscripts/trimodular-ip/sections/") or not path.endswith(".tex"):
            continue
        data = (ROOT / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != inputs[path]:
            raise ValueError(f"Manuscript changed at {path}")
        sections[path] = data.decode("utf-8").splitlines()
        for i, line in enumerate(sections[path], 1):
            for label in re.findall(r"\\label\{([^}]+)\}", line):
                if label in labels:
                    raise ValueError(f"Duplicate manuscript label {label}")
                labels[label] = f"{path}#L{i}"
    return sections, labels


def excerpt(row, path, lines):
    """Read just the numbered environment, excluding the subsequent proof."""
    text = "\n".join(lines[int(row["Line"]) - 1:])
    kind = "{" + row["Kind"] + "}"
    statement, end, _ = text.partition(r"\end" + kind)
    if (not statement.startswith(r"\begin" + kind) or not end or
            r"\label{" + row["Label"] + "}" not in statement.splitlines()[0]):
        raise ValueError(f"Unexpected environment at {path}:{row['Line']}")
    return statement + end


def attach_signatures(report, declarations, files):
    """Resolve every numbered review row, including private and standalone declarations."""
    seen = set()
    with (report / "Signatures.jsonl").open(encoding="utf-8") as stream:
        for (i, d), line in zip(declarations.items(), stream, strict=True):
            s = json.loads(line)
            if (s["row"], s["name"], s["source"], s["kind"]) != (i, d["name"], d["src"], d["kind"]):
                raise ValueError(f"Signature mismatch at declaration row {i}")
            path, header = d["src"].rsplit("#L", 1)
            first, last = s["first_line"], s["last_line"]
            if not (type(first) is int and type(last) is int and
                    1 <= first <= int(header) <= last <= len(files[path])):
                raise ValueError(f"Invalid Lean source range at {d['src']}")
            raw, signature, axioms = s["compiler_name"], s["signature"], s["axioms"]
            if not (isinstance(raw, str) and raw.strip() and raw not in seen and
                    isinstance(signature, str) and signature.strip() and isinstance(axioms, list) and
                    all(isinstance(a, str) and a.strip() for a in axioms)):
                raise ValueError(f"Invalid compiler record at declaration row {i}")
            seen.add(raw)
            d.update(compiler_name=raw, signature=signature, axioms=axioms, span=[first, last])


def collect(report):
    """Keep TSV row IDs, since private declarations can share a user-facing name."""
    replay = json.loads((report / "Replay.json").read_text(encoding="utf-8"))
    sections, labels = manuscript(replay["inputs_sha256"])
    files = {}
    reviews = {}
    for path in (ROOT / "reviews").glob("*.tsv"):
        if path.stem != "inventory":
            for i, r in enumerate(tsv(path), 2):
                reviews[f"reviews/{path.name}#L{i}"] = r

    declarations = {}
    locations = {}
    for i, row in enumerate(tsv(report / "Declarations.tsv"), 2):
        name, src = row["Declaration"], row["Source"]
        path, line = src.rsplit("#L", 1)
        if path not in files:
            files[path] = (ROOT / path).read_text(encoding="utf-8").splitlines()
        if not 1 <= int(line) <= len(files[path]):
            raise ValueError(f"Missing source line at {src}")
        refs = []
        for ref in [row["Review"], *row["OtherReviews"].split()]:
            r = reviews[ref]
            if (r["Name"], r["File"]) != (name, src.split("#")[0]):
                raise ValueError(f"Review mismatch at {ref}")
            if r["Label"] not in labels:
                raise ValueError(f"Missing manuscript label at {ref}")
            refs.append(dict(ref=ref, label=r["Label"], verdict=r["Verdict"], scope=r["Scope"]))
        declarations[i] = dict(name=name, src=src, kind=row["Kind"], main=row["InMainProof"],
                               refs=refs, uses=list(map(int, row["UsesRows"].split())), by=[], maps=[])
        if (name, src) in locations:
            raise ValueError(f"Duplicate declaration {name} at {src}")
        locations[name, src] = i
    attach_signatures(report, declarations, files)
    if {d["name"] for d in declarations.values() if d["src"].startswith("challenge-trimodular.lean#L")} != {
            "challengeTrimodular", "challengeTrimodular_eq"}:
        raise ValueError("Missing or unexpected standalone challenge declarations")
    for i, d in declarations.items():
        for j in d["uses"]:
            declarations[j]["by"].append(i)

    endpoints = {}
    for e in json.loads((report / "Endpoints.json").read_text(encoding="utf-8")):
        src = e["module"].replace(".", "/") + ".lean#L" + str(e["line"])
        i = locations.get((e["name"], src))
        if i is None or e["name"] in endpoints:
            raise ValueError(f"Missing or repeated endpoint {e['name']} at {src}")
        d = declarations[i]
        if (d["compiler_name"] != e["name"] or d["span"] != [e["first_line"], e["last_line"]] or
                any(d[key] != e[key] for key in ("kind", "signature", "axioms")) or
                (d["main"] == "yes") != e["in_main_proof"]):
            raise ValueError(f"Endpoint differs from compiled signature at {src}")
        endpoints[e["name"]] = i

    register = {r["Label"]: r for r in tsv(ROOT / "results.tsv")}
    results = {}
    for r in tsv(ROOT / "reviews/inventory.tsv"):
        label = r["Label"]
        entry = register[label]
        names = [entry["Statement"], entry["Theorem"], *entry["Supporting"].split()]
        ids = [endpoints[PREFIX + n] for n in names]
        contract = replay["proof_graph"]["contracts"][PREFIX + entry["Theorem"]]
        if contract["statement"] != PREFIX + entry["Statement"] or ids[0] not in declarations[ids[1]]["uses"]:
            raise ValueError(f"Wrong proof for {label}")
        path = f"../manuscripts/trimodular-ip/sections/{r['Section']}.tex"
        paper = labels[label]
        if paper != f"{path}#L{r['Line']}":
            raise ValueError(f"Manuscript location mismatch for {label}")
        kind = "Claim" if r["Kind"] == "stepclaim" else r["Kind"].capitalize()
        results[label] = dict(number=r["Number"], title=r["Title"].replace("$", ""),
                              tex=excerpt(r, path, sections[path]),
                              statement_count=contract["statement_closure"],
                              proof_count=contract["proof_closure"],
                              kind=kind, scope=entry["Scope"], paper=paper, ids=ids, related=[])
        for i in ids:
            declarations[i]["maps"].append(label)
    if set(endpoints.values()) != {i for i, d in declarations.items() if d["maps"]}:
        raise ValueError("Endpoint inventory differs from mapped results")
    for i, d in declarations.items():
        for label in {ref["label"] for ref in d["refs"]}:
            if label in results and label not in d["maps"]:
                results[label]["related"].append(i)
    return dict(results=results, declarations=declarations, files=files, sections=sections, labels=labels,
                variant=replay["papers"]["variant"])


PAGE = r"""<!doctype html>
<html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'">
<title>Trimodular IP · Proof explorer</title>
<style>
*{box-sizing:border-box}
body{margin:0;color:#20323c;background:#fff;font:16px/1.55 system-ui,sans-serif}
body{display:grid;grid-template-columns:minmax(17rem,29%) minmax(0,1fr)}
aside,main{height:100vh;overflow:auto;padding:clamp(1rem,3vw,3rem)}
aside{background:#eff5f4;display:flex;flex-direction:column;padding:1.25rem}
main{max-width:75rem;overflow-wrap:anywhere}
h1{font:600 1.9rem/1.2 Georgia,serif;margin:.55rem 0 1rem}
h2{font-size:1rem;margin:1.6rem 0 .6rem}
a{color:#065b73;text-underline-offset:.16em}
a:hover{color:#963e18}
:focus-visible{outline:3px solid #bc5200;outline-offset:-2px}
p{max-width:78ch}
small,.muted{color:#465e6a;font-size:.88rem}
input,select,button{font:inherit;padding:.55rem;border:1px solid #708886;border-radius:.3rem;width:100%;margin:.35rem 0}
nav{overflow:auto;margin-top:.5rem}
nav a,.list a{display:block;padding:.5rem .65rem;border-bottom:1px solid #d4e1e1;overflow-wrap:anywhere}
nav a{text-decoration:none}
nav a:hover,.list a:hover{background:#fff5e3}
nav a[aria-current]{background:#075e59;color:white}
code,pre,.list a{font: .93rem/1.55 ui-monospace,Consolas,monospace}
pre{background:#f1f5f8;border-left:3px solid #397676;padding:1rem;white-space:pre-wrap;overflow-wrap:anywhere}
details{margin-top:.75rem}
summary{cursor:pointer;color:#065b73;font-weight:600;padding:.35rem 0}
details pre{max-height:55vh;overflow:auto;margin:.35rem 0}
.lean{position:relative;padding:.5rem 0;white-space:pre;overflow-wrap:normal}
.lean span{display:block;width:max-content;min-width:100%;padding-right:1rem}
.lean span::before{content:attr(data-line);display:inline-block;width:4em;text-align:right;
  color:#465e6a;padding-right:1em;user-select:none}
.lean .target{background:#ffebae;box-shadow:inset 4px 0 #bc5200}
.columns{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:1rem}
.list{max-height:42vh;overflow:auto;background:#f6f9fa}
#count{margin:.3rem 0}
@media(max-width:760px){
body,.columns{display:block}aside,main{height:auto}nav{max-height:24vh}main{padding-bottom:3rem}
}
</style>
<aside>
<strong>Trimodular IP · Proof explorer</strong>
<small id="variant"></small>
<select id="mode" aria-label="Browse"><option>Results</option><option>Declarations</option></select>
<label for="query">Search by number, label, name, type or review</label>
<input type="search" id="query" placeholder="3.1, lem:distance, trimodular…" autocomplete="off">
<small id="count" role="status"></small>
<a href="#view" id="jump">Skip to details</a>
<nav id="matches" aria-label="Search results"></nav>
</aside>
<main id="view" tabindex="-1"><noscript>Enable JavaScript to navigate the embedded report.</noscript></main>
<script type="application/json" id="data">__DATA__</script>
<script>
"use strict";
const $ = id => document.getElementById(id);
const {results:R, declarations:D, base, files, sections, labels, variant} = JSON.parse($("data").textContent);
$("variant").textContent="Paper I and II build · "+variant;
const view = $("view"), mode = $("mode"), query = $("query"), nav = $("matches");
function el(tag,text,cls){
  const node=document.createElement(tag);
  if(text!==undefined) node.textContent=text;
  if(cls) node.className=cls;
  return node;
}
function link(text,href){
  const node=el("a",text);
  node.href=href;
  return node;
}
const short = name => name.replace(/^GroupOptimization\.TrimodularIP\./,"");
const title = r => r.kind+" "+r.number+" · "+r.title;
const resultLink = key => link(Object.hasOwn(R,key) ? title(R[key]) : key,"#"+key);
const source = path => link(path,base+path);
const active = () => location.hash.slice(1) || Object.keys(R)[0];
const challenge = Object.keys(D).filter(i=>D[i].src.startsWith("challenge-trimodular.lean#L"));
// Share each signature and review between the result and declaration indexes.
const textById = Object.fromEntries(Object.entries(D).map(([i,d])=>[i,
  [d.name,d.compiler_name,d.signature,...d.axioms,...d.refs.flatMap(r=>[r.verdict,r.scope])]
    .join(" ").toLowerCase()]));
const index = [
  Object.entries(R).map(([id,r])=>[id,title(r),[[id,title(r),r.scope].join(" ").toLowerCase(),
    ...r.ids.concat(r.related).map(i=>textById[i])]]),
  Object.entries(D).map(([id,d])=>[id,short(d.name),
    [textById[id],[d.src,...d.refs.flatMap(r=>[r.label,R[r.label]?.number]),
      ...d.maps.flatMap(k=>[k,R[k].number])].join(" ").toLowerCase()]])
];
function search(){
  const terms=query.value.toLowerCase().match(/\S+/g) || [];
  const rows=index[mode.selectedIndex].filter(row=>terms.every(t=>row[2].some(s=>s.includes(t))));
  $("count").textContent=rows.length+" matches";
  nav.replaceChildren();
  const selected=active();
  let n=0;
  function more(){
    for(const [id,text] of rows.slice(n,n+150)){
      const a=link(text,"#"+id);
      if(id===selected) a.setAttribute("aria-current","page");
      nav.append(a);
    }
    n+=150;
    if(n<rows.length){
      const next=el("button","Show more");
      next.onclick=()=>{const i=nav.children.length-1;next.remove();more();nav.children[i].focus()};
      nav.append(next);
    }
  }
  more();
}
function group(parent,label,ids){
  parent.append(el("h2",label+" · "+ids.length));
  if(!ids.length){parent.append(el("small","None"));return}
  const list=el("div",undefined,"list");
  for(const i of ids) list.append(link(short(D[i].name),"#"+i));
  parent.append(list);
}
function disclosure(label,body){
  const box=el("details");
  body.tabIndex=0;
  body.setAttribute("aria-label",label);
  box.append(el("summary",label),body);
  return box;
}
function sourceContext(src,lines,label){
  const [path,line]=src.split("#L");
  const code=el("pre",undefined,"lean");
  const box=disclosure(label+" · line "+line,code);
  box.ontoggle=()=>{
    if(!box.open || code.children.length) return;
    lines[path].forEach((text,i)=>{
      const row=el("span",text || " ",i+1===Number(line)?"target":"");
      row.setAttribute("data-line",i+1);
      code.append(row);
    });
    code.scrollTop=Math.max(0,code.children[line-1].offsetTop-48);
  };
  return box;
}
function declarationSource(d){
  const [start,stop]=d.span;
  const lines=files[d.src.split("#")[0]].slice(start-1,stop);
  const range=start===stop ? "line "+start : "lines "+start+"–"+stop;
  return disclosure("Lean source · "+range,el("pre",lines.join("\n")));
}
function reading(i,text,count,expanded){
  const d=D[i];
  const heading=el("h2",text+" · ");
  heading.append(link(short(d.name),"#"+i));
  const block=declarationSource(d);
  block.open=expanded;
  view.append(heading,el("small",count.toLocaleString("en")+" declarations including transitive dependencies"),block);
}
function showResult(id,r){
  view.append(el("code",id),el("h1",title(r)),el("p",r.scope),source(r.paper));
  view.append(el("p","The excerpt may rely on standing assumptions introduced earlier in the section.","muted"));
  view.append(disclosure("Manuscript statement · TeX",el("pre",r.tex)));
  view.append(sourceContext(r.paper,sections,"Full section · TeX"));
  reading(r.ids[0],"Statement",r.statement_count,true);
  reading(r.ids[1],"Proof",r.proof_count,false);
  if(id==="thm:main") group(view,"Standalone challenge and equality proof",challenge);
  if(r.ids.length>2) group(view,"Supporting Lean declarations",r.ids.slice(2));
  view.append(el("p","Select a Lean name for its signature, reviews and dependencies. Use the Declarations menu to find auxiliary results.","muted"));
  const related=id==="thm:main" ? r.related.filter(i=>!challenge.includes(String(i))) : r.related;
  if(related.length) group(view,"Other declarations reviewed under this label",related);
}
function showLabel(id){
  const box=sourceContext(labels[id],sections,"Full section · TeX");
  view.append(el("h1",id),source(labels[id]),box);
  box.open=true;
  const related=Object.keys(D).filter(i=>D[i].refs.some(r=>r.label===id));
  if(related.length) group(view,"Declarations reviewed under this label",related);
}
function showDeclaration(d){
  view.append(el("small",d.kind+" · In the main proof: "+d.main),el("h1",short(d.name)),source(d.src));
  if(d.compiler_name!==d.name) view.append(el("h2","Compiler name"),el("code",d.compiler_name));
  view.append(el("h2","Lean signature"),el("pre",d.signature),
    el("small","Transitive axioms · "+(d.axioms.join(", ") || "none")));
  view.append(declarationSource(d),sourceContext(d.src,files,"Full Lean file"));
  if(d===D[R["thm:main"].ids[1]]) group(view,"Standalone challenge and equality proof",challenge);
  if(d.maps.length){
    view.append(el("h2","Mapped results"));
    for(const label of d.maps) view.append(resultLink(label),el("br"));
  }
  for(const r of d.refs){
    view.append(el("h2","Statement review · "+r.verdict),resultLink(r.label),el("p",r.scope),source(r.ref));
  }
  const columns=el("div",undefined,"columns");
  const left=el("section"),right=el("section");
  group(left,"Uses",d.uses); group(right,"Used by",d.by);
  columns.append(left,right);
  view.append(columns,el("p","Each link stops at the first reviewed local declaration along a type or proof dependency. Imported constants are omitted. Reviews assess statement scope separately from kernel replay.","muted"));
}
function render(){
  const id=active();
  view.replaceChildren();
  if(Object.hasOwn(R,id)) showResult(id,R[id]);
  else if(Object.hasOwn(D,id)) showDeclaration(D[id]);
  else if(Object.hasOwn(labels,id)) showLabel(id);
  else view.append(el("h1","Unknown entry"),resultLink(Object.keys(R)[0]));
  view.scrollTop=0;
  for(const a of nav.querySelectorAll("a")){
    if(a.hash==="#"+id) a.setAttribute("aria-current","page");
    else a.removeAttribute("aria-current");
  }
}
mode.onchange=search;
$("jump").onclick=e=>{e.preventDefault();view.focus()};
query.oninput=search;
query.onkeydown=e=>{if(e.key==="Enter") nav.querySelector("a")?.click()};
window.onhashchange=()=>{render();view.focus()};
search();render();
</script></html>
"""


def generate(data, output):
    relative = os.path.relpath(ROOT, output.parent).replace(os.sep, "/")
    payload = json.dumps(dict(data, base=quote(relative) + "/"), ensure_ascii=False,
                         separators=(",", ":")).replace("<", "\\u003c")
    output.write_text(PAGE.replace("__DATA__", payload), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-o", "--output", type=Path, default=ROOT / ".lake/explorer.html")
    output = parser.parse_args().output.resolve()
    if output.suffix.lower() != ".html":
        parser.error("Choose an .html file")
    check = subprocess.run([sys.executable, "-B", "audit.py", "--check-report"], cwd=ROOT)
    if check.returncode:
        raise SystemExit("Report check failed. No explorer generated.")
    generate(collect(ROOT / "verification"), output)
    print(output)


if __name__ == "__main__":
    main()
