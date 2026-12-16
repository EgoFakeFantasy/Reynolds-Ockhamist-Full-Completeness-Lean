#!/usr/bin/env python3
"""Collect project term dependency closures, not just imports."""
from pathlib import Path
import re
import sys

base=Path(".lake")
src=Path("Ockhamist")
if len(sys.argv)==2:
    base=Path(sys.argv[1])
roots, info = [], {}
for row in (base/"ray-declarations.tsv").read_text().splitlines():
    a=row.split("\t")
    if a[0]=="ROOT":
        roots.append(a[1])
    else:
        mod,kind,n,*deps=a
        assert n not in info
        assert kind not in ("axiom","opaque")
        info[n]=mod,kind,set(deps)
def closure(n):
    seen=set()
    stack=[n]
    while stack:
        d=stack.pop()
        if d not in seen:
            seen.add(d)
            stack.extend(info[d][2])
    return seen
def modfile(m):
    return Path(m.replace(".","/")+".lean")
def mods(names):
    return {info[n][0] for n in names}
def count(ns):
    ms=mods(ns)
    th=sum(info[n][1]=="theorem" for n in ns)
    return [len(ns),th,len(ms),sum(len(modfile(m).read_text().splitlines()) for m in ms)]
def imports(m):
    return {"Ockhamist."+x for x in re.findall(r"^import Ockhamist\.([A-Za-z0-9_]+)",modfile(m).read_text(),re.M)}
def iclosure(m):
    seen=set()
    stack=[m]
    while stack:
        d=stack.pop()
        if d not in seen:
            seen.add(d)
            stack.extend(imports(d))
    return seen
def n(s):
    return "Ockhamist."+s
def put(name,lines):
    (base/name).write_text("\n".join(lines)+"\n")
rows=["root\tconstants\ttheorem_constants\tmodules\twhole_file_lines\timport_modules\timport_lines"]
byroot={}
for name in roots:
    c=closure(name)
    byroot[name]=c
    mi=iclosure(info[name][0])
    assert mods(c)<=mi
    rows.append("\t".join(map(str,[name,*count(c),len(mi),sum(len(modfile(m).read_text().splitlines()) for m in mi)])))
put("ray-closures.tsv",rows)
put("ray-modules.tsv",["root\tmodule\tconstants\ttheorems"]+
    ["\t".join(map(str,[name,m,*count({d for d in ns if info[d][0]==m})[:2]]))
     for name,ns in byroot.items() for m in sorted(mods(ns))])
for s in rows:
    print(s)
old="Attachment Address Appends Blocks ActualAddress Restart RestartHist RestartUnique Entry MacroExact Intervals Tracks Pulse Splice PhysicalJoin Transfer FiniteTrack MacroLabels Suffix Embeds Current AddressC Tour Spine Pay GlobalTrack RootTrack Graft FullTree Representation".split()
banned={n(s) for s in old}
legacy={n(s) for s in ["Construction.full_representation","Native.original_strong_completeness",
    "Native.original_full_completeness","Native.actual_compactness","Native.full_iff",
    "Native.local_consequence_compactness","Native.consistent_iff_actually_satisfiable",
    "Native.complete_of_bundled","Native.source","Native.sequence","Native.full_iff_of_bundled",
    "Native.local_sound","Native.saturated_source_of_full_factors",
    "Reynolds.full_iff_from_bundled","Reynolds.full_complete_from_bundled"]}
for name,ns in byroot.items():
    if ".Rays." in name or name.endswith("_simplified") or name.endswith(".source_from_premises"):
        assert not (legacy&ns), (name,legacy&ns)
        assert not (banned&mods(ns)), (name,banned&mods(ns))
        assert all(d==n("Canonical.representative_node") or d==n("Canonical.representative")
                   or d.startswith(n("Canonical.representative._proof_"))
                   for d in ns if info[d][0]==n("Jumps"))
        assert all(d in {n("Attachment.hist_eq_of_sub"),n("Attachment.hist_nonempty")}
                   for d in ns if info[d][0]==n("AttachmentHist"))
        assert all(d in {n("Construction."+s) for s in ["CyclicNode","le_refl","le_trans","lt_le","le_lt"]}
                   for d in ns if info[d][0]==n("Macro"))
strong=byroot[n("Native.strong_completeness_simplified")]
assert {n(s) for s in ["Rays.full_representation","Rays.Stage.extend_once","Rays.Stage.sweep","Rays.Stage.trace_maximal",
    "Rays.exact_union","Rays.Stage.full_extension","Native.bundled_complete","Native.sound",
    "Native.source_from_premises","Construction.zero_from_original"]}<=strong
for a,b in [("Construction.full_representation","Rays.full_representation"),
            ("Native.original_strong_completeness","Native.strong_completeness_simplified")]:
    x,y=byroot[n(a)],byroot[n(b)]
    print(f"{a} -> {b}: shared {len(x & y)}; old-only {len(x-y)}; new-only {len(y-x)}")
    print("Old-only modules:", " ".join(sorted(m.split(".")[-1] for m in mods(x)-mods(y))))
    print("New-only modules:", " ".join(sorted(m.split(".")[-1] for m in mods(y)-mods(x))))
print("PASS: actual terms use the checked shared inputs, no old assembly or completeness theorem.")
