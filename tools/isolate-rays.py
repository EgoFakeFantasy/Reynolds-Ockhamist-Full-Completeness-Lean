#!/usr/bin/env python3
"""Rebuild the same ray proofs in a fresh project with the old route absent.

Run from the repository root. Optionally keep the source-only extraction
in a NEW directory using --export DIR. No Git checkout or network needed.
"""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--export",type=Path)
args=p.parse_args()
here=Path.cwd()
out=here/".lake"
out.mkdir(exist_ok=True)
# Line selections below belong to b6067361d8d23ef65a99f59334891184ba771202.
# Guard every surgically shortened or redirected file with its Git blob id.
guards={
    "Cut":"76cdcbf7ccf14bf038276188ae9719d219157907",
    "CutLabels":"78324b00b4bc7d01291c06f3e02b2f2db7d7e19d",
    "CutReceiver":"94d93df35f6f1cc64d20d73f392394d6a664402e",
    "CutZero":"9955c7bfb32d839fea9736d05c90dbc813a08715",
    "Sound":"47827d0cefa523c28f239ec17167cab6ca7b83a8",
    "NativeSource":"0b2c61c31e7fd594a61ecb524e73b9b0f4fec5d7",
    "NativeSound":"2a1aaceed2c494f7348bf1e9189a2391ab5d99a5",
    "Complete":"200a47c0d8877ece603dcdde9e4229514c9612ab",
    "Acceptance":"464eb7dd749b16bf7d420cafdeb23bcaa88e9f9b",
    "StrongCompactness":"e57528ae817a1ad0d334c933600100f0cc1a5694",
    "StrongCompleteness":"7008f6507bdff08e9462a39b166888468ee60800",
    "StrongConsequences":"3d56cedd0150aa1f236000ed6710e5fdca0f34f4",
    "AttachmentHist":"fbc7ff4d6c948a8dc9b06f85e8f17d5433a7e4ab",
    "Jumps":"84b25850e74676161849655ee75ab160d542873d",
    "Macro":"cc80cd9ff776dcef949ba4029d7c17dd4aacc74d",
    "FairSound":"12d830c86eb18f944c76f29875d17af7155899c4",
    "LimitNodes":"db4457ef207a2ec94d4a7580bcd699c01f28ccd2",
}
prefix={
    "Sound":132, "NativeSource":46, "NativeSound":68, "Complete":129,
    "Acceptance":57, "StrongCompactness":20, "StrongCompleteness":34,
    "StrongConsequences":9,
}
def read(m):
    b=(here/"Ockhamist"/(m+".lean")).read_bytes().replace(b"\r\n",b"\n")
    if m in guards:
        assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==guards[m],m
    s=b.decode()
    ll=s.splitlines(keepends=True)
    if m in prefix:
        s="".join(ll[:prefix[m]])+"\nend Ockhamist."+("Reynolds" if m=="Sound" else "Native")+"\n"
        if m=="StrongConsequences":
            s=s.replace("import Ockhamist.Regression\n","")
    elif m=="AttachmentHist":
        # Only two facts about actual histories, no System, Label or attachment.
        s="import Ockhamist.R103\n"+"".join(ll[1:4]+ll[9:18])+"\nend Ockhamist.Attachment\n"
    elif m=="Jumps":
        # Choice of a node representative only, no countable-jumps lemma.
        s="".join(ll[:4]+ll[22:30])+"\nend Ockhamist.Canonical\n"
    elif m=="Macro":
        # CyclicNode and four order facts only. No Macro, Event or address.
        s="".join(ll[:8]+ll[27:34])+"\nend Ockhamist.Construction\n"
    elif m=="Cut":
        s="".join(ll[:80])+"\nend Anchors\nend Ockhamist.Cut\n"
    elif m=="CutLabels":
        # Only the two anchor choices and their exact trace ranges.
        s=ll[0]+"\n"+"".join(ll[64:121])
    elif m in {"CutReceiver","CutZero"}:
        s="".join(ll[:34 if m=="CutReceiver" else 61])+"\nend Ockhamist.Construction\n"
    elif m=="LimitNodes":
        s=s.replace("import Ockhamist.ActualAddress","import Ockhamist.Jumps")
    elif m=="FairSound":
        s=s.replace("import Ockhamist.Representation","import Ockhamist.Boundary")
    return s

def build(sandbox):
    proof=sandbox/"Ockhamist"
    proof.mkdir()
    for n in ("lake-manifest.json","lakefile.toml","lean-toolchain"):
        shutil.copyfile(here/n,sandbox/n)
    sources={}
    pending=["RayChecks"]
    while pending:
        m=pending.pop()
        if m in sources:
            continue
        s=read(m)
        sources[m]=s
        pending+=re.findall(r"^import Ockhamist\.([A-Za-z0-9_]+)",s,re.M)
        (proof/(m+".lean")).write_text(s)
    skip="Attachment Address Appends Blocks ActualAddress Restart RestartHist RestartUnique Entry MacroExact Intervals Tracks Pulse Splice PhysicalJoin Transfer FiniteTrack MacroLabels Suffix Embeds Current AddressC Tour Spine Pay GlobalTrack RootTrack Graft FullTree Representation Regression".split()
    assert not (set(sources)&set(skip))
    assert set(guards)<=set(sources)
    for n in ("theorem original_strong_completeness ","theorem full_iff ",
              "theorem original_full_completeness ","theorem actual_compactness ",
              "theorem complete_of_bundled ","theorem full_complete_from_bundled ",
              "theorem macro_exhausts ","theorem disjoint_jumps_countable "):
        assert not any(n in s for s in sources.values()),n
    for m,s in sources.items():
        if m=="CompactRays" or m.startswith("Ray"):
            assert s==(here/"Ockhamist"/(m+".lean")).read_text(),m
    (sandbox/"Ockhamist.lean").write_text("import Ockhamist.RayChecks\n")
    audit=(here/"Audit.lean").read_text().splitlines()
    lines=[s for s in audit if s.startswith(("#print axioms Ockhamist.","#check Ockhamist.")) and
           (".Rays." in s or s.endswith(("_simplified",".source_from_premises",".bare_sound",".bundled_complete",".finite_test")))]
    names=[s.split()[-1] for s in lines if s.startswith("#print axioms")]
    assert len(set(names))==len(names) and len(names)>=53
    rows=[a for a in lines if a.startswith("#print axioms")]
    checks=[a for a in lines if a.startswith("#check ")]
    (sandbox/"Audit.lean").write_text("import Ockhamist\n"+"\n".join(rows)+
        "\nset_option pp.universes true\n"+"\n".join(checks)+"\n")
    manifest=[f"{m}\t{len(s.splitlines())}\t{hashlib.sha256(s.encode()).hexdigest()}"
              for m,s in sorted(sources.items())]
    (out/"ray-isolated-sources.tsv").write_text("module\tlines\tsha256\n"+"\n".join(manifest)+"\n")
    if args.export:
        shutil.copytree(sandbox,args.export)
    print(f"Isolated: {len(sources)} proof modules, {sum(len(s.splitlines()) for s in sources.values())} lines plus root and audit.",flush=True)
    env=dict(os.environ)
    for key in ("LEAN_PATH","LEAN_SRC_PATH","LAKE_BUILD_DIR","LAKE_HOME_OVERRIDE"):
        env.pop(key,None)
    env.setdefault("LEAN_NUM_THREADS","1")
    def run(*cmd,record=None):
        print("+"," ".join(cmd),flush=True)
        if record is None:
            subprocess.run(cmd,check=True,cwd=sandbox,env=env)
        else:
            with (out/record).open("w") as log:
                r=subprocess.run(cmd,cwd=sandbox,env=env,stdout=log,stderr=subprocess.STDOUT)
            if r.returncode:
                print((out/record).read_text()[-4000:])
                r.check_returncode()
            return (out/record).read_text()
    run("lake","build")
    log=run("lake","env","lean","--trust=0","Audit.lean",record="ray-isolated-axioms.log")
    rows=re.findall(r"'(Ockhamist[^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert sorted(a for a,_,_ in rows)==sorted(names)
    for a,_,v in rows:
        assert not v or {s.strip() for s in v.split(",")}<={"Classical.choice","propext","Quot.sound"},a
    run("lake","env","leanchecker","--fresh","-v","Ockhamist")
    replay=run("lake","env","leanchecker","-v","Ockhamist",record="ray-isolated-replay.log")
    modules=set(re.findall(r"^replaying (Ockhamist(?:\.[A-Za-z0-9_]+)*)$",replay,re.M))
    expected={"Ockhamist"}|{"Ockhamist."+m for m in sources}
    assert modules==expected,modules^expected
    print(f"PASS: isolated source rebuild; {len(names)} axiom checks; {len(modules)} replayed project modules, also fresh kernel replay.")

with tempfile.TemporaryDirectory(prefix="replay-rays-") as work:
    build(Path(work))
