"""Verify the pinned source tree and rebuild the analytical proof fragments."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "lean"
LOGS = ROOT / "logs"
CHECKS = ROOT / "checks"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SUMMARY = "PASS 22 modules, 140 entries, 140 distinct names, 136 theorem entries"


class BadCheck(Exception):
    pass


def require(ok, message):
    if not ok:
        raise BadCheck(message)


def read(p):
    return p.read_text(encoding="utf8")


def integrity(root=ROOT):
    known = set()
    for row in read(root/"SHA256SUMS").splitlines():
        digest, name = row.split("  ", 1)
        p = root / name
        require(name not in known and ".." not in Path(name).parts and not Path(name).is_absolute(),
                "bad manifest entry " + name)
        require(p.is_file() and not p.is_symlink() and
                hashlib.sha256(p.read_bytes()).hexdigest()==digest, "checksum " + name)
        known.add(name)
    require({"README.md","SCOPE.md","verify.py","REPRODUCE.md"} <= known,
            "incomplete manifest")
    for d in ["lean","checks","logs"]:
        for p in (root/d).iterdir():
            if p.is_file() and p.name != ".DS_Store":
                require(p.relative_to(root).as_posix() in known,"unlisted input "+p.name)
    return len(known)


def inventory(src=SRC):
    order = read(src/"modules.txt").splitlines()
    require(len(order)==len(set(order))==22 and set(order)=={p.stem for p in src.glob("*.lean")},
            "module inventory")
    targets = {}
    for name in order:
        require(re.fullmatch("Round[A-Za-z]+",name),"module path")
        s = read(src/(name+".lean"))
        require(not re.search(r"\b(sorry|axiom|admit|unsafe|native_decide)\b",s),"proof source")
        for imp in re.findall(r"^import (\S+)$",s,re.M):
            require(imp in targets or imp.startswith("Mathlib."),"unknown or later import "+imp)
        targets[name] = re.findall(r"^#print axioms (\S+)$",s,re.M)
    proofs = [p for group in targets.values() for p in group]
    statements = read(CHECKS/"Statements.lean")
    require(len(set(proofs))==len(proofs)==98 and
            re.findall(r"^#check (\S+)$",statements,re.M)==proofs,"theorem list")
    definitions = ["GaussianRounds."+n for name in order for n in
                   re.findall(r"^(?:def|inductive) (\w+)",read(src/(name+".lean")),re.M)]
    require(len(set(definitions))==len(definitions)==4 and
            re.findall(r"^#print (\S+)",statements,re.M)==definitions,"definition list")
    for name in order:
        named = ["GaussianRounds."+n for n in
                 re.findall(r"^theorem (\w+)",read(src/(name+".lean")),re.M)]
        require(named==targets[name],"missing named result "+name)
    for name in proofs+definitions:
        require("`"+name.split(".")[-1]+"`" in read(ROOT/"SCOPE.md"),"guide reference "+name)
    return targets


def audit(targets, log, inspected):
    lines = iter(log.splitlines())
    for module, names in targets.items():
        require(next(lines,"")=="Checking "+module, "log sequence")
        for name in names:
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",next(lines,""))
            require(match and match[1]==name and set(match[2].split(", ")) <= ALLOWED,
                    "axioms for "+name)
    require(next(lines,None) is None, "trailing output")
    entries = {}
    modules = {}
    for line in inspected.splitlines()[:-1]:
        if line.startswith("MODULE "):
            _,module,n = line.split()
            require(module in targets and module not in modules, "module report")
            modules[module] = int(n)
        else:
            head, deps = line.split(" |",1)
            check,module,kind,name = head.split()
            require(check=="CHECK" and name not in entries and module in modules and
                    kind in {"proof","other"} and set(deps.split())<=ALLOWED, "inspection "+name)
            entries[name]=(module,kind)
            modules[module] -= 1
    require(set(modules)==set(targets) and not any(modules.values()),"incomplete inspection")
    require(len(entries)==140 and sum(k=="proof" for _,k in entries.values())==136
            and inspected.splitlines()[-1]==SUMMARY,"declaration counts")
    for module,names in targets.items():
        for name in names:
            require(entries.get(name)==(module,"proof"), "missing theorem "+name)


def pins(src=SRC):
    require(read(src / "lean-toolchain").strip() == TOOLCHAIN, "Lean pin")
    lock = json.loads(read(src / "lake-manifest.json"))["packages"]
    versions = {p["name"]:p["rev"] for p in lock}
    require(len(versions) == len(lock) == 9 and versions.get("mathlib") == MATHLIB
            and all(re.fullmatch("[0-9a-f]{40}", rev) for rev in versions.values())
            and 'rev = "' + MATHLIB + '"' in read(src / "lakefile.toml"), "dependency pins")
    return versions


def output(cmd, cwd, env):
    return subprocess.check_output(cmd, cwd=str(cwd), env=env,
                                   universal_newlines=True).strip()


def prepare(env, versions):
    path = env.get("MATHLIB_PACKAGES")
    if path:
        packages = Path(path).resolve()
    else:
        packages = SRC / ".lake" / "packages"
        subprocess.check_call(["lake", "+" + TOOLCHAIN, "--keep-toolchain", "exe",
                               "cache", "get"], cwd=str(SRC), env=env)
        require(pins() == versions, "Lake changed the locked revisions")
        integrity()
    version = output(["lean", "+" + TOOLCHAIN, "--version"], SRC, env)
    require("version 4.33.1," in version, "wrong compiler")
    print(version, flush=True)
    libs = []
    for name, rev in sorted(versions.items()):
        repo = packages / name
        lib = repo / ".lake" / "build" / "lib" / "lean"
        require(output(["git", "rev-parse", "HEAD"], repo, env) == rev, "wrong " + name)
        print(name, rev, flush=True)
        if lib.is_dir():
            libs.append(str(lib))
    require((packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir(), "Mathlib cache missing")
    return libs

def lean(path, env, obj=None):
    command = ["lean", "+" + TOOLCHAIN, "-DwarningAsError=true"]
    if obj is not None:
        command += ["-o", str(obj)]
    p = subprocess.run(command + [path.name], cwd=str(path.parent), env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
    if p.returncode:
        raise BadCheck(path.name + " failed\n" + p.stdout)
    return p.stdout


def self_test(env, scratch, targets, direct, inspection):
    def rejects(label, fun, expected):
        try:
            fun()
        except BadCheck as err:
            require(expected in str(err),label+" unexpected failure "+str(err)[:250])
            print("Rejected",label,flush=True)
        else:
            raise BadCheck("accepted "+label)
    p = scratch/"mutant"
    p.mkdir()
    for sub in ["lean","checks","logs"]:
        shutil.copytree(ROOT/sub,p/sub,ignore=shutil.ignore_patterns(".lake","__pycache__"))
    for path in ROOT.iterdir():
        if path.is_file():
            shutil.copy2(path,p/path.name)
    integrity(p)
    f = p/"lean"/"RoundBase.lean"
    f.write_bytes(f.read_bytes()+b"\n")
    rejects("source change",lambda:integrity(p),"checksum lean/RoundBase.lean")
    f = p/"lean"/"lake-manifest.json"
    f.write_text(read(f).replace(MATHLIB,"0"*40))
    rejects("dependency drift",lambda:pins(p/"lean"),"dependency pins")
    rejects("missing axiom report",lambda:audit(targets,re.sub(r"^\x27[^\n]+\n","",direct,count=1,flags=re.M),inspection),"axioms for")
    rejects("unexpected axiom",lambda:audit(targets,direct.replace("propext","sorryAx",1),inspection),
            "axioms for")
    rejects("missing module",lambda:audit(targets,direct,inspection.replace("MODULE RoundBase",
              "MODULE Gone",1)),"module report")
    # Separate, temporary Lean fixtures. The inspector must catch even unused project axioms.
    fixture = scratch/"fixture"
    fixture.mkdir()
    bad = fixture/"Fault.lean"
    for label,body,needle in [("placeholder","theorem incomplete : True := by sorry","sorry"),
                              ("wrong proof","theorem broken : False := True.intro","mismatch")]:
        bad.write_text(body+"\n")
        rejects(label,lambda:lean(bad,env),needle)
    bad.write_text("axiom unproved : True\n")
    lean(bad,env,fixture/"Fault.olean")
    check = fixture/"Inspect.lean"
    inspector = read(CHECKS/"Inspect.lean")
    check.write_text("import Fault\nimport Lean.Elab.Command\nimport Lean.Util.CollectAxioms\nopen Lean\n"+
                     inspector[inspector.index("set_option"):inspector.index("  let wanted")]+
                     "  let wanted : Std.HashSet Name := Std.HashSet.ofList ["+chr(96)+"Fault]\n"+
                     inspector[inspector.index("  let allowed"):].replace("22","1"))
    local = dict(env,LEAN_PATH=str(fixture)+os.pathsep+env["LEAN_PATH"])
    rejects("unused axiom",lambda:lean(check,local),"Project axiom")
    print("All 8 negative tests passed.",flush=True)


def run(args):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE",None)
    env.pop("LEAN_PATH",None)
    env.pop("LEAN_SRC_PATH",None)
    print("Files verified",integrity(),flush=True)
    versions = pins()
    targets = inventory()
    direct, inspection, types = (read(LOGS/(k+".log")) for k in ("lean","inspection","statements"))
    audit(targets,direct,inspection)
    if args.audit:
        print("Saved evidence only. No Lean run.")
        return
    libs = prepare(env,versions)
    with tempfile.TemporaryDirectory(prefix="rounds-") as tmp:
        scratch = Path(tmp)
        obj = scratch/"objects"
        obj.mkdir()
        env["LEAN_PATH"] = os.pathsep.join([str(obj)]+libs)
        self_test(env,scratch,targets,direct,inspection)
        log = ""
        for name in targets:
            print("Checking",name,flush=True)
            log += "Checking "+name+"\n"+lean(SRC/(name+".lean"),env,obj/(name+".olean"))
        new = lean(CHECKS/"Inspect.lean",env)
        audit(targets,log,new)
        require(log==direct and new==inspection, "fresh proof reports differ")
        require(lean(CHECKS/"Statements.lean",env).split()==types.split(), "statement display differs")
        print(SUMMARY,flush=True)
        print("98 theorem types and axiom reports, 4 definition displays.",flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit",action="store_true",help="check only saved evidence")
    try:
        run(parser.parse_args())
    except (BadCheck,ValueError,OSError,subprocess.CalledProcessError,KeyError) as error:
        sys.exit("FAIL "+str(error))
