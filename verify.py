"""Verify the pinned sources, rebuild all Lean proofs and check their axioms."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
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
SRC = ROOT/"lean"
LOGS = ROOT/"logs"
CHECKS = ROOT/"checks"
sys.dont_write_bytecode = True
sys.path.insert(0, str(SRC))
import companions  # noqa: E402

TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REDUCTIONS = 22  # leading modules of modules.txt that hold the separate analytical reductions
MAIN = ["optimization", "round_upper", "round_attained", "round_loss", "gain_upper", "gain_attained",
        "gain_loss", "centers_upper", "centers_attained", "product_rounds",
        "contact_all", "smooth_curved", "swing", "near_optima", "limit_law", "diffuse_law",
        "diffuse_exists", "front_mild", "front_value", "final_width", "best_test"]


class BadCheck(Exception):
    pass


def require(ok, message):
    if not ok:
        raise BadCheck(message)


def read(p):
    return p.read_text(encoding="utf8")


def copied(name):
    return re.match(r"(Access|Pursuit)\w+\.lean$", name) is not None


def integrity(root=ROOT):
    known = set()
    for row in read(root/"SHA256SUMS").splitlines():
        digest, name = row.split("  ", 1)
        p = root/name
        require(name not in known and ".." not in Path(name).parts and not Path(name).is_absolute(),
                "bad manifest entry "+name)
        require(p.is_file() and not p.is_symlink() and
                hashlib.sha256(p.read_bytes()).hexdigest() == digest, "checksum "+name)
        known.add(name)
    require({"README.md", "SCOPE.md", "verify.py", "REPRODUCE.md"} <= known, "incomplete manifest")
    for d in ["lean", "checks", "logs"]:
        for p in (root/d).iterdir():
            if p.is_file() and p.name != ".DS_Store" and not copied(p.name):
                require(p.relative_to(root).as_posix() in known, "unlisted input "+p.name)
    return len(known)


def inventory(src=SRC):
    order = read(src/"modules.txt").split()
    require(len(order) == len(set(order)) and
            set(order) == {p.stem for p in src.glob("*.lean") if not copied(p.name)}, "module inventory")
    for i, name in enumerate(order):
        require(re.fullmatch("Round[A-Za-z]+", name), "module path")
        s = read(src/(name+".lean"))
        require(not re.search(r"\b(sorry|axiom|admit|unsafe|native_decide)\b", s), "proof source "+name)
        for imp in re.findall(r"^import (\S+)$", s, re.M):
            require(imp in order[:i] or (imp+".").startswith("Mathlib.") or copied(imp+".lean"),
                    "unknown or later import "+imp)
    # every reduction is displayed and explained in the guide
    guide = read(ROOT/"SCOPE.md")
    first = [(name, read(src/(name+".lean"))) for name in order[:REDUCTIONS]]
    proofs = ["GaussianRounds."+n for _, s in first for n in re.findall(r"^theorem (\w+)", s, re.M)]
    definitions = ["GaussianRounds."+n for _, s in first
                   for n in re.findall(r"^(?:def|inductive) (\w+)", s, re.M)]
    shown = read(CHECKS/"Statements.lean")
    require(re.findall(r"^#check (\S+)$", shown, re.M) == proofs, "theorem list")
    require(re.findall(r"^#print (\S+)", shown, re.M) == definitions, "definition list")
    main = read(CHECKS/"Main.lean")
    for name in MAIN:
        require("#check @GaussianRounds."+name in main, "main result "+name)
    for name in proofs+definitions+MAIN:
        require("`"+name.split(".")[-1]+"`" in guide, "guide reference "+name)
    return order


def reports(log):
    """Axiom reports of the modules, all with allowed axioms only."""
    found = set()
    for line in log.splitlines():
        if line.startswith("Checking "):
            continue
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                             line)
        require(match, "unexpected output "+line[:200])
        require(not match[2] or set(match[2].split(", ")) <= ALLOWED, "axioms for "+match[1])
        found.add(match[1])
    for name in MAIN:
        require("GaussianRounds."+name in found, "missing report for "+name)
    return len(found)


def inspected(text, order):
    lines = text.splitlines()
    seen = [row.split()[1] for row in lines[:-1]]
    require(len(set(seen)) == len(seen) and {n for n in seen if n.startswith("Round")} == set(order),
            "module report")
    total = sum(int(row.split()[2]) for row in lines[:-1])
    proofs = sum(int(row.split()[3]) for row in lines[:-1])
    require(lines[-1] == "PASS %d modules, %d entries, %d theorem entries, axioms %s" %
            (len(seen), total, proofs, "#[propext, Classical.choice, Quot.sound]"), "declaration counts")
    return lines[-1]


def pins(src=SRC):
    require(read(src/"lean-toolchain").strip() == TOOLCHAIN, "Lean pin")
    lock = json.loads(read(src/"lake-manifest.json"))["packages"]
    versions = {p["name"]: p["rev"] for p in lock}
    require(len(versions) == len(lock) == 9 and versions.get("mathlib") == MATHLIB
            and all(re.fullmatch("[0-9a-f]{40}", rev) for rev in versions.values())
            and 'rev = "'+MATHLIB+'"' in read(src/"lakefile.toml"), "dependency pins")
    return versions


def output(cmd, cwd, env):
    return subprocess.check_output(cmd, cwd=str(cwd), env=env, universal_newlines=True).strip()


def prepare(env, versions):
    path = env.get("MATHLIB_PACKAGES")
    if path:
        packages = Path(path).resolve()
    else:
        packages = SRC/".lake"/"packages"
        subprocess.check_call(["lake", "+"+TOOLCHAIN, "--keep-toolchain", "exe", "cache", "get"],
                              cwd=str(SRC), env=env)
        require(pins() == versions, "Lake changed the locked revisions")
        integrity()
    version = output(["lean", "+"+TOOLCHAIN, "--version"], SRC, env)
    require("version 4.33.1," in version, "wrong compiler")
    print(version, flush=True)
    libs = []
    for name, rev in sorted(versions.items()):
        repo = packages/name
        lib = repo/".lake"/"build"/"lib"/"lean"
        require(output(["git", "rev-parse", "HEAD"], repo, env) == rev, "wrong "+name)
        print(name, rev, flush=True)
        if lib.is_dir():
            libs.append(str(lib))
    require((packages/"mathlib/.lake/build/lib/lean/Mathlib").is_dir(), "Mathlib cache missing")
    return libs


def fetch(env, scratch):
    """Clean checkouts of the two companion repositories at the pinned commits."""
    local = env.get("COMPANIONS")
    repos = []
    for _, url, pin, _ in companions.PINS:
        name = url.split("/")[-1][:-4]
        repo = scratch/name
        subprocess.check_call(["git", "clone", "--quiet", "--no-checkout",
                               str(Path(local).resolve()/name) if local else url, str(repo)], env=env)
        subprocess.check_call(["git", "-C", str(repo), "checkout", "--quiet", "--detach", pin], env=env)
        print(name, pin, flush=True)
        repos.append(repo)
    return repos


def lean(path, env, obj=None):
    command = ["lean", "+"+TOOLCHAIN, "-DwarningAsError=true"]
    if obj is not None:
        command += ["-o", str(obj)]
    p = subprocess.run(command+[path.name], cwd=str(path.parent), env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
    if p.returncode:
        raise BadCheck(path.name+" failed\n"+p.stdout)
    return p.stdout


def build(src, obj, env, jobs):
    """Compile every module of a flat source directory after its imports."""
    text = {p.stem: read(p) for p in src.glob("*.lean")}
    needs = {k: {m for m in re.findall(r"^import (\S+)$", s, re.M) if m in text} for k, s in text.items()}
    logs, running = {}, {}
    with ThreadPoolExecutor(jobs) as pool:
        while len(logs) < len(text):
            for k in sorted(set(text)-set(logs)-set(running.values())):
                if len(running) < jobs and needs[k] <= set(logs):
                    running[pool.submit(lean, src/(k+".lean"), env, obj/(k+".olean"))] = k
            require(running, "circular imports")
            for job in wait(running, return_when=FIRST_COMPLETED)[0]:
                k = running.pop(job)
                logs[k] = job.result()
                print("Checked", k, flush=True)
    return logs


def self_test(env, scratch, order, direct, inspection):
    """Faulty inputs must be rejected."""
    count = []

    def rejects(label, fun, expected):
        try:
            fun()
        except BadCheck as err:
            require(expected in str(err), label+" unexpected failure "+str(err)[:250])
            print("Rejected", label, flush=True)
            count.append(label)
        else:
            raise BadCheck("accepted "+label)
    p = scratch/"mutant"
    p.mkdir()
    for sub in ["lean", "checks", "logs"]:
        shutil.copytree(str(ROOT/sub), str(p/sub), ignore=shutil.ignore_patterns(
            ".lake", "__pycache__", "Access*", "Pursuit*"))
    for path in ROOT.iterdir():
        if path.is_file():
            shutil.copy2(str(path), str(p/path.name))
    integrity(p)
    f = p/"lean"/"RoundBase.lean"
    f.write_bytes(f.read_bytes()+b"\n")
    rejects("source change", lambda: integrity(p), "checksum lean/RoundBase.lean")
    f = p/"lean"/"lake-manifest.json"
    f.write_text(read(f).replace(MATHLIB, "0"*40))
    rejects("dependency drift", lambda: pins(p/"lean"), "dependency pins")
    gone = re.sub(r"^'GaussianRounds.round_loss'[^\n]+\n", "", direct, flags=re.M)
    rejects("missing axiom report", lambda: reports(gone), "missing report")
    rejects("unexpected axiom", lambda: reports(direct.replace("propext", "sorryAx", 1)), "axioms for")
    rejects("missing module", lambda: inspected(inspection.replace("MODULE RoundBase", "MODULE RoundGone", 1),
                                                order), "module report")
    # Separate, temporary Lean fixtures. The inspector must catch even unused project axioms.
    fixture = scratch/"fixture"
    fixture.mkdir()
    bad = fixture/"RoundFault.lean"
    for label, body, needle in [("placeholder", "theorem incomplete : True := by sorry", "sorry"),
                                ("wrong proof", "theorem broken : False := True.intro", "mismatch")]:
        bad.write_text(body+"\n")
        rejects(label, lambda: lean(bad, env), needle)
    bad.write_text("axiom unproved : True\n")
    lean(bad, env, fixture/"RoundFault.olean")
    check = fixture/"Inspect.lean"
    inspector = read(CHECKS/"Inspect.lean")
    check.write_text("import RoundFault\nimport Lean\n"+inspector[inspector.index("import Std."):])
    local = dict(env, LEAN_PATH=str(fixture)+os.pathsep+env["LEAN_PATH"])
    rejects("unused axiom", lambda: lean(check, local), "Project axiom")
    print("All", len(count), "negative tests passed.", flush=True)


def run(args):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    for name in ["PYTHONOPTIMIZE", "LEAN_PATH", "LEAN_SRC_PATH"]:
        env.pop(name, None)
    if not args.record:
        print("Files verified", integrity(), flush=True)
    versions = pins()
    order = inventory()
    if not args.record:
        direct, inspection, types = (read(LOGS/(k+".log")) for k in ("lean", "inspection", "statements"))
        named, summary = reports(direct), inspected(inspection, order)
    if args.audit:
        print("Saved evidence only. No Lean run.")
        return
    libs = prepare(env, versions)
    with tempfile.TemporaryDirectory(prefix="rounds-") as tmp:
        scratch = Path(tmp)
        src, obj = scratch/"source", scratch/"objects"
        src.mkdir()
        obj.mkdir()
        env["LEAN_PATH"] = os.pathsep.join([str(obj)]+libs)
        groups = companions.copy(fetch(env, scratch), src)
        for name in order:
            shutil.copy2(str(SRC/(name+".lean")), str(src/(name+".lean")))
        if not args.record:
            self_test(env, scratch, order, direct, inspection)
        logs = build(src, obj, env, args.jobs)
        log = "".join("Checking "+k+"\n"+logs[k] for k in
                      [k for group in groups.values() for k in group]+order)
        new = lean(CHECKS/"Inspect.lean", env)
        shown = lean(CHECKS/"Main.lean", env)+lean(CHECKS/"Statements.lean", env)
        if args.record:
            for name, body in [("lean", log), ("inspection", new), ("statements", shown)]:
                (LOGS/(name+".log")).write_text(body, encoding="utf8")
            print(reports(log), "axiom reports.", inspected(new, order))
            return
        require(reports(log) == named and log == direct and inspected(new, order) == summary and
                new == inspection, "fresh proof reports differ")
        require(shown.split() == types.split(), "statement display differs")
        print(summary, flush=True)
        print(named, "axiom reports, all with allowed axioms only.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="check only saved evidence")
    parser.add_argument("--record", action="store_true", help="rebuild and overwrite the saved logs")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="modules built at once")
    try:
        run(parser.parse_args())
    except (BadCheck, ValueError, OSError, subprocess.CalledProcessError, KeyError, IndexError) as error:
        sys.exit("FAIL "+str(error))
