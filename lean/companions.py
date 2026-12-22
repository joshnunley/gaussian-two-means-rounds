"""Copy the Lean modules of the two companion papers that this library uses.

usage: companions.py ACCESS_REPO PURSUIT_REPO [OUTPUT]

The arguments are checkouts of projection-access and gaussian-projection-pursuit at the pinned
commits. Both use short module names, and some of them agree. Each module is therefore copied with a
prefix, `Access` or `Pursuit`, and only its import lines change. Modules are copied only if needed."""
import re
import subprocess
import sys
from pathlib import Path

# prefix, repository, commit, modules used
PINS = [
    ("Access", "https://github.com/joshnunley/projection-access.git",
     "62ff5efbccf22b3aff92fd3fb469df61edd6f552", ["Theorems"]),
    ("Pursuit", "https://github.com/joshnunley/gaussian-projection-pursuit.git",
     "c9299b2e7d611606fd75382835920386bde7cd6a", ["Costform", "UpperBound"]),
]


def closure(src, roots):
    seen, todo = {}, list(roots)
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        text = (src/(name+".lean")).read_text(encoding="utf8")
        seen[name] = text
        todo += [m for m in re.findall(r"^import (\S+)$", text, re.M) if (src/(m+".lean")).exists()]
    return seen


def copy(repos, out):
    """Copy the needed modules and return their new names, grouped by prefix."""
    names = {}
    for (prefix, _, pin, roots), repo in zip(PINS, repos):
        def git(*args):
            return subprocess.check_output(["git", "-C", str(repo)]+list(args), universal_newlines=True)
        head = git("rev-parse", "HEAD").strip()
        if head != pin or git("status", "--porcelain", "--", "lean"):
            raise ValueError("%s must be a clean checkout of %s, found %s" % (repo, pin, head))
        found = closure(Path(repo)/"lean", roots)
        for name, text in found.items():
            text = re.sub(r"^import (\S+)$",
                          lambda m: "import "+(prefix if m[1] in found else "")+m[1], text, flags=re.M)
            (Path(out)/(prefix+name+".lean")).write_text(text, encoding="utf8")
        names[prefix] = sorted(prefix+name for name in found)
    return names


if __name__ == "__main__":
    for prefix, group in copy(sys.argv[1:3], sys.argv[3] if len(sys.argv) > 3 else
                              Path(__file__).resolve().parent).items():
        print(prefix, len(group), "modules")
