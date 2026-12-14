"""scripts/check.py's record of the Lean build, taken on a copy of the repository with one change."""

#     files                           The files of formal/ outside its build directory, `<path>:<bytes>` each.
#     sources                         The number of Lean sources, in the order the record reads them.
#     flip <path> <position> <bit>    `changed` or `same`: the record with one bit of a file flipped.
#     move <i>                        `changed` or `same`: the record with the last line of source i moved to the
#                                     start of source i + 1.
#     rename <path> <new path>        `changed` or `same`: the record with a file renamed.
#     add <path>                      `changed` or `same`: the record with an empty file added.
#
# The record is what `python3 scripts/check.py --built` writes to formal/BUILT.
# The copy is made once, in a temporary directory, and every change is undone after its record is taken.

import atexit
import glob
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
SKIP = {".git", ".lake", "out", "cache", "__pycache__", "tests", ".venv"}

COPY = tempfile.mkdtemp(prefix="leansphincs-gate-")
atexit.register(shutil.rmtree, COPY, ignore_errors=True)
for name in ("formal", "scripts", "evm"):
    shutil.copytree(os.path.join(ROOT, name), os.path.join(COPY, name), ignore=lambda _, names: SKIP & set(names))


def record():
    subprocess.run(
        [sys.executable, "-I", os.path.join("scripts", "check.py"), "--built"],
        cwd=COPY, check=True, capture_output=True,
    )  # fmt: skip
    return open(os.path.join(COPY, "formal", "BUILT")).read()


def sources():
    """The Lean sources in the order scripts/check.py reads them."""
    found = glob.glob(os.path.join(COPY, "formal", "**", "*.lean"), recursive=True)
    return sorted(path for path in found if "/.lake/" not in path)


BASE = record()
# The repository's own record may be stale: `scripts/check.py` says so there, and the changes below are
# compared with the record of the copy.
if BASE != open(os.path.join(ROOT, "formal", "BUILT")).read():
    sys.stderr.write("note: formal/BUILT is not the record of this tree; the copy's record is taken afresh\n")


def changed(change, undo):
    change()
    try:
        return "same" if record() == BASE else "changed"
    finally:
        undo()


def answer(words):
    match words:
        case ["files"]:
            out = []
            for folder, _, names in os.walk(os.path.join(COPY, "formal")):
                for name in sorted(names):
                    path = os.path.join(folder, name)
                    out.append(f"{os.path.relpath(path, COPY)}:{os.path.getsize(path)}")
            return "\t".join(sorted(out))
        case ["sources"]:
            return str(len(sources()))
        case ["flip", path, position, bit]:
            path = os.path.join(COPY, path)
            data = bytearray(open(path, "rb").read())
            other = bytearray(data)
            other[int(position)] ^= 1 << int(bit)
            return changed(lambda: open(path, "wb").write(other), lambda: open(path, "wb").write(data))
        case ["move", i]:
            first, second = sources()[int(i) : int(i) + 2]
            a, b = open(first, "rb").read(), open(second, "rb").read()
            cut = a.rstrip(b"\n").rfind(b"\n") + 1

            def move():
                open(first, "wb").write(a[:cut])
                open(second, "wb").write(a[cut:] + b)

            def undo():
                open(first, "wb").write(a)
                open(second, "wb").write(b)

            return changed(move, undo)
        case ["rename", path, new]:
            path, new = os.path.join(COPY, path), os.path.join(COPY, new)
            return changed(lambda: os.rename(path, new), lambda: os.rename(new, path))
        case ["add", path]:
            path = os.path.join(COPY, path)
            if os.path.exists(path):
                return "error the file exists"
            return changed(lambda: open(path, "wb").close(), lambda: os.remove(path))
    return "error unknown command"


if __name__ == "__main__":
    for line in sys.stdin:
        try:
            out = answer(line.rstrip("\n").split("\t"))
        except Exception as error:  # A change that cannot be made says so in its answer.
            out = f"error {type(error).__name__} {error}".replace("\n", " ").replace("\t", " ")
        sys.stdout.write(out + "\n")
        sys.stdout.flush()
