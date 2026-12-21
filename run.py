"""Compile selected Lean sources with the pinned local toolchain and external build directory."""
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SCRATCH = Path(os.environ.get("GRACEFUL_CUT_SCRATCH", ROOT / ".lake" / "replay"))
LEAN = Path(os.environ["LEAN_BIN"])
MATHLIB = Path(os.environ["MATHLIB_DIR"])
OUTPUT = Path(os.environ.get("GRACEFUL_CUT_BUILD", SCRATCH / "lib" / "lean"))


def compiler_env():
    env = os.environ.copy()
    env["PATH"] = str(LEAN) + os.pathsep + env["PATH"]
    libs = [MATHLIB] + sorted((MATHLIB / ".lake/packages").iterdir())
    env["LEAN_PATH"] = os.pathsep.join(map(str, [OUTPUT] + [
        p / ".lake/build/lib/lean" for p in libs if p.is_dir()]))
    return env


def compile_module(path, env):
    assert path.suffix == ".lean"
    source = path if path.is_absolute() else ROOT / path
    rel = source.resolve().relative_to(ROOT)
    dest = OUTPUT / rel.with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    print("Checking", rel, flush=True)
    with TemporaryDirectory(dir=dest.parent) as temp:
        freshly_built = Path(temp) / dest.name
        command = [str(LEAN / ("lean.exe" if os.name == "nt" else "lean")), "-j2", "-DwarningAsError=true", "-o", str(freshly_built), str(rel)]
        subprocess.run(command, cwd=ROOT, env=env, check=True)
        os.replace(freshly_built, dest)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("Pass Lean file names relative to this directory.")
    try:
        for name in sys.argv[1:]:
            compile_module(Path(name), compiler_env())
    except subprocess.CalledProcessError as e:
        sys.exit(e.returncode)
