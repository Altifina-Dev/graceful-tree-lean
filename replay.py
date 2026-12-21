"""Replay local modules in a fresh directory using the Lean and Mathlib paths in run.py."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys
import run


def sources():
    files = [run.ROOT / "Cut.lean"]
    for folder in ["Cut", "G57"]:
        files.extend(sorted((run.ROOT / folder).glob("*.lean")))
    return {".".join(p.relative_to(run.ROOT).with_suffix("").parts): p for p in files}


def graph(files):
    edges = {}
    for mod, path in files.items():
        src = path.read_text(encoding="utf-8")
        deps = set()
        for name in re.findall(r"^import\s+(\S+)", src, re.M):
            if name in files:
                deps.add(name)
            elif not name.startswith("Mathlib."):
                raise ValueError(f"{path}: unexpected import {name}")
        edges[mod] = deps
    seen = set()
    todo = ["Cut"]
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(edges[key])
    if set(files) != seen:
        raise ValueError(f"Modules not imported by Cut: {sorted(set(files)-seen)}")
    return TopologicalSorter(edges)


def main():
    files = sources()
    dag = graph(files)
    dag.prepare()
    run.SCRATCH.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(prefix="cut-clean-", dir=run.SCRATCH) as work:
        run.OUTPUT = Path(work)
        env = run.compiler_env()
        tool = run.LEAN / ("lean.exe" if os.name == "nt" else "lean")
        version = subprocess.check_output([str(tool), "--version"], env=env, text=True)
        print(version, flush=True)
        if "version 4.24.0," not in version:
            raise ValueError("Expected Lean 4.24.0")
        with ThreadPoolExecutor(max_workers=int(os.environ.get("CUT_JOBS", "2"))) as pool:
            jobs = {}
            while dag.is_active():
                for name in dag.get_ready():
                    jobs[pool.submit(run.compile_module, files[name], env)] = name
                for job in wait(jobs, return_when=FIRST_COMPLETED).done:
                    job.result()
                    dag.done(jobs.pop(job))
    print("Clean build passed for", len(files), "modules.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        sys.exit(e.returncode)
