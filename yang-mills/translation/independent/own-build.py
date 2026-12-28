# own-build.py PROCS MODULE...   (inside own-box.sh) compiles the modules and all of our modules they import
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
SRC = ["/own", "/own/third_party/ym-corridor", "/own/third_party/ym-decimation"]   # as in lakefile.toml
LIB = "/out/own-lib"
def find(m):
    hits = [(r, p) for r in SRC for p in [r + "/" + m.replace(".", "/") + ".lean"] if os.path.exists(p)]
    assert len(hits) <= 1, m
    return hits[0] if hits else None
deps, where = {}, {}
def visit(m):
    if m in deps: return
    w = find(m)
    if w is None:
        assert m.split(".")[0] == "Mathlib", m; return
    text = open(w[1]).read(); where[m] = w; deps[m] = re.findall(r"^import ([\w.]+)", text, re.M)
    for d in deps[m]: visit(d)
for m in sys.argv[2:]: visit(m)
def build(m):
    out = LIB + "/" + m.replace(".", "/") + ".olean"; os.makedirs(os.path.dirname(out), exist_ok=True)
    if os.path.exists(out): return m, 0, ""
    root, path = where[m]
    r = subprocess.run(["lean", "-DautoImplicit=false", "--root=" + root, "-o", out + ".tmp", path], capture_output=True, text=True)
    if r.returncode == 0: os.rename(out + ".tmp", out)
    return m, r.returncode, r.stdout + r.stderr
done, running, todo = set(), {}, set(deps)
with ThreadPoolExecutor(int(sys.argv[1])) as ex:
    while todo or running:
        for m in sorted(todo):
            if all(d in done or d not in deps for d in deps[m]): running[ex.submit(build, m)] = m; todo.discard(m)
        for f in wait(running, return_when=FIRST_COMPLETED)[0]:
            m, code, log = f.result(); del running[f]; done.add(m)
            if code: print("BUILD FAILED", m, log); sys.stdout.flush(); os._exit(1)
            for l in log.splitlines():
                if "sorry" in l: print(m, l)
            if len(done) % 20 == 0: print("built", len(done), "of", len(deps), flush=True)
print("BUILD OK", len(deps), "modules")
