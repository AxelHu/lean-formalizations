"""Dependency-aware build of the countable line extension."""
from pathlib import Path
from hashlib import sha256
from time import monotonic
import os
import subprocess as sp
import sys
import re

assert __debug__
base = Path.cwd()
out = base / 'CountableLine'
logdir = base / 'logs'
logdir.mkdir(exist_ok=True)
cache = {}
def build(mod):
    if mod in cache:
        return cache[mod]
    assert mod.isalpha(),mod
    src = out / (mod + '.lean')
    data = src.read_bytes()
    deps = re.findall(r'^import CountableLine\.(\w+)',data.decode(),re.M)
    code = sha256(data + b''.join(build(i) for i in deps)).hexdigest()
    log = logdir / (mod + '.log')
    obj = src.with_suffix('.olean')
    lock = log.with_suffix('.sha256')
    for f in [log,obj,lock]:
        assert not f.is_symlink()
    if obj.exists() and lock.exists() and lock.read_text().splitlines() == [code,sha256(obj.read_bytes()).hexdigest()]:
        cache[mod] = bytes.fromhex(code)
        return cache[mod]
    t = monotonic()
    print('BUILD',mod,flush=True)
    with log.open('wb') as sink:
        result = sp.run(['lean','-j2','-t0','-DwarningAsError=true','-o',str(obj),str(src)],
            stdout=sink,stderr=sp.STDOUT,cwd=base)
    if result.returncode:
        print(log.read_text()[:2560])
        raise SystemExit(result.returncode)
    assert data == src.read_bytes()
    lock.write_text(code + '\n' + sha256(obj.read_bytes()).hexdigest() + '\n')
    print('OK',mod,round(monotonic()-t,1),flush=True)
    cache[mod] = bytes.fromhex(code)
    return cache[mod]
for m in sys.argv[1:]:
    build(m)
print('PASS',len(cache),'reachable modules')
