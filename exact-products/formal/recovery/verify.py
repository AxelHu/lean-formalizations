"""Verify the recovery, stopping, optimality, increment and inverse proofs in an empty folder with Lean 4.29.0.
Usage: python3 -B verify.py /path/to/entropy-and-tensors
The checkout provides only the locked mathlib packages and their objects.
Use the matching lean and leanchecker on PATH.
"""
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import os
import json
import re
import sys
import subprocess as sp
import tempfile

assert __debug__
here = Path(__file__).resolve().parent
up = Path(sys.argv[1]).resolve(strict=True)
pin = '718c7450b1c71325da75f55ed386fa8d35541c4d'


manifest = '375387efdf756272b845b41db077eea50dc52707fbdaf779e28bb08e3be66e21'


def reuse(previous, data, fresh):
    archive = previous / 'proof.zip'
    audit = previous / 'checked.log'
    assert sha256(archive.read_bytes()).hexdigest() == '61608275b716522c2c6ef16a1f479231eca32efaad47c199883d4a30c382dcf1'
    assert sha256(audit.read_bytes()).hexdigest() == '7739ac6c90fb54f3d27762c9b1c61f5c9a2500aff7404317e84b448cef096d9c'
    log = audit.read_text(encoding='utf-8')
    lock = (previous / 'during-replay.sha256').read_bytes()
    assert sha256(lock).hexdigest() == manifest
    inherited = {m: h for h, m in re.findall(
        r'^([0-9a-f]{64})  (\w+)\.olean$', lock.decode('ascii'), re.M)}
    reused = dict(re.findall(r'^REUSE (\w+) ([0-9a-f]{64})$', log, re.M))
    replayed = set(re.findall(r'^replaying (\w+)$', log, re.M))
    assert len(reused) == 53 and len(replayed) == 11 and not replayed.intersection(reused)
    assert set(inherited) == replayed | set(reused)
    assert all(inherited[name] == h for name, h in reused.items())
    assert 'PASS checked sources, isolated build, proof routes, axioms and replay' in log
    with ZipFile(archive) as z:
        assert z.testzip() is None
        for module, expected in inherited.items():
            src = z.read(module + '.lean')
            assert data[module] == src
            assert 'SOURCE ' + module + ' ' + sha256(src).hexdigest() in log
            obj = (previous / (module + '.olean')).read_bytes()
            assert sha256(obj).hexdigest() == expected
            (fresh / (module + '.olean')).write_bytes(obj)
            print('REUSE', module, expected)
    return set(inherited)


def git(repo, *args):
    return sp.check_output(['git', '-C', str(repo), *args], text=True).strip()


def main():
    env = os.environ.copy()
    for key in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT']:
        env.pop(key, None)
    env['LEAN_NUM_THREADS'] = '2'
    env['GIT_OPTIONAL_LOCKS'] = '0'
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    lock = json.loads(git(up, 'show', pin + ':lake-manifest.json'))
    assert git(up, 'show', pin + ':lean-toolchain') == 'leanprover/lean4:v4.29.0'
    deps = []
    for pkg in lock['packages']:
        folder = up / '.lake/packages' / pkg['name']
        assert git(folder, 'rev-parse', 'HEAD') == pkg['rev'], pkg
        assert not git(folder, 'status', '--porcelain', '--untracked-files=no'), folder
        obj = folder / '.lake/build/lib/lean'
        if obj.is_dir():
            deps.append(obj.resolve(strict=True))
        print('DEPENDENCY', pkg['name'], pkg['rev'], obj.is_dir())
    assert len(lock['packages']) == 9
    data = {f.stem: f.read_bytes() for f in here.glob('*.lean')}
    modules = re.findall(r'^import ([A-Za-z0-9_]+)$', data['Routes'].decode(), re.M)
    assert len(set(modules)) == len(modules)
    assert set(modules) | {'Routes'} == set(data)
    earlier = set()
    for mod in [*modules, 'Routes']:
        src = data[mod].decode()
        plain = re.sub(r'"[^"]*"|--[^\n]*|/-.*?-/', '', src, flags=re.S)
        assert not re.search(r'\b(?:axiom|unsafe|admit|sorry|native_decide)\b', plain), mod
        assert not any((d / (mod + '.olean')).exists() for d in deps)
        for name in re.findall(r'^import (\S+)$', src, re.M):
            assert name.startswith(('Mathlib.', 'Lean.')) or name in earlier, (mod, name)
        earlier.add(mod)
        print('SOURCE', mod, sha256(data[mod]).hexdigest())
    assert len(modules) == 67
    assert len(sys.argv) == 2 or (len(sys.argv) == 4 and sys.argv[2] == '--reuse')
    with tempfile.TemporaryDirectory(prefix='flag-inverse-') as tmp:
        fresh = Path(tmp)
        for mod, src in data.items():
            (fresh/(mod+'.lean')).write_bytes(src)
        env['LEAN_PATH'] = os.pathsep.join(map(str, [fresh, *deps]))
        env['TMPDIR'] = tmp
        root = Path(sp.check_output(['lean', '--print-prefix'], cwd=tmp,
                                    env=env, text=True).strip())
        lean = root / 'bin/lean'
        checker = root / 'bin/leanchecker'
        version = sp.check_output([lean, '--version'], cwd=tmp, env=env, text=True)
        assert 'version 4.29.0,' in version
        print(version.strip(), flush=True)

        def run(*args):
            sp.run(args, cwd=tmp, env=env, check=True)

        flags = ['-j2', '-t0', '-DwarningAsError=true']
        old = reuse(Path(sys.argv[3]).resolve(strict=True), data, fresh) if len(sys.argv) == 4 else set()
        build = [name for name in modules if name not in old]
        for name in build:
            print('BUILD', name, flush=True)
            run(lean, *flags, '-o', name+'.olean', name+'.lean')
        run(lean, *flags, 'Routes.lean')
        print('REPLAY', len(build), flush=True)
        before = {name:sha256((fresh/(name+'.olean')).read_bytes()).hexdigest()
                  for name in modules}
        run(checker, '-v', *build)
        for name in sorted(modules):
            obj = (fresh/(name+'.olean')).read_bytes()
            assert sha256(obj).hexdigest() == before[name]
            print('OBJECT', before[name], name+'.olean', flush=True)
        export = os.environ.get('INVERSE_VERIFIED_OUTPUT')
        if export:
            out = Path(export).resolve(strict=True)
            assert out.is_dir() and not list(out.iterdir())
            for name in sorted(modules):
                obj = (fresh/(name+'.olean')).read_bytes()
                assert sha256(obj).hexdigest() == before[name]
                (out/(name+'.olean')).write_bytes(obj)
            (out/'during-replay.sha256').write_text(
                ''.join(f'{before[n]}  {n}.olean\n' for n in sorted(modules)),
                encoding='ascii')
        for mod, src in data.items():
            assert (fresh/(mod+'.lean')).read_bytes() == src
            assert (here/(mod+'.lean')).read_bytes() == src
    print('PASS checked sources, isolated build, proof routes, axioms and replay', flush=True)


if __name__ == '__main__':
    main()
