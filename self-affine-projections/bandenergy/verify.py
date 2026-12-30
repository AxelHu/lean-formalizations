"""Verify the projection estimates in an empty folder with Lean 4.29.0.
Usage: python3 -B verify.py /path/to/entropy-and-tensors
The checkout provides only the locked mathlib packages and their objects.
Use the matching lean and leanchecker on PATH.
"""
from pathlib import Path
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


# Previous modules can be reused only when both hashes agree with the
# isolated build and kernel replay of the first seven modules.
verified = {
    'Interactions': (
        '635c3468ebd8308853a542ac9d78f66484645270190c9d5f1b8099e4c143e97f',
        '55b288a948e17b81c3b862b73b38d732f70f08433948ccf5bfe97323c35204ab'),
    'FlagCoordinate': (
        '5126a77fae146b3c8fb9f980061c8923b62adaf4ca10c37719a21187301608e5',
        '7100e9dee1c972a8121f69f408413b4c44ab0d908ee0e40fee025692dc37ef74'),
    'RootLikelihood': (
        '408a2a52082eff0405c35909430daea96a675eb38b71991793014b5a5c2fa893',
        '846d5bdb8147734457d584e18c52cd773ffbcb5fe2e2b24a14a2a2bbda57819b'),
    'Delays': (
        'cf70f3555b326805f5e3c1fae55b9298f33338417f4c1c76554ca199fb9342db',
        'fd6d7ea0eb3ccdbdc43b1223107056024570d6ff6a3d582443f473660d5a09c0'),
    'LabelledCells': (
        '5de58c7372db6f3bd0d97e287244d2fa3aeca7b461d74d8c57cd8796d45b7ab9',
        'f80e37cce90beddfe60b1c76d6ffc3de8806dba24efcce3c232c30aed648e3b9'),
    'BoundaryInformation': (
        '4763c6123b0b2c73cd5fdab8194fe4c0e3a0abbe63004b549e3d61ffd09c66e9',
        '0af794794c7063b58770333aa7cec0acce4716786f65cd63d761b5e59e06071e'),
    'SourceAbsoluteContinuity': (
        'f26835ce01b80a4e810a62a8600e283c1b1da4e42dc983b70c5fb2d566d48396',
        'd1a36aaf4eaf507725b88a524f13526813e723ead7663339504c1efc5aec60a6'),
}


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
    assert modules == ["Interactions","FlagCoordinate","RootLikelihood","Delays","LabelledCells","BoundaryInformation","SourceAbsoluteContinuity","CommonTarget","ComparisonOfLaws"]
    assert len(sys.argv) == 2
    with tempfile.TemporaryDirectory(prefix='projection-bands-') as tmp:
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
        build = []
        cache = os.environ.get('VERIFIED_BAND_BASE')
        for name in modules:
            if name not in verified:
                build.append(name)
                continue
            source, obj = verified[name]
            assert sha256(data[name]).hexdigest() == source
            if not cache:
                build.append(name)
                continue
            saved = (Path(cache) / (name + '.olean')).read_bytes()
            assert sha256(saved).hexdigest() == obj
            (fresh / (name + '.olean')).write_bytes(saved)
            print('REUSE', name, source, obj, flush=True)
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
        export = os.environ.get('LOCAL_VERIFIED_OUTPUT')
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
