"""Verify the supplement in an empty folder with Lean 4.29.0.
Usage: python3 -B verify.py /path/to/entropy-and-tensors
The pinned checkout provides the finite-law sources via git show
and locked mathlib packages and their objects. No project objects are used.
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


def git(repo, *args):
    return sp.check_output(['git', '-C', str(repo), *args], text=True).strip()


legacy = [
    'PadicOverlap.Cell',
    'PadicOverlap.Denominator',
    'PadicOverlap.Rectangle',
    'PadicOverlap.RootBound',
    'PadicOverlap.Cover',
    'PadicOverlap.Mistakes',
    'PadicOverlap.Product',
    'PadicOverlap.Masks',
    'PadicOverlap.Sample',
    'DiagonalOverlap.Mean',
    'PadicOverlap.EntropyBound',
    'PadicOverlap.Additive',
    'DiagonalDimension.Mass',
    'DiagonalDimension.Posterior',
    'DiagonalDimension.Kraft',
    'DiagonalDimension.Chain',
]


def path(mod):
    return Path(*mod.split(".")).with_suffix(".lean")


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
    for mod in legacy:
        data[mod] = sp.check_output([
            'git', '-C', str(up), 'show', pin + ':formal/' + path(mod).as_posix()
        ])
    order = legacy + modules
    earlier = set()
    for mod in [*order, 'Routes']:
        src = data[mod].decode()
        plain = re.sub(r'"[^"]*"|--[^\n]*|/-.*?-/', '', src, flags=re.S)
        assert not re.search(r'\b(?:axiom|unsafe|admit|sorry|native_decide)\b', plain), mod
        assert not any((d / path(mod).with_suffix('.olean')).exists() for d in deps)
        for name in re.findall(r'^import (\S+)$', src, re.M):
            assert name.startswith(('Mathlib.', 'Lean.')) or name in earlier, (mod, name)
        earlier.add(mod)
        print('SOURCE', mod, sha256(data[mod]).hexdigest())
    assert len(modules) > 0
    with tempfile.TemporaryDirectory(prefix='flag-verify-') as tmp:
        fresh = Path(tmp)
        for mod, src in data.items():
            (fresh / path(mod)).parent.mkdir(exist_ok=True, parents=True)
            (fresh / path(mod)).write_bytes(src)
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
        for name in order:
            print('BUILD', name, flush=True)
            run(lean, *flags, '-o', path(name).with_suffix('.olean'), path(name))
        run(lean, *flags, 'Routes.lean')
        print('REPLAY', len(modules), 'new +', len(legacy), 'pinned', flush=True)
        run(checker, '-v', *order)
        for mod, src in data.items():
            assert (fresh/path(mod)).read_bytes() == src
            if mod not in legacy:
                assert (here / path(mod)).read_bytes() == src
    print('PASS checked sources, isolated build, proof routes, axioms and replay', flush=True)


if __name__ == '__main__':
    main()
