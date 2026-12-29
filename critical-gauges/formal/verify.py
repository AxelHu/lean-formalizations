"""Build the included Lean sources, audit proof dependencies and replay the kernel.

Run from the package root after 'lake exe cache get'. See README.md.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def git(repo, *args):
    cmd = ['git', '-C', str(repo), *args]
    return sp.check_output(cmd, text=True, env=dict(os.environ, GIT_OPTIONAL_LOCKS='0')).strip()


def dependencies(packages):
    lock = json.loads((ROOT / 'lake-manifest.json').read_text())
    assert (ROOT / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.29.0'
    assert len(lock['packages']) == 9
    deps = []
    for pkg in lock['packages']:
        folder = packages / pkg['name']
        assert git(folder, 'rev-parse', 'HEAD') == pkg['rev'], pkg['name']
        assert not git(folder, 'status', '--porcelain', '--untracked-files=no'), pkg['name']
        obj = folder / '.lake/build/lib/lean'
        if obj.is_dir():
            deps.append(obj.resolve(strict=True))
        else:
            assert pkg['name'] == 'Cli', f"Missing objects for {pkg['name']}. Run lake exe cache get."
        print('DEPENDENCY', pkg['name'], pkg['rev'], obj.is_dir())
    return deps


def sources(deps):
    data = {f.stem: f.read_bytes() for f in HERE.glob('*.lean')}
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
            assert name == 'Mathlib' or name.startswith(('Mathlib.', 'Lean.')) or name in earlier, (mod, name)
        earlier.add(mod)
        print('SOURCE', mod, sha256(data[mod]).hexdigest())
    return data, modules


def main():
    if not __debug__:
        raise RuntimeError('Run the verifier with Python assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', type=Path, default=ROOT / '.lake/packages',
                        help='Directory of the nine locked dependencies with compiled objects')
    parser.add_argument('--trusted-base', type=Path,
                        help='Optional trusted cache with identical .lean and matching .olean '
                             'files for a prefix of the build. Omit for a fresh source build.')
    args = parser.parse_args()
    deps = dependencies(args.packages)
    data, modules = sources(deps)
    env = os.environ.copy()
    for key in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT']:
        env.pop(key, None)
    env['LEAN_NUM_THREADS'] = '2'
    prefix = sp.check_output(['lean', '--print-prefix'], cwd=ROOT, env=env, text=True)
    tools = Path(prefix.strip()) / 'bin'
    lean = tools / 'lean'
    checker = tools / 'leanchecker'
    version = sp.check_output([lean, '--version'], cwd=ROOT, env=env, text=True).strip()
    assert 'version 4.29.0,' in version
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix='word-gauge-') as tmp:
        fresh = Path(tmp)
        for mod, src in data.items():
            (fresh / (mod+'.lean')).write_bytes(src)
        env['LEAN_PATH'] = os.pathsep.join(map(str, [fresh, *deps]))
        env['TMPDIR'] = tmp

        def run(*cmd):
            sp.run(cmd, cwd=tmp, env=env, check=True)

        flags = ['-j2', '-t0', '-DwarningAsError=true']
        reuse = args.trusted_base is not None
        if reuse:
            assert args.trusted_base.is_dir(), args.trusted_base
            assert (args.trusted_base / (modules[0] + '.olean')).is_file()
        for name in modules:
            if reuse and (args.trusted_base / (name+'.olean')).is_file():
                cache = args.trusted_base
                assert (cache / (name+'.lean')).read_bytes() == data[name], name
                obj = cache / (name+'.olean')
                shutil.copyfile(obj, fresh / obj.name)
                print('REUSE', name, sha256((fresh / obj.name).read_bytes()).hexdigest(), flush=True)
            else:
                reuse = False
                print('BUILD', name, flush=True)
                run(lean, *flags, '-o', name+'.olean', name+'.lean')
        run(lean, *flags, 'Routes.lean')
        print('REPLAY', len(modules), flush=True)
        run(checker, '-v', *modules)
        for mod, src in data.items():
            assert (fresh / (mod+'.lean')).read_bytes() == src
            assert (HERE / (mod+'.lean')).read_bytes() == src
    print('PASS sources, isolated proof audit, dependency routes, axioms and kernel replay', flush=True)


if __name__ == '__main__':
    main()
