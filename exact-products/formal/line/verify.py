"""Rebuild the 46-module line extension over the checked ExactOverlaps library.
Usage: python3 -B verify.py /path/to/ExactOverlaps
"""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import subprocess as sp
import sys
import tempfile

assert __debug__
here = Path(__file__).resolve().parent
manifest = 'b707c2e960a412bf9cf4b92b69f2fd3a93a5166448ffa485d48531cc4d33e8fd'

def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def check_files(folder):
    expected = {}
    for line in (folder / 'SHA256SUMS').read_text().splitlines():
        sha, path = line.split('  ', 1)
        assert path not in expected
        assert (folder / path).resolve(strict=True).is_relative_to(folder)
        assert digest(folder / path) == sha, path
        expected[path] = sha
    return expected


def git(repo, *args):
    return sp.check_output(['git', '-C', str(repo), *args], text=True).strip()


def setup(base):
    os.environ['GIT_OPTIONAL_LOCKS'] = '0'
    for k in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT']:
        os.environ.pop(k, None)
    assert digest(base / 'SHA256SUMS') == manifest
    assert digest(base / 'lake-manifest.json') == '990a5dd2470782733ec56a2cb422811e2ef9333365ee96a32046f41c81717005'
    packages = json.loads((base / 'lake-manifest.json').read_bytes())['packages']
    assert len(packages) == 9
    deps = [(base / '.lake/build/lib/lean').resolve(strict=True)]
    for entry in packages:
        repo = base / '.lake/packages' / entry['name']
        assert git(repo, 'rev-parse', 'HEAD') == entry['rev']
        assert not git(repo, 'status', '--porcelain', '--untracked-files=no')
        d = repo / '.lake/build/lib/lean'
        if d.is_dir():
            deps.append(d.resolve(strict=True))
        print('DEPENDENCY', entry['name'], entry['rev'], d.is_dir())
    return deps


def check_imports(base, src, deps):
    """Check the complete local import closure, allowing only the locked
    dependency roots outside the two project namespaces."""
    assert digest(base / 'SHA256SUMS') == manifest
    table = {
        line[66:]: line[:64] for line in (base / 'SHA256SUMS').read_text().splitlines()
    }
    checked = set()
    active = set()

    def walk(name):
        if name in checked:
            return
        assert name not in active, name
        active.add(name)
        rel = Path(*name.split('.')).with_suffix('.lean')
        if name.startswith('CountableLine.'):
            file = src / rel
            assert not any((d / rel.with_suffix('.olean')).exists() for d in deps)
        else:
            file = base / 'formal' / rel
            if not file.is_file():
                assert name.split('.')[0] in {'Mathlib','Lean','Std','Init','Batteries','Aesop','Qq'},name
                active.remove(name)
                return
            assert digest(file) == table['formal/' + rel.as_posix()], name
            assert (deps[0] / rel.with_suffix('.olean')).is_file(), name
        text = file.read_text(encoding='utf-8')
        for target in re.findall(r'^import ([A-Za-z_][\w.]*)',text,re.M):
            walk(target)
        checked.add(name)
        active.remove(name)

    walk('CountableLine.Maps')
    targets = {n[14:] for n in checked if n.startswith('CountableLine.')}
    assert len(targets) == 46 and targets == {p.stem for p in (src/'CountableLine').glob('*.lean')}
    assert 'CutOverlaps.JunctionRescaling' not in checked
    print('IMPORTS', len(targets), 'overlay and', len(checked)-len(targets), 'upstream modules')


def main():
    base = Path(sys.argv[1]).resolve(strict=True)
    data = check_files(here)
    deps = setup(base)
    check_imports(base, here, deps)
    env = os.environ.copy()
    env.update(LEAN_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
    with tempfile.TemporaryDirectory(prefix='countable-line-') as temp:
        work = Path(temp)
        def run(*cmd):
            sp.run(cmd, env=env, cwd=work, check=True)

        env['LEAN_PATH'] = os.pathsep.join(map(str, [work, *deps]))
        root = Path(sp.check_output(['lean', '--print-prefix'], cwd=work, env=env, text=True).strip())
        lean = root / 'bin/lean'
        version = sp.check_output([lean, '--version'], cwd=work, env=env, text=True)
        assert 'version 4.29.0,' in version
        print(version.strip(),flush=True)
        run(sys.executable, '-B', here/'overlay.py', base)
        for f in (here/'CountableLine').glob('*.lean'):
            path = 'CountableLine/' + f.name
            assert digest(work / path) == data[path]
        run(sys.executable, '-B', here/'incremental.py', 'Maps')
        run(lean, '-j2', '-t0', '-DwarningAsError=true', here/'Routes.lean')
        run(root/'bin/leanchecker', '-v', 'CountableLine')
        assert check_files(here) == data
    print('PASS regenerated sources, clean overlay build, declaration audit and kernel replay')


if __name__ == '__main__':
    main()
