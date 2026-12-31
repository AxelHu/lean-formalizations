"""Verify the inverse rank theorems in an empty folder with Lean 4.29.0.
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
    cached = len(sys.argv) == 5
    assert cached or len(sys.argv) == 2
    bundles = [
        (['WalkPotentials', 'OrderedPrices', 'PivotQueries', 'PriceGeometry', 'SharpBounds', 'LinearCompression', 'AnalyticDirections', 'GenericColumns', 'SharpProbes'],
         'a2526ce6c77dd0d1595fbe2f3cf2d0d352857260d4f9c0cafeef0603a18bf943'),
        (['SingleCut', 'SelectedEntries', 'ExtremalCut'],
         '8687e2f2c265664a1f4bd3e1820a2246915d00999e9f6a08ca975fbcfc02c197'),
        (['ClippedSegments', 'WindowCapacity', 'OptimalCuts', 'ProfileNecessity', 'TightHeights', 'IntegerAndPositive', 'NegativeCapacity', 'GapProfile', 'GapArithmetic'],
         '56ac9503d7c3173eeb21b90acfee0a0cbebd2b88442d2f52f2ae70e6096baddf'),
    ]
    source_hash = {
        'WalkPotentials': '6e72b324398906893f2beea47d34768b870628de4db75ea3a6187ee5eece1a8b',
        'OrderedPrices': '534f267d023277e0347faefac896a817db3c4b67e936fc5fe8ec7f15b89e4116',
        'PivotQueries': '4f4dd5236bfcc456ea37c157816978ee194354e62881476ce71d4d5ef81afe76',
        'PriceGeometry': '7e54998e31bbe79dc8e55be98a61e489e4b81a6fac7f6b08df442ffb3e35aba0',
        'SharpBounds': '5fb575fa87110334dfc3c95087eda26ada863ded3b4343be4a6578c11fa5c2c3',
        'LinearCompression': 'b967c6852b02bc46ad7bad06023e3a2789dc3129ad67ad45cab4ba0b7076df10',
        'AnalyticDirections': '3a772f3de827f392cc889469b3cc3c7183bd21365ad64cc2835d73ab0b1cc091',
        'GenericColumns': '08f424e0f5240c9b4b0fd316a6923c0252f2f3b776678b5bf0cb41551cf4fcee',
        'SharpProbes': 'f1def00cda945e92f3fe5d68ef5ae703fbb33892391e216c9cc8d324e35ced6e',
        'SingleCut': '62f36bf6010375a4b36a9bd6cbd3f39e48fbabe1be04f5708214e5487d501043',
        'SelectedEntries': 'd3fbf1c962d76536ef28a05e8402e9f9b5ff004e5356d2afc08d52493512452e',
        'ExtremalCut': '929d6d69ae5c824140905eb09b09dbd8f700359e3cc925607b60c6f29493cb85',
        'ClippedSegments': 'f2388174828fc18d41dbb81dbd2058d05a0dca83186cf04e1b468919a1a36a4d',
        'WindowCapacity': 'b9cfcbb9de232fa1fbaa5a7ed6c84d8f4dc743f6ebf4fbf2f78a80dbd6926926',
        'OptimalCuts': '3b4cae5050227cde6fe4789bfd50aa73de8b68e87bf9eaafcb557b87e30a0a99',
        'ProfileNecessity': 'd5f9706deb35d65fe87d7096e9aea3d276a9741d3549256c5f3e45a3588a4ca9',
        'TightHeights': 'ca231a2a5ade059e9599b449edbf369f059852927a04a8a0f81c360dc5ed73ed',
        'IntegerAndPositive': 'a76ff3ee75a0f2b275b6ef261c0c3f6dface0d5b7fa7aaca49575da69c7f1e14',
        'NegativeCapacity': '1dc6b27e0f91c29b9086f1ae26434ee0ed9f9bfb9de0cfea1069b69c6cab88c3',
        'GapProfile': '66fbf16a2b8e472f78a3f4c6315892decd3a8653f135e9787c6298d47d6f9ede',
        'GapArithmetic': 'd4f4ef4c9cce8803605250d4036b2fe2acdf52ab71bf0e196a7542b3083a3675',
    }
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
    assert modules == ['WalkPotentials', 'OrderedPrices', 'PivotQueries', 'PriceGeometry', 'SharpBounds', 'LinearCompression', 'AnalyticDirections', 'GenericColumns', 'SharpProbes', 'SingleCut', 'SelectedEntries', 'ExtremalCut', 'ClippedSegments', 'WindowCapacity', 'OptimalCuts', 'ProfileNecessity', 'TightHeights', 'IntegerAndPositive', 'NegativeCapacity', 'GapProfile', 'GapArithmetic', 'GridRecovery']
    assert set(source_hash) == {m for group, _ in bundles for m in group}
    for mod, expected in source_hash.items():
        assert sha256(data[mod]).hexdigest() == expected, mod
    with tempfile.TemporaryDirectory(prefix='inverse-ranks-') as tmp:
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
        # Reuse is optional and limited to the three specified groups.
        reused = {}
        if cached:
            for arg, (group, digest) in zip(sys.argv[2:], bundles, strict=True):
                cache = Path(arg).resolve(strict=True)
                raw = (cache / 'during-replay.sha256').read_bytes()
                assert sha256(raw).hexdigest() == digest
                hashes = dict(line.split()[::-1] for line in raw.decode('ascii').splitlines())
                assert set(hashes) == {name + '.olean' for name in group}
                print('PIN', digest)
                for name in group:
                    obj = name + '.olean'
                    src = (cache / obj).read_bytes()
                    assert sha256(src).hexdigest() == hashes[obj]
                    (fresh / obj).write_bytes(src)
                    reused[name] = hashes[obj]
                    print('REUSE', obj, hashes[obj])
        build = [name for name in modules if name not in reused]
        for name in build:
            print('BUILD', name, flush=True)
            run(lean, *flags, '-o', name+'.olean', name+'.lean')
        run(lean, *flags, 'Routes.lean')
        print('REPLAY', len(build), flush=True)
        before = {name:sha256((fresh/(name+'.olean')).read_bytes()).hexdigest()
                  for name in modules}
        assert all(before[k] == v for k, v in reused.items())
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
