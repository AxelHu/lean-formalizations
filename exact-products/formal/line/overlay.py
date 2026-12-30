"""Build a separate, countable-alphabet specialization over ExactOverlaps.
All source ranges in this file refer to the hash-locked Dec 27 distribution.
No original or installed module is edited.
"""
from hashlib import sha256
from pathlib import Path
import os
import re
import sys

assert __debug__
root = Path(__file__).resolve().parent
upstream = Path(sys.argv[1]).resolve(strict=True)
out = Path.cwd() / 'CountableLine'
assert not out.is_symlink() and not out.resolve().is_relative_to(upstream)
out.mkdir(exist_ok=True)
digest_file = (upstream / 'SHA256SUMS').read_bytes()
assert sha256(digest_file).hexdigest() == 'b707c2e960a412bf9cf4b92b69f2fd3a93a5166448ffa485d48531cc4d33e8fd'
checks = {line[66:]: line[:64] for line in digest_file.decode().splitlines()}

files = {}
descends = {}
def scan(name):
    if name in descends:
        return descends[name]
    path = 'formal/CutOverlaps/' + name + '.lean'
    data = (upstream / path).read_bytes()
    assert sha256(data).hexdigest() == checks[path], path
    source = data.decode()
    imports = re.findall(r'^import CutOverlaps\.(\w+)', source, re.M)
    deps = [scan(i) for i in imports]
    descends[name] = name == 'JunctionRescaling' or any(deps)
    if descends[name]:
        assert name.startswith('Junction')
        files[name[8:]] = source
    return descends[name]

assert scan('JunctionCompatibility')
assert len(files) == 42
def lines(key, start=1, stop=None):
    return '\n'.join(files[key].splitlines()[start-1:stop]) + '\n'

def part(name):
    return (root / 'parts' / (name + '.lean')).read_text(encoding='utf-8').strip() + '\n'

def join(*parts):
    return '\n\n'.join(s.rstrip() for s in parts) + '\n'

# Codes control probability and the expense of discarding words.
# Uniform contraction and integrable loss are separate hypotheses.
files['Rescaling'] = join(
    lines('Rescaling',1,95) + lines('Rescaling',97,98) + lines('Rescaling',102,102) + '  ' + part('ClockData'),
    lines('Rescaling',104,108),
    lines('Rescaling',141,233),
    part('Clock'),
    lines('Rescaling',256,266),
    '  obtain ⟨_,_,⟨b⟩⟩ := d.raw\n  exact b.bound',
    lines('Rescaling',282)
)
# Specialize directly to a single common state.
files['Reduction'] = join(lines('Reduction',1,23),lines('Reduction',199))
# Put the sublinear multiplicity lemma before the scalar entropy estimates.
files['Multiplicities'] = join(
    'import CountableLine.Grids',
    lines('TestPrice',2,626),lines('TestPrice',700))
files['TestPrice'] = join('import CountableLine.Conditional\nimport CountableLine.Multiplicities',
    lines('TestPrice',628,698))
files['Windows'] = join(
    'import CountableLine.Multiplicities',
    lines('Windows',1,160).replace(' Counts recover the exact similarity ratio.', ''),
    lines('Windows',177,310),
    lines('Windows',313,322),
    lines('Windows',357,402),
    lines('Windows',410,430),
    part('Scalar'),
    lines('Windows',445))
files['Codings'] = join(lines('Codings',1,473),lines('Codings',476))
files['Projection'] = join(
    lines('Projection',1,41), lines('Projection',45,114),
    lines('Projection',284,348), lines('Projection',401,472),
    lines('Projection',523,593), lines('Projection',598,614),
    part('Sparse'), lines('Projection',641))
speed = files['Speed']
assert speed.count('(spell : FiniteSpelling c)') == 4
files['Speed'] = (speed.replace('(spell : FiniteSpelling c)', '(noMotion : F = ⊥)',3)
    .replace('(spell : FiniteSpelling c)',
             '(noMotion : ArcTest.split (Contact.marker S e) (ArcTest.chart e W) = ⊥)')
    .replace('(degree (Fin N ⊕ Option K) (Option K) K C (⌈B⌉₊+1))', '0')
    .replace('let d := degree (Fin N ⊕ Option K) (Option K) K C (⌈B⌉₊+1)', 'let d := 0')
    .replace('intro G color V chosen cover paid sample','intro G color V _chosen cover paid sample')
    .replace('chosen_sparse spell chosen live W e o F C','immobile noMotion')
    .replace('settle data spell', 'settle (c := c) data noMotion')
    .replace('frequent_price data spell', 'frequent_price (c := c) data noMotion')
    .replace('speed_le data c spell', 'speed_le data c noMotion'))
files['Compatibility'] = join(lines('Compatibility',1,382),
    '/-! Exact products for a countable alphabet on a real line. -/',
    lines('Compatibility',387,394), part('LineRotations'), part('NoGap'),
    part('Dimension'),lines('Compatibility',419))
files['Inputs'] = join(part('InputPreamble'), part('Names'), part('UniformMaps'))
files['Independent'] = part('Independent')
files['Maps'] = part('Maps')
# INSERT

def emit(name, src):
    def redirect(m):
        return 'import CountableLine.' + m[1] if m[1] in files else m[0]
    src = re.sub(r'^import CutOverlaps\.Junction(\w+)$', redirect, src, flags=re.M)
    src = re.sub(r'[ \t]+\n', '\n', src)
    dst = out / (name + '.lean')
    assert not dst.is_symlink()
    data = src.encode()
    if not dst.exists() or dst.read_bytes() != data:
        scratch = dst.with_suffix('.new')
        with scratch.open('xb') as f:
            f.write(data)
        scratch.replace(dst)

for mod, content in files.items():
    emit(mod,content)
