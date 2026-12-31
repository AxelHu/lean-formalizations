"""Checks for the companion to Lie modules, affine flags and the Dynkin operator.

Lean commands expect the project search path (normally supplied by lake env).
The numerical experiments use no Lean build and do not supply any axioms.
"""
import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "evidence"
LEAN = ["lean", "-j2", "-DwarningAsError=true"]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
AXIOMS = re.compile(
    r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def capture(args, data=None):
    run = subprocess.run(args, cwd=ROOT, input=data, text=True, encoding="utf-8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        sys.stderr.write(run.stdout)
        raise SystemExit(run.returncode)
    return run.stdout


def modules():
    names = (EVIDENCE / "closure.list").read_text().splitlines()
    sources = sorted(".".join(f.relative_to(ROOT / "formal").with_suffix("").parts)
                     for f in (ROOT / "formal").glob("*/*.lean"))
    groups = [m for f in EVIDENCE.glob("*-modules.list")
              for m in f.read_text().splitlines()]
    require(names == sources == sorted(groups), "module lists do not agree")
    require(len(names) == 1580 and all(m.count(".") == 1 for m in names),
            "unexpected module count or namespace depth")
    return names


def parse(output):
    result = {}
    for name, text in AXIOMS.findall(output):
        used = frozenset(s.strip() for s in text.split(",") if s.strip())
        require(used <= ALLOWED, f"unexpected axioms at {name}: {used - ALLOWED}")
        require(name not in result, f"duplicate axiom query for {name}")
        result[name] = used
    return result


def expected():
    claims = {}
    for file in sorted((ROOT / "checks").glob("*-axioms.lean")):
        names = re.findall(r"^#print axioms (\S+)", file.read_text(), re.MULTILINE)
        answers = parse((EVIDENCE / (file.stem + ".log")).read_text())
        require(set(answers) == set(names) and len(answers) == len(names), str(file))
        require(not (claims.keys() & answers.keys()), f"overlapping records at {file}")
        claims.update(answers)
    require(len(claims) == 7698, "unexpected number of audited declarations")
    return claims


def check_manifest():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, rel = line.split("  ", 1)
        require(hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() == digest, rel)
    print(f"Checksums match. {len(modules())} named modules and {len(expected())} axiom records.")


def reader():
    actual = capture(LEAN + ["checks/Reader.lean"])
    require(actual == (EVIDENCE / "Reader.log").read_text(),
            "Reader output changed. Inspect lake env lean checks/Reader.lean")
    require(len(parse(actual)) == 100, "unexpected reader query count")
    print("Reader definitions, statements and 100 axiom reports match.")


def audit():
    records = expected()
    lines = ["import CommutingLifts", "import DotLie39", "import LieModulesV2"]
    lines += [f"#print axioms {name}" for name in sorted(records)]
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "Joint.lean"
        source.write_text("\n".join(lines) + "\n")
        actual = parse(capture(LEAN + [source]))
    require(actual == records, "joint axiom sets differ from the component records")
    counts = Counter(tuple(sorted(a)) for a in actual.values())
    print(len(actual), "joint axiom sets match", dict(counts))


def replay(selection):
    known = set(modules())
    if selection == "all":
        names = sorted(known)
    else:
        names = []
        for key in selection:
            file = EVIDENCE / f"{key}-modules.list"
            group = file.read_text().splitlines() if file in EVIDENCE.glob("*-modules.list") else [key]
            for m in group:
                require(m in known, f"unknown module or group {key}")
                if m not in names:
                    names.append(m)
    require(names, "use one or more module names or groups")
    # Bare package names are prefixes. Never invoke leanchecker with such a
    # prefix or with an empty target list.
    for first in range(0, len(names), 3):
        group = names[first:first + 3]
        output = capture(["leanchecker", "-v", *group])
        require(sorted(output.splitlines()) == sorted("replaying " + m for m in group),
                "unexpected replay output\n" + output)
        print(output, end="", flush=True)


def examples():
    require(__debug__ and not os.environ.get("PYTHONOPTIMIZE"),
            "run with Python assertions enabled")
    with tempfile.TemporaryDirectory() as work:
        ranks = Path(work) / "ranks.log"
        for name in ("vertex_ranks", "table_audit", "markers", "smith", "six_rows", "sylow", "cohomology"):
            args = [sys.executable, "-B", f"tools/lie_{name}.py"]
            if name == "table_audit":
                args.append(ranks)
            log = capture(args)
            if name == "vertex_ranks":
                ranks.write_text(log)
            file = EVIDENCE / ("lie-" + name.replace("_", "-") + ".log")
            require(log == file.read_text(), f"different experiment output for {name}")
            print(file.name, "matches", flush=True)


def regenerate():
    require(__debug__ and not os.environ.get("PYTHONOPTIMIZE"),
            "run with Python assertions enabled")
    with tempfile.TemporaryDirectory() as work:
        capture([sys.executable, "-B", "tools/lie_simple_tables.py", work])
        files = sorted(Path(work).glob("*.lean"))
        require(len(files) == 6, "unexpected number of generated modules")
        for f in files:
            saved = ROOT / "formal" / "CommutingLifts" / f.name
            require(f.read_bytes() == saved.read_bytes(), str(saved))
            print(f.name, "matches")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=["sources", "reader", "audit", "examples",
                                         "regenerate", "replay", "trace", "transcripts"])
    parser.add_argument("targets", nargs="*")
    args = parser.parse_args()
    if args.task == "replay":
        replay("all" if args.targets == ["all"] else args.targets)
    elif args.task == "trace":
        require(args.targets, "give fully qualified declaration names")
        print(capture(LEAN + ["--run", "tools/Dependencies.lean", *args.targets]), end="")
    elif args.task == "transcripts":
        require(args.targets, "give group names, for example revision supplement")
        for key in args.targets:
            file = ROOT / "checks" / (key + "-axioms.lean")
            require(file in (ROOT / "checks").glob("*-axioms.lean"), key)
            log = capture(LEAN + [file])
            require(log == (EVIDENCE / (file.stem + ".log")).read_text(), key)
            print(file.name, "matches")
    else:
        require(not args.targets, "unexpected targets")
        tasks = {"sources": check_manifest, "reader": reader, "audit": audit,
                 "examples": examples, "regenerate": regenerate}
        tasks[args.task]()


if __name__ == "__main__":
    main()
