"""Verify the frozen sources and reports. Pass --lean to run both Lean audits."""
import argparse
from collections import Counter
import csv
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(filename):
    return (ROOT / filename).read_text(encoding="utf-8")


def rows(filename):
    return list(csv.DictReader(read(filename).splitlines(), delimiter="\t"))


def check_source():
    paths = set()
    for record in read("SHA256SUMS").splitlines():
        digest, filename = record.split("  ", 1)
        p = (ROOT / filename).resolve()
        require(p.is_relative_to(ROOT) and filename not in paths, f"Bad path {filename}")
        paths.add(filename)
        require(hashlib.sha256(p.read_bytes()).hexdigest() == digest, f"Changed {filename}")

    source_files = {p.relative_to(ROOT).as_posix() for p in (ROOT / "TriplePrice").glob("*.lean")}
    require(len(source_files) == 203 and source_files <= paths, "Proof directory mismatch")
    modules = {path[:-5].replace("/", ".") for path in source_files}
    imports = re.findall(r"^public import (\S+)$", read("TriplePrice.lean"), re.M)
    require(Counter(imports) == Counter(modules), "Root import mismatch")

    entries = rows("replay.tsv")
    require(Counter(e["module"] for e in entries) == Counter(modules), "Replay index mismatch")
    batches = Counter(e["batch_type"] for e in entries)
    require(batches == {"prior": 38, "new": 165}, "Unexpected batch counts")
    replay = read("verification.txt").splitlines()
    for e in entries:
        filename = e["module"].replace(".", "/") + ".lean"
        data = (ROOT / filename).read_bytes()
        require(hashlib.sha256(data).hexdigest() == e["source_sha256"], f"Replay mismatch {filename}")
        require("replaying " + e["module"] in replay, f"No replay record {filename}")

    named = [r["name"] for r in rows("declarations.tsv") if r["kind"] == "theorem"]
    audits = re.findall(r"^#print axioms (\S+)$", read("AuditAll.lean"), re.M)
    require(len(set(named)) == len(named) == 812 and Counter(named) == Counter(audits),
            "Named theorem index mismatch")
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    seen = []
    for line in read("axioms.txt").splitlines():
        match = re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]", line)
        require(match and set(match[2].split(", ")) <= permitted, f"Unexpected axiom record {line}")
        seen.append(match[1])
    require(Counter(seen) == Counter(named), "Incomplete axiom report")

    counts = read("constant-counts.txt").splitlines()
    require(counts.pop() == "OK 203 proof modules, 2275 constants, 1582 theorem constants",
            "Unexpected module report")
    triples = [line.split() for line in counts]
    require(Counter(t[0] for t in triples) == Counter(modules | {"TriplePrice"}), "Module list mismatch")
    require([sum(int(t[i]) for t in triples) for i in (1, 2)] == [2275, 1582], "Count mismatch")
    print(f"OK {len(paths)} digests, 203 source modules, 812 named theorems and saved reports", flush=True)


def compare_audit(source, report):
    proc = subprocess.run(["lean", "-j2", "-DwarningAsError=true", source], cwd=ROOT,
                          stdout=subprocess.PIPE, text=True, encoding="utf-8")
    if proc.returncode:
        raise SystemExit(proc.stdout or f"Lean failed on {source}")
    actual = Counter(line.strip() for line in proc.stdout.splitlines() if line.strip())
    expected = Counter(read(report).splitlines())
    if actual != expected:
        raise SystemExit(f"{source} changed\nmissing {expected - actual}\nextra {actual - expected}")
    print(f"OK {source} agrees with {report}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="requires built objects on LEAN_PATH")
    args = parser.parse_args()
    check_source()
    if args.lean:
        compare_audit("AuditAll.lean", "axioms.txt")
        compare_audit("AuditModules.lean", "constant-counts.txt")
