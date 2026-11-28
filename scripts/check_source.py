#!/usr/bin/env python3
"""Fail closed on unfinished proofs or untracked dependency revisions."""
from pathlib import Path
import json, re, subprocess
from check_axiom_report import lexical_code
root = Path(__file__).resolve().parents[1]
bad = re.compile(r"(?<![\w'])(?:sorryAx|sorry|admit|axiom|constant|opaque|unsafe|native_decide|ofReduceBool|ofReduceNat|skipKernelTC|trustCompiler|implemented_by|extern|csimp)(?![\w'])")
files = [root / "AxiomatizedMilliken.lean", *sorted((root / "AxiomatizedMilliken").rglob("*.lean"))]
for f in files:
    match = bad.search(lexical_code(f.read_text(), mask_literals=True))
    if match:
        raise SystemExit(f"{f}: forbidden token {match.group()}")
# Reject orphan project modules: leanchecker on the umbrella can only replay
# modules reachable through imports. Source hygiene alone would not detect
# an unused file that failed to elaborate. Imports are read outside comments.
modules = {".".join(f.relative_to(root).with_suffix("").parts): f for f in files}
imports = {}
for name, path in modules.items():
    src = lexical_code(path.read_text(), mask_literals=True)
    imports[name] = set(re.findall(
        r"(?m)^\s*import\s+(AxiomatizedMilliken(?:\.[A-Za-z0-9_]+)*)\b", src))
    missing = imports[name] - modules.keys()
    if missing:
        raise SystemExit(f"{name}: missing local imports {sorted(missing)}")
reachable = set()
todo = ["AxiomatizedMilliken"]
while todo:
    name = todo.pop()
    if name not in reachable:
        reachable.add(name)
        todo.extend(imports[name] - reachable)
orphans = set(modules) - reachable
if orphans:
    raise SystemExit(f"Project modules outside the umbrella: {sorted(orphans)}")
print(f"All {len(modules)} project modules are reachable from the umbrella.")
manifest = json.loads((root / "lake-manifest.json").read_text())
for p in manifest["packages"]:
    d = root / manifest["packagesDir"] / p["name"].strip("«»")
    sha = subprocess.check_output(["git", "-C", str(d), "rev-parse", "HEAD"], text=True).strip()
    if sha != p["rev"]:
        raise SystemExit(f"Pin mismatch: {d}: {sha} != {p['rev']}")
    if subprocess.check_output(["git", "-C", str(d), "status", "--porcelain",
                                "--untracked-files=no"], text=True).strip():
        raise SystemExit(f"Modified tracked dependency source: {d}")
print(f"Source check passed ({len(files)} project modules); dependency pins matched.")
