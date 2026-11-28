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
