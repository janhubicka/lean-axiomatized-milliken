#!/usr/bin/env python3
"""Create exact-head, per-obligation evidence from a single fresh CI build."""
from pathlib import Path
import argparse
import json
import re
import subprocess

from check_axiom_report import check_report, axiom_commands

ROOT = Path(__file__).resolve().parents[1]


def run(args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--ledger", type=Path, default=ROOT / "docs/validation-tracks.json")
    ap.add_argument("--build-log", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    ledger = json.loads(args.ledger.read_text())
    head = run(["git", "rev-parse", "HEAD"])
    log = args.build_log.read_text(errors="replace")
    # The root build directory is not restored from a cache in this workflow.
    built = set(re.findall(r"\bBuilt\s+(AxiomatizedMilliken(?:\.[A-Za-z0-9_]+)*)\b", log))
    items = [i for t in ledger["tracks"] for i in t["items"]]
    configured = set(axiom_commands((ROOT / "scripts/CheckAxioms.lean").read_text()))
    completed = [i for i in items if i["status"] == "implemented"]
    for i in completed:
        if not i["module"] or not i["declarations"]:
            raise SystemExit(f"Missing proof endpoints: {i['id']}")
        if not set(i["declarations"]) <= configured:
            raise SystemExit(f"Missing full-audit declarations: {i['id']}")
    eligible = [i for i in completed if i["module"] in built]
    imports = sorted({i["module"] for i in eligible})
    declarations = sorted({d for i in eligible for d in i["declarations"]})
    audit_ok = False
    diagnostic = ""
    if declarations:
        src = "\n".join([*(f"import {m}" for m in imports),
                         *(f"#print axioms {d}" for d in declarations)]) + "\n"
        path = args.out / "TrackAxioms.lean"
        path.write_text(src)
        result = subprocess.run(["lake", "env", "lean", str(path.resolve())],
                                cwd=ROOT, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        (args.out / "track-axioms.log").write_text(result.stdout)
        try:
            if result.returncode:
                raise ValueError(f"Partial axiom audit exited {result.returncode}")
            check_report(src, result.stdout)
            audit_ok = True
        except ValueError as e:
            diagnostic = str(e)
            print(diagnostic)
    validated = {i["id"] for i in eligible} if audit_ok else set()
    summary = []
    for t in ledger["tracks"]:
        rows = t["items"]
        n = len(rows)
        imp = sum(i["status"] == "implemented" for i in rows)
        val = sum(i["id"] in validated for i in rows)
        row = dict(id=t["id"], name=t["name"], scope=t["scope"], total=n,
                   implemented=imp, validated=val,
                   implementation_pct=round(100*imp/n, 1),
                   validation_pct=round(100*val/n, 1))
        summary.append(row)
        print(f"{t['id']}: implemented {imp}/{n}, validated {val}/{n}")
    def total(scope):
        rows = [t for t in summary if scope is None or t["scope"] == scope]
        n = sum(t["total"] for t in rows)
        imp = sum(t["implemented"] for t in rows)
        val = sum(t["validated"] for t in rows)
        return dict(total=n, implemented=imp, validated=val,
                    implementation_pct=round(100*imp/n, 1),
                    validation_pct=round(100*val/n, 1))
    evidence = dict(head=head, ledger=args.ledger.name, built_modules=sorted(built),
                    audit_ok=audit_ok, diagnostic=diagnostic,
                    tracks=summary, overall=total(None),
                    validated_ids=sorted(validated))
    if any(t["scope"] == "main" for t in summary):
        evidence["main"] = total("main")
        print("Main theorem:", evidence["main"])
        print("Overall (including Ellentuck):", evidence["overall"])
    elif any(t["scope"] == "appendix" for t in summary):
        print("Aged appendix validation:", evidence["overall"])
    else:
        print("Application validation:", evidence["overall"])
    (args.out / "track-status.json").write_text(json.dumps(evidence, indent=2) + "\n")
    if diagnostic:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
