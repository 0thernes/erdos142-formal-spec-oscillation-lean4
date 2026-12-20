"""Require complete Lean output for the named proof dependencies."""
from __future__ import annotations
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])")


def check(text: str) -> None:
    expected = json.loads((ROOT / "scripts/expected_axioms.json").read_text(encoding="utf8"))
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf8"))
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if set(config["permitted_axioms"]) != allowed or len(expected) != 24:
        raise ValueError("Check comparator permissions and the 24 declaration names")
    if {name for name in expected if name.startswith("PalomarChallenge.")} != set(config["theorem_names"]):
        raise ValueError("Compared targets differ from the declaration list")
    reports = {}
    for match in REPORT.finditer(text):
        name, items = match.groups()
        deps = [item.strip() for item in items.split(",")] if items else []
        if name in reports or not set(deps) <= allowed:
            raise ValueError(f"Duplicate report or unexpected axiom for {name}")
        reports[name] = sorted(deps)
    if REPORT.sub("", text).strip():
        raise ValueError("Unexpected text in Lean output")
    if reports != {name: sorted(deps) for name, deps in expected.items()}:
        raise ValueError("Missing or changed dependency report")


if __name__ == "__main__":
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
                            cwd=ROOT, text=True, encoding="utf8", check=True, stdout=subprocess.PIPE)
    print(result.stdout, end="")
    check(result.stdout)
    print("Verified all 24 named axiom reports.")
