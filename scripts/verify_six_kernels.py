"""Optional checker runs. Three Lean modes share the same kernel."""
from __future__ import annotations
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def require_report(tool: str, output: str) -> None:
    count = r"(?:[1-9]\d*|[1-9]\d{0,2}(?:,\d{3})+)"
    pattern = (rf"Checked {count} declarations with (?:no|0) (?:typechecker )?errors\.?"
               if tool == "nanoda_bin" else rf"accepted {count} declarations \(--verified\)\.?")
    # Some builds prepend the binary's own name to the verdict.
    pattern = rf"(?:{re.escape(tool)}:\s*)?{pattern}"
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    if not lines or not re.fullmatch(pattern, lines[-1], re.IGNORECASE):
        raise ValueError(f"No recognized success report from {tool}")


def run(*args: str, report: bool = False) -> None:
    result = subprocess.run(["lake", "env", *args], cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf8")
    print(result.stdout, end="")
    result.check_returncode()
    if report:
        require_report(args[0], result.stdout)


def main() -> None:
    subprocess.run(["lake", "build", "Erdos142Spec", "PalomarSolution", "VerifyAxioms"],
                   cwd=ROOT, check=True)
    run("leanchecker", "--fresh", "Erdos142Spec")
    run("leanchecker", "--fresh", "PalomarSolution")
    run("leanchecker-paranoid", "--fresh", "PalomarSolution")
    subprocess.run([sys.executable, "-B", "scripts/check_axioms.py"], cwd=ROOT, check=True)
    # Export the named proof closures. A whole-environment export includes
    # unrelated declarations from Lean's prelude, including sorryAx.
    names = json.loads((ROOT / "scripts/expected_axioms.json").read_text(encoding="utf8"))
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as work:
        export = Path(work) / "VerifyAxioms.export"
        with export.open("wb") as target:
            subprocess.run(["lake", "env", "leanexport", "VerifyAxioms", "--", *names],
                           cwd=ROOT, stdout=target, check=True)
        if export.stat().st_size == 0:
            raise ValueError("Empty Lean export")
        for tool in ("con-leche", "con-ron"):
            run(tool, "--verified", str(export), report=True)
        config = Path(work) / "nanoda.json"
        # Nanoda 0.4.19 opens an existing file for pretty-printed declarations.
        printed = Path(work) / "targets.txt"
        printed.touch()
        config.write_text(json.dumps({
            "export_file_path": str(export), "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True, "nat_extension": True,
            "string_extension": True, "pp_declars": list(names), "pp_output_path": str(printed),
            "print_success_message": True,
        }), encoding="utf8")
        run("nanoda_bin", str(config), report=True)
        text = printed.read_text(encoding="utf8")
        for name in names:
            if not re.search(rf"^theorem {re.escape(name)}(?=\s|$)", text, re.MULTILINE):
                raise ValueError(f"Missing declaration from nanoda output: {name}")
    print(f"External checks accepted the dependency closure of {len(names)} named declarations.")


if __name__ == "__main__":
    main()
