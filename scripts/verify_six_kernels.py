"""Optional checker runs. Three Lean modes share the same kernel."""
from __future__ import annotations
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def require_report(tool: str, output: str) -> None:
    count = r"(?:[1-9]\d*|[1-9]\d{0,2}(?:,\d{3})+)"
    pattern = (rf"Checked {count} declarations with (?:no|0) typechecker errors\.?"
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
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as work:
        export = Path(work) / "PalomarSolution.export"
        with export.open("wb") as target:
            subprocess.run(["lake", "env", "leanexport", "PalomarSolution"],
                           cwd=ROOT, stdout=target, check=True)
        if export.stat().st_size == 0:
            raise ValueError("Empty Lean export")
        for tool in ("con-leche", "con-ron"):
            run(tool, "--verified", str(export), report=True)
        config = Path(work) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(export), "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True, "nat_extension": True,
            "string_extension": True, "pp_decl_names": False, "print_success_message": True,
        }), encoding="utf8")
        run("nanoda_bin", str(config), report=True)
    print("External checks accepted the PalomarSolution export.")


if __name__ == "__main__":
    main()
