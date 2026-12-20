"""Require Lean to prove three negations and reject the corresponding false claims."""
from __future__ import annotations
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

TESTS = [
    ("false_bitlen_bound", """
import Erdos142Spec
theorem bad1 : Erdos142Spec.bitLen 8 = 3 := by decide
"""),
    ("false_cantor_stanley_growth", """
import Erdos142Spec
theorem bad2 : Erdos142Spec.radixCount 3 2 (by decide) 9 = 5 := by decide
"""),
    ("false_behrend_zero_excess", """
import Erdos142Spec
theorem bad3 : (100 + 3 * 5 ^ 2) ^ 2 < 4 * 3 * 100 * 5 ^ 2 := by decide
"""),
]

def check(path: Path, source: str, negative: bool) -> None:
    path.write_text(source, encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", str(path)], cwd=ROOT,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8"
    )
    if negative:
        diagnostics = re.findall(r"(?m)^.*?:([0-9]+):[0-9]+: error: (.*)$", proc.stdout)
        if (proc.returncode != 1 or [int(line) for line, _ in diagnostics] != [3, 4, 5]
                or any(msg != "Tactic `decide` proved that the proposition" for _, msg in diagnostics)
                or len(re.findall(r"(?m)^is false$", proc.stdout)) != 3):
            raise RuntimeError(f"Expected three false decide goals, got:\n{proc.stdout}")
    elif proc.returncode != 0:
        raise RuntimeError(f"Control theorems failed:\n{proc.stdout}")

def main() -> None:
    with tempfile.TemporaryDirectory(dir=ROOT) as td:
        header = "import Erdos142Spec\n\n"
        props = [code.split(" : ", 1)[1].split(" := by", 1)[0] for _, code in TESTS]
        check(Path(td) / "Controls.lean", header + "".join(
            f"example : ¬ ({prop}) := by decide\n" for prop in props), False)
        check(Path(td) / "Rejected.lean", header + "".join(
            f"example : {prop} := by decide\n" for prop in props), True)
        for name, _ in TESTS:
            print(f"[PASS] Lean proved the negation and rejected `{name}`.")
    print("ALL 3 NEGATIVE TAMPER TESTS PASSED!")

if __name__ == "__main__":
    main()
