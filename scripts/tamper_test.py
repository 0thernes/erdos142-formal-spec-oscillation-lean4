"""Negative tamper test: verify Lean 4.35.0 kernel rejects 3 deliberately false claims."""
from __future__ import annotations
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
LEAN_LIB = ROOT / ".lake" / "build" / "lib" / "lean"
STD_LIB = TOOLCHAIN_BIN.parent / "lib" / "lean"

env = os.environ.copy()
env["PATH"] = f"{TOOLCHAIN_BIN};{env.get('PATH', '')}"
env["LEAN_PATH"] = f"{LEAN_LIB};{STD_LIB}"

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

def main() -> None:
    with tempfile.TemporaryDirectory() as td:
        for name, code in TESTS:
            f = Path(td) / f"{name}.lean"
            f.write_text(code, encoding="utf-8")
            proc = subprocess.run([str(TOOLCHAIN_BIN / "lean.exe"), str(f)], env=env, capture_output=True, text=True)
            assert proc.returncode != 0, f"TAMPER TEST FAILED: kernel unexpectedly accepted {name}!"
            print(f"[PASS] Kernel rejected false theorem `{name}` (exit {proc.returncode}).")
    print("ALL 3 NEGATIVE TAMPER TESTS PASSED!")

if __name__ == "__main__":
    main()
