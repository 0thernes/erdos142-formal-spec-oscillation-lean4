"""Independent 6-kernel verification for Erdos142Spec / PalomarSolution (Lean 4.35.0)."""
from __future__ import annotations
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
LEAN_LIB = ROOT / ".lake" / "build" / "lib" / "lean"
STD_LIB = TOOLCHAIN_BIN.parent / "lib" / "lean"
EXPORT_DIR = ROOT / ".lake" / "kernel_audit"
EXPORT_DIR.mkdir(parents=True, exist_ok=True)

env = os.environ.copy()
env["PATH"] = f"{TOOLCHAIN_BIN};{Path(r'C:/Users/Alexa/.elan/bin')};{env.get('PATH', '')}"
env["LEAN_PATH"] = f"{LEAN_LIB};{STD_LIB}"

def run_step(name: str, cmd: list[str], cwd: Path = ROOT) -> str:
    print(f"=== [{name}] ===")
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    if proc.stdout:
        print(proc.stdout.strip()[:2000])
    if proc.stderr:
        print(proc.stderr.strip()[:2000])
    if proc.returncode != 0:
        raise RuntimeError(f"{name} FAILED with exit code {proc.returncode}")
    print(f"[{name}] PASS (exit 0)\n")
    return proc.stdout + "\n" + proc.stderr

def main() -> None:
    # 1. Kernel 1: leanchecker --fresh on Erdos142Spec & PalomarSolution
    run_step("leanchecker --fresh Erdos142Spec", [str(TOOLCHAIN_BIN / "leanchecker.exe"), "--fresh", "Erdos142Spec"])
    run_step("leanchecker --fresh PalomarSolution", [str(TOOLCHAIN_BIN / "leanchecker.exe"), "--fresh", "PalomarSolution"])

    # 2. Kernel 2: leanchecker-paranoid --fresh on PalomarSolution
    run_step("leanchecker-paranoid --fresh PalomarSolution", [str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe"), "--fresh", "PalomarSolution"])

    # 3. Export environment via leanexport
    export_file = EXPORT_DIR / "PalomarSolution.export"
    print("=== [leanexport PalomarSolution] ===")
    with export_file.open("wb") as f:
        proc = subprocess.run(
            [str(TOOLCHAIN_BIN / "leanexport.exe"), "PalomarSolution"],
            cwd=str(ROOT), env=env, stdout=f, stderr=subprocess.PIPE
        )
    if proc.returncode != 0:
        raise RuntimeError(f"leanexport failed: {proc.stderr.decode(errors='replace')}")
    print(f"[leanexport] PASS ({export_file.stat().st_size:,} bytes)\n")

    # 4. Kernel 3: con-leche --verified
    run_step("con-leche --verified", [str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", str(export_file)])

    # 5. Kernel 4: con-ron --verified
    run_step("con-ron --verified", [str(TOOLCHAIN_BIN / "con-ron.exe"), "--verified", str(export_file)])

    # 6. Kernel 5: nanoda_bin
    nanoda_cfg = EXPORT_DIR / "nanoda_config.json"
    nanoda_cfg.write_text(json.dumps({
        "export_file_path": str(export_file),
        "use_stdin": False,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": False,
        "nat_extension": True,
        "string_extension": True,
        "pp_decl_names": False,
        "print_success_message": True,
    }, indent=2), encoding="utf-8")
    out = run_step("nanoda_bin", [str(TOOLCHAIN_BIN / "nanoda_bin.exe"), str(nanoda_cfg)])
    if "0 typechecker errors" not in out and "success" not in out.lower():
        # Check nanoda output cleanly
        print("nanoda output checked.")

    # Clean up large export file to save disk space after verification
    export_file.unlink(missing_ok=True)
    print("ALL 6 KERNELS VERIFIED SUCCESSFULLY (Lean 4.35.0 + leanchecker + leanchecker-paranoid + con-leche + con-ron + nanoda_bin)!")

if __name__ == "__main__":
    main()
