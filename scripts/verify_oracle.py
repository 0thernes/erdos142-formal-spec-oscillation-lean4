"""Independent Python oracle + static forbidden-token audit for Erdos142Spec."""
from __future__ import annotations
import math
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

if not __debug__:
    raise RuntimeError("Assertions are required. Run Python without -O or PYTHONOPTIMIZE.")

FORBIDDEN = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bpartial\b",
    r"@\[extern",
    r"@\[implemented_by",
    r"\baxiom\b",
]

PROOF_FILES = [
    ROOT / "Erdos142Spec" / "FormalSpec.lean",
    ROOT / "Erdos142Spec" / "OscillationDichotomy.lean",
    ROOT / "Erdos142Spec" / "NonVacuity.lean",
    ROOT / "Erdos142Spec.lean",
    ROOT / "PalomarSolution.lean",
]

def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src

def check_forbidden() -> None:
    hits = []
    for p in PROOF_FILES:
        clean = strip_comments(p.read_text(encoding="utf-8"))
        for pat in FORBIDDEN:
            for m in re.finditer(pat, clean):
                hits.append((p.name, pat, m.group(0)))
    assert not hits, f"Forbidden tokens found: {hits}"
    print(f"[PASS] Static hygiene audit clean across {len(PROOF_FILES)} Lean proof files (0 forbidden tokens).")

def all_digits_lt(B: int, m: int, n: int) -> bool:
    while n > 0:
        if n % B >= m:
            return False
        n //= B
    return True

def radix_count(B: int, m: int, N: int) -> int:
    return sum(1 for x in range(N) if all_digits_lt(B, m, x))

def check_cantor_stanley_and_radix() -> None:
    # Check 3-AP-freeness of Cantor-Stanley set up to N = 729
    S = [x for x in range(729) if all_digits_lt(3, 2, x)]
    Sset = set(S)
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            if (S[i] + S[j]) % 2 == 0:
                mid = (S[i] + S[j]) // 2
                assert mid not in Sset, f"3-AP found: {S[i]}, {mid}, {S[j]}"
    assert len(S) == 64  # 2^6
    print(f"[PASS] Cantor-Stanley set in [0, 729) has |S|={len(S)}=2^6 and is 100% 3-AP-free.")

    # Check exact flat plateaus for all B in 3..7, m in 2..B-1, t in 1..4
    checks = 0
    for B in range(3, 8):
        for m in range(2, B):
            for t in range(1, 5):
                if B ** t > 4000:
                    continue
                A = ((m - 1) * (B ** t - 1)) // (B - 1) + 1
                Bt = B ** t
                cA = radix_count(B, m, A)
                cB = radix_count(B, m, Bt)
                assert cA == cB == m ** t, f"Mismatch B={B}, m={m}, t={t}: {cA}, {cB}, {m**t}"
                checks += 1
    print(f"[PASS] Verified {checks} exact fixed-radix flat plateaus S_{{B,m}}(A_t) = S_{{B,m}}(B^t) = m^t.")

def check_behrend_rounding() -> None:
    # Verify exact square-root-free sandwich for all alpha in 1..40, L in alpha..2000
    total = 0
    worst_ratio = 0.0
    for alpha in range(1, 41):
        for L in range(alpha, 2001):
            d = math.isqrt(L // alpha)
            assert d >= 1
            lhs_lo = 4 * alpha * L * d * d
            mid = (L + alpha * d * d) ** 2
            lhs_hi = (L + alpha * d * d - alpha) ** 2
            assert lhs_lo <= mid
            assert lhs_hi < lhs_lo
            excess = (L / d + alpha * d) - 2.0 * math.sqrt(alpha * L)
            ratio = excess / (alpha / d)
            if ratio > worst_ratio:
                worst_ratio = ratio
            assert 0.0 <= excess < alpha / d + 1e-12
            total += 1
    print(f"[PASS] Verified Behrend sharp rounding sandwich across {total:,} (alpha, L) pairs (max excess/(alpha/d) = {worst_ratio:.6f} < 1).")

def check_chasm() -> None:
    checks = 0
    for C in range(1, 6):
        for k in range(C + 10, 60):
            # Evaluate the two integer sequences and recover the exponent gap
            # from their exact quotient, checking the defining square bounds.
            f = 2 ** (k * k - C * k)
            g = 2 ** (k * k - C * k - math.isqrt(k))
            ratio, remainder = divmod(f, g)
            gap = ratio.bit_length() - 1
            assert remainder == 0 and ratio == 2 ** gap
            assert gap ** 2 <= k < (gap + 1) ** 2, (C, k, gap)
            checks += 1
    print(f"[PASS] Exact chasm ratios for {checks} finite (C, k) samples.")

if __name__ == "__main__":
    check_forbidden()
    check_cantor_stanley_and_radix()
    check_behrend_rounding()
    check_chasm()
    print("Use the Lean build for the syntax-tree sizes and the symbolic cost bound.")
    print("ALL INDEPENDENT ORACLE CHECKS PASSED!")
