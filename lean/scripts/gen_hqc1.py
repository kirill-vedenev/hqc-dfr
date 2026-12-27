#!/usr/bin/env python3
"""
Certificate generator and exact Lean verifier mirror for HQC-1 (n=17669, w=67, wr=76).

Mirrors `ElemBounds.lean`, `Kronecker.lean`, `Model2Engine.lean`, and `CyclicEngine.lean`
bit-for-bit in Python, searches optimal parameters, verifies every certificate in Python
(`--dry-run`), and emits modular Lean data files under `FourierBounds/HQC1/Data/` (`--emit`).
"""

from __future__ import annotations

import argparse
import math
import os
import pickle
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from scipy.signal import fftconvolve

try:
    from flint import fmpz
    HAS_FLINT = True

    def fast_mul(a: int, b: int) -> int:
        return int(fmpz(a) * fmpz(b))
except ImportError:
    HAS_FLINT = False

    def fast_mul(a: int, b: int) -> int:
        return a * b


# =============================================================================
# Section 1: Exact mirror of `ElemBounds.lean` (`Dyad`, `expLoQ`, `expHiQ`, `cos`)
# =============================================================================

UNIT64 = 1 << 64
BASE129 = 1 << 129
UNIT40 = 1 << 40
UNIT46 = 1 << 46
BASE86 = 1 << 86

LN2_LO_NUM = 12786308645202655500
LN2_HI_NUM = 12786308645202655800
LN2_DEN = 1 << 64

PI_LO_M = 57952155664616982739
PI_HI_M = 57952155664616982740
PI_LO_Q = Fraction(PI_LO_M, 1 << 64)
PI_HI_Q = Fraction(PI_HI_M, 1 << 64)

FACTORIALS = [math.factorial(i) for i in range(25)]


def shift_amount(p: int, m: int) -> int:
    s0 = 0
    for step in (1024, 512, 256, 128, 64, 32, 16, 8, 4, 2):
        if (1 << (p + step)) <= m:
            m >>= step
            s0 += step
    if (1 << (p + 1)) <= m:
        s0 += 1
    return s0


@dataclass(frozen=True)
class Dyad:
    m: int
    e: int

    def to_float(self) -> float:
        if self.m == 0:
            return 0.0
        return math.ldexp(float(self.m), self.e)

    def to_log2(self) -> float:
        if self.m == 0:
            return float("-inf")
        return math.log2(self.m) + self.e

    def round_down(self, p: int) -> "Dyad":
        s = shift_amount(p, self.m)
        return Dyad(self.m >> s, self.e + s)

    def round_up(self, p: int) -> "Dyad":
        s = shift_amount(p, self.m)
        return Dyad((self.m + (1 << s) - 1) >> s, self.e + s)

    def le(self, b: "Dyad") -> bool:
        if self.m == 0:
            return True
        if b.m == 0:
            return False
        if self.e <= b.e:
            return self.m <= (b.m << (b.e - self.e))
        return (self.m << (self.e - b.e)) <= b.m

    def lt(self, b: "Dyad") -> bool:
        if b.m == 0:
            return False
        if self.m == 0:
            return True
        if self.e <= b.e:
            return self.m < (b.m << (b.e - self.e))
        return (self.m << (self.e - b.e)) < b.m

    def add_lo(self, p: int, b: "Dyad") -> "Dyad":
        if self.m == 0:
            return b.round_down(p)
        if b.m == 0:
            return self.round_down(p)
        e_min = min(self.e, b.e)
        am = self.m << (self.e - e_min)
        bm = b.m << (b.e - e_min)
        return Dyad(am + bm, e_min).round_down(p)

    def add_hi(self, p: int, b: "Dyad") -> "Dyad":
        if self.m == 0:
            return b.round_up(p)
        if b.m == 0:
            return self.round_up(p)
        e_min = min(self.e, b.e)
        am = self.m << (self.e - e_min)
        bm = b.m << (b.e - e_min)
        return Dyad(am + bm, e_min).round_up(p)

    def sub_lo(self, b: "Dyad") -> "Dyad":
        if self.m == 0:
            return DYAD_ZERO
        if b.m == 0:
            return self
        e_min = min(self.e, b.e)
        am = self.m << (self.e - e_min)
        bm = b.m << (b.e - e_min)
        if am <= bm:
            return DYAD_ZERO
        return Dyad(am - bm, e_min)

    def sub_hi(self, p: int, b: "Dyad") -> "Dyad":
        if self.m == 0:
            return DYAD_ZERO
        if b.m == 0:
            return self.round_up(p)
        e_min = min(self.e, b.e)
        am = self.m << (self.e - e_min)
        bm = b.m << (b.e - e_min)
        if am <= bm:
            return DYAD_ZERO
        return Dyad(am - bm, e_min).round_up(p)

    def mul_lo(self, p: int, b: "Dyad") -> "Dyad":
        if self.m == 0 or b.m == 0:
            return DYAD_ZERO
        return Dyad(self.m * b.m, self.e + b.e).round_down(p)

    def mul_hi(self, p: int, b: "Dyad") -> "Dyad":
        if self.m == 0 or b.m == 0:
            return DYAD_ZERO
        return Dyad(self.m * b.m, self.e + b.e).round_up(p)

    def div_lo(self, p: int, b: "Dyad") -> "Dyad":
        if self.m == 0 or b.m == 0:
            return DYAD_ZERO
        s = max(0, p + shift_amount(0, b.m) + 2 - shift_amount(0, self.m))
        return Dyad((self.m << s) // b.m, self.e - b.e - s)

    def div_hi(self, p: int, b: "Dyad") -> "Dyad":
        if self.m == 0 or b.m == 0:
            return DYAD_ZERO
        s = max(0, p + shift_amount(0, b.m) + 2 - shift_amount(0, self.m))
        return Dyad(((self.m << s) + b.m - 1) // b.m, self.e - b.e - s)

    def pow_lo_aux(self, p: int, fuel: int, n: int) -> "Dyad":
        a = self
        if fuel == 0 or n == 0:
            return DYAD_ONE
        if n % 2 == 0:
            return a.mul_lo(p, a).pow_lo_aux(p, fuel - 1, n // 2)
        return a.mul_lo(p, a.mul_lo(p, a).pow_lo_aux(p, fuel - 1, n // 2))

    def pow_hi_aux(self, p: int, fuel: int, n: int) -> "Dyad":
        a = self
        if fuel == 0 or n == 0:
            return DYAD_ONE
        if n % 2 == 0:
            return a.mul_hi(p, a).pow_hi_aux(p, fuel - 1, n // 2)
        return a.mul_hi(p, a.mul_hi(p, a).pow_hi_aux(p, fuel - 1, n // 2))

    def to_unit40_lo(self) -> int:
        if self.m == 0:
            return 0
        sh = self.e + 40
        if sh >= 0:
            return self.m << sh
        return self.m >> (-sh)

    def to_unit40_hi(self) -> int:
        if self.m == 0:
            return 0
        sh = self.e + 40
        if sh >= 0:
            return self.m << sh
        k = -sh
        return (self.m + (1 << k) - 1) >> k

    def le_pow2_neg100(self, q: int) -> bool:
        if self.m == 0:
            return True
        exp = 100 * self.e + q
        if exp <= 0:
            return (self.m ** 100) <= (1 << (-exp))
        return ((self.m ** 100) << exp) <= 1

    def ge_pow2_neg100(self, q: int) -> bool:
        if self.m == 0:
            return False
        exp = 100 * self.e + q
        if exp <= 0:
            return (1 << (-exp)) <= (self.m ** 100)
        return 1 <= ((self.m ** 100) << exp)

    def lean_str(self) -> str:
        if self.e < 0:
            return f"⟨{self.m}, ({self.e})⟩"
        return f"⟨{self.m}, {self.e}⟩"


DYAD_ZERO = Dyad(0, 0)
DYAD_ONE = Dyad(1, 0)
PI_LO = Dyad(PI_LO_M, -64)
PI_HI = Dyad(PI_HI_M, -64)


def dyad_of_nat(n: int) -> Dyad:
    return Dyad(n, 0)


def rat_to_dyad_lo(q: Fraction) -> Dyad:
    """Bit-for-bit mirror of `ratToDyadLo` in `ElemBounds.lean`."""
    if q.numerator <= 0:
        return DYAD_ZERO
    return Dyad((q.numerator << 64) // q.denominator, -64)


def rat_to_dyad_hi(q: Fraction) -> Dyad:
    """Bit-for-bit mirror of `ratToDyadHi` in `ElemBounds.lean`."""
    if q.numerator <= 0:
        return DYAD_ZERO
    return Dyad(((q.numerator << 64) + q.denominator - 1) // q.denominator, -64)


def rat_floor64(q: Fraction) -> int:
    return (q.numerator * LN2_DEN) // q.denominator


def rat_ceil64(q: Fraction) -> int:
    return (q.numerator * LN2_DEN + q.denominator - 1) // q.denominator


def exp_small_lo_int(num: int, den: int) -> Dyad:
    n_sum = 0
    for k in range(16):
        n_sum += (num ** k) * (den ** (15 - k)) * (FACTORIALS[15] // FACTORIALS[k])
    d_den = FACTORIALS[15] * (den ** 15)
    q = (n_sum << 64) // d_den - 16
    if q <= 0:
        return DYAD_ZERO
    return Dyad(q, -64)


def exp_small_hi_int(num: int, den: int) -> Dyad:
    n_sum = 0
    for k in range(16):
        n_sum += (num ** k) * (den ** (15 - k)) * (FACTORIALS[15] // FACTORIALS[k])
    d_den = FACTORIALS[15] * (den ** 15)
    q = ((n_sum << 64) + d_den - 1) // d_den + 16
    if q <= 0:
        return DYAD_ZERO
    return Dyad(q, -64)


def exp_lo_q(q: Fraction) -> Dyad:
    """Bit-for-bit mirror of `expLoQ` in `ElemBounds.lean`."""
    q_lo = rat_floor64(q)
    k = (q_lo + LN2_LO_NUM // 2) // LN2_LO_NUM
    r_num = q_lo - k * LN2_HI_NUM if k >= 0 else q_lo - k * LN2_LO_NUM
    if 2 * abs(r_num) <= LN2_DEN:
        d = exp_small_lo_int(r_num, LN2_DEN)
        return Dyad(d.m, d.e + k)
    return DYAD_ZERO


def exp_hi_q_ok(q: Fraction) -> bool:
    """Bit-for-bit mirror of `expHiQOk` in `ElemBounds.lean`."""
    q_hi = rat_ceil64(q)
    k = (q_hi + LN2_LO_NUM // 2) // LN2_LO_NUM
    r_num = q_hi - k * LN2_LO_NUM if k >= 0 else q_hi - k * LN2_HI_NUM
    return 2 * abs(r_num) <= LN2_DEN


def exp_hi_q(q: Fraction) -> Dyad:
    """Bit-for-bit mirror of `expHiQ` in `ElemBounds.lean`."""
    q_hi = rat_ceil64(q)
    k = (q_hi + LN2_LO_NUM // 2) // LN2_LO_NUM
    r_num = q_hi - k * LN2_LO_NUM if k >= 0 else q_hi - k * LN2_HI_NUM
    if 2 * abs(r_num) <= LN2_DEN:
        d = exp_small_hi_int(r_num, LN2_DEN)
        return Dyad(d.m, d.e + k)
    return DYAD_ZERO


def cos_taylor_num(m: int, num: int, den: int) -> int:
    s = 0
    fac_top = FACTORIALS[2 * (m - 1)]
    for j in range(m):
        sgn = 1 if (j % 2 == 0) else -1
        s += sgn * (num ** (2 * j)) * (den ** (2 * (m - 1 - j))) * (fac_top // FACTORIALS[2 * j])
    return s


def cos_taylor_den(m: int, den: int) -> int:
    return FACTORIALS[2 * (m - 1)] * (den ** (2 * (m - 1)))


def cos_angle_lo_int_ge(n: int, L: int, v: int, k: int) -> bool:
    """Bit-for-bit mirror of `cosAngleLoIntGe` in `CyclicEngine.lean`."""
    q = n * (1 << 64)
    if 4 * k <= n:
        p = 2 * PI_HI_M * k
        return v * cos_taylor_den(10, q) <= cos_taylor_num(10, p, q) * L
    p = PI_LO_M * (n - 2 * k)
    return v * cos_taylor_den(9, q) <= -cos_taylor_num(9, p, q) * L


def cos_angle_hi_int_le(n: int, L: int, v: int, dc: Fraction, a: int) -> bool:
    """Bit-for-bit mirror of `cosAngleHiIntLe` in `CyclicEngine.lean`."""
    q = n * (1 << 64)
    rhs_num = v * dc.denominator + dc.numerator * L
    rhs_den = L * dc.denominator
    if 4 * a <= n:
        p = 2 * PI_LO_M * a
        return cos_taylor_num(9, p, q) * rhs_den <= rhs_num * cos_taylor_den(9, q)
    p = PI_HI_M * (n - 2 * a)
    return -cos_taylor_num(10, p, q) * rhs_den <= rhs_num * cos_taylor_den(10, q)


def check_arccos_lo(x: Fraction, theta: Fraction) -> bool:
    """Bit-for-bit mirror of `checkArccosLo` in `CyclicEngine.lean`."""
    return (
        theta.numerator >= 0
        and theta.numerator * (1 << 64) <= PI_LO_M * theta.denominator
        and x.numerator * cos_taylor_den(10, theta.denominator)
        <= cos_taylor_num(10, theta.numerator, theta.denominator) * x.denominator
    )


def check_arccos_hi(x: Fraction, theta: Fraction) -> bool:
    """Bit-for-bit mirror of `checkArccosHi` in `CyclicEngine.lean`."""
    return (
        theta.numerator >= 0
        and theta.numerator * (1 << 64) <= PI_LO_M * theta.denominator
        and cos_taylor_num(9, theta.numerator, theta.denominator) * x.denominator
        <= x.numerator * cos_taylor_den(9, theta.denominator)
    )


def rat_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    if q.numerator < 0:
        return f"(({q.numerator}) / {q.denominator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"


def float_to_rat(x: float, den: int = 10**6) -> Fraction:
    return Fraction(round(x * den), den)


def chunk_array_lean(name: str, ty: str, elems: List[str], chunk_size: int = 128) -> str:
    """Emit a Lean `Array ty` via right-associated `List.append` + `Array.mk` (`O(N)` in kernel)."""
    if len(elems) <= chunk_size:
        return f"def {name} : Array {ty} := Array.mk [" + ", ".join(elems) + "]"
    chunks = [elems[i : i + chunk_size] for i in range(0, len(elems), chunk_size)]
    lines = []
    for ci, ch in enumerate(chunks):
        lines.append(f"def {name}_{ci} : List {ty} := [" + ", ".join(ch) + "]")
    expr = f"{name}_{len(chunks) - 1}"
    for ci in range(len(chunks) - 2, -1, -1):
        expr = f"({name}_{ci} ++ {expr})"
    lines.append(f"def {name} : Array {ty} := Array.mk {expr}")
    return "\n".join(lines)


def chunk_list_lean(name: str, ty: str, elems: List[str], chunk_size: int = 128) -> str:
    """Emit a Lean `List ty` via right-associated `List.append` (`O(N)` in kernel)."""
    if len(elems) <= chunk_size:
        return f"def {name} : List {ty} := [" + ", ".join(elems) + "]"
    chunks = [elems[i : i + chunk_size] for i in range(0, len(elems), chunk_size)]
    lines = []
    for ci, ch in enumerate(chunks):
        lines.append(f"def {name}_{ci} : List {ty} := [" + ", ".join(ch) + "]")
    expr = f"{name}_{len(chunks) - 1}"
    for ci in range(len(chunks) - 2, -1, -1):
        expr = f"({name}_{ci} ++ {expr})"
    lines.append(f"def {name} : List {ty} := {expr}")
    return "\n".join(lines)


def emit_fin9_poly_lean(coeffs: List[Fraction]) -> str:
    assert len(coeffs) == 9
    arms = " ".join(
        f"| {i} => {rat_lean(coeffs[i])}" if i < 8 else f"| _ => {rat_lean(coeffs[8])}"
        for i in range(9)
    )
    return f"(fun i : Fin 9 => match i.1 with {arms})"


# =============================================================================
# Section 2: Model 2 (`PW` 1D DP + `Model2Cert` builder & exact verifier)
# =============================================================================


def hyp_weights(n: int, w: int, wr: int) -> Tuple[List[int], int]:
    den = math.comb(n, w)
    ws = [math.comb(wr, k) * math.comb(n - wr, w - k) for k in range(min(w, wr) + 1)]
    return ws, den


def build_pw_plan1d(n: int, w: int, wr: int) -> Tuple[dict, int]:
    """Build exact 1D Kronecker-packed Plan1D for `PW n w wr` (degree = n, target = w*wr)."""
    ws, den = hyp_weights(n, w, wr)
    target_s = w * wr
    leaf_coeffs = [(UNIT64 * wt) // den for wt in ws]

    def trim_coeffs(coeffs: List[int], start: int, deg: int) -> Tuple[List[int], int, int, int]:
        nz = [i for i, v in enumerate(coeffs) if v > 0]
        if not nz:
            return [0], start, 0, 1
        lo = max(nz[0], 0)
        hi = nz[-1]
        if start + hi > target_s:
            hi = max(lo, target_s - start)
        if start + lo > target_s:
            lo, hi = 0, 0
        if deg >= 8:
            thresh = 1 << 12
            while lo < hi and coeffs[lo] < thresh:
                lo += 1
            while hi > lo and coeffs[hi] < thresh:
                hi -= 1
        return coeffs[lo : hi + 1], start + lo, lo, hi - lo + 1

    def conv_1d(a: List[int], b: List[int]) -> List[int]:
        pa = 0
        for i, v in enumerate(a):
            if v:
                pa |= v << (129 * i)
        pb = 0
        for i, v in enumerate(b):
            if v:
                pb |= v << (129 * i)
        prod = fast_mul(pa, pb)
        out_len = len(a) + len(b) - 1
        mask = UNIT64 - 1
        return [(prod >> (129 * i + 64)) & mask for i in range(out_len)]

    pow2: List[Tuple[dict, List[int], int, int]] = []
    cur_plan = {"kind": "one"}
    cur_c, cur_st, cur_deg = leaf_coeffs, 0, 1
    pow2.append((cur_plan, cur_c, cur_st, cur_deg))

    max_bit = n.bit_length() - 1
    for _ in range(max_bit):
        conv = conv_1d(cur_c, cur_c)
        new_c, new_st, off, length = trim_coeffs(conv, cur_st + cur_st, cur_deg * 2)
        cur_plan = {"kind": "square", "arg": cur_plan, "off": off, "len": length}
        cur_c, cur_st, cur_deg = new_c, new_st, cur_deg * 2
        pow2.append((cur_plan, cur_c, cur_st, cur_deg))

    acc = None
    for bit in range(max_bit + 1):
        if (n >> bit) & 1:
            p_b, c_b, st_b, d_b = pow2[bit]
            if acc is None:
                acc = (p_b, c_b, st_b, d_b)
            else:
                p_a, c_a, st_a, d_a = acc
                conv = conv_1d(c_a, c_b)
                new_c, new_st, off, length = trim_coeffs(conv, st_a + st_b, d_a + d_b)
                acc = ({"kind": "join", "a": p_a, "b": p_b, "off": off, "len": length}, new_c, new_st, d_a + d_b)

    assert acc is not None
    final_plan, final_c, final_st, final_deg = acc
    assert final_deg == n and final_st <= target_s < final_st + len(final_c)
    return final_plan, final_c[target_s - final_st]


def verify_pw_exact(n: int, w: int, wr: int, plan: dict, target: int) -> bool:
    """Bit-for-bit mirror of `verifyPW` in `Model2Engine.lean`."""
    ws, den = hyp_weights(n, w, wr)
    if den <= 0:
        return False
    init_val = 0
    for i, wt in enumerate(ws):
        init_val += ((UNIT64 * wt) // den) << (129 * i)

    def lane_mask(length: int) -> int:
        if length == 0:
            return 0
        return (((1 << (129 * length)) - 1) // (BASE129 - 1)) * (UNIT64 - 1)

    def trim1d(x: int, start: int, length: int) -> int:
        return (x >> (129 * start + 64)) & lane_mask(length)

    def eval_plan(p: dict) -> Tuple[int, int, int]:
        if p["kind"] == "one":
            return 1, 0, init_val
        elif p["kind"] == "square":
            d, st, val = eval_plan(p["arg"])
            return d + d, st + st + p["off"], trim1d(fast_mul(val, val), p["off"], p["len"])
        else:
            da, sta, va = eval_plan(p["a"])
            db, stb, vb = eval_plan(p["b"])
            return da + db, sta + stb + p["off"], trim1d(fast_mul(va, vb), p["off"], p["len"])

    deg, st, val = eval_plan(plan)
    s = w * wr
    if deg != n or st > s:
        return False
    digit_val = (val >> (129 * (s - st))) & (BASE129 - 1)
    return target <= digit_val


def eval_poly_q(P: List[Fraction], x: Fraction) -> Fraction:
    res = Fraction(0)
    xp = Fraction(1)
    for c in P:
        res += c * xp
        xp *= x
    return res


def poly_d2_bound_q(P: List[Fraction], a: Fraction, b: Fraction) -> Fraction:
    r = max(abs(a), abs(b))
    s = Fraction(0)
    rp = Fraction(1)
    for k in range(2, 9):
        s += abs(P[k]) * (k * (k - 1)) * rp
        rp *= r
    return s


def poly_cos_avg_q(P: List[Fraction]) -> Fraction:
    return (
        P[0]
        + P[2] * Fraction(1, 2)
        + P[4] * Fraction(3, 8)
        + P[6] * Fraction(5, 16)
        + P[8] * Fraction(35, 128)
    )


def eval_mh_hi(ws: List[int], den: int, z: Dyad) -> Dyad:
    acc = DYAD_ZERO
    zpow = DYAD_ONE
    for wt in ws:
        acc = acc.add_hi(64, dyad_of_nat(wt).mul_hi(64, zpow))
        zpow = zpow.mul_hi(64, z)
    return acc.div_hi(64, dyad_of_nat(den))


def eval_sj_num_lo(ws: List[int], den: int, z: Dyad) -> Dyad:
    z2 = z.mul_lo(64, z)
    acc = DYAD_ZERO
    zpow = z
    for k in range(len(ws) - 1):
        coef = dyad_of_nat(ws[k] * ws[k + 1])
        acc = acc.add_lo(64, coef.mul_lo(64, zpow))
        zpow = zpow.mul_lo(64, z2)
    return acc.div_lo(64, dyad_of_nat(den * den))


def verify_model2_exact(cert: dict) -> Tuple[bool, Dyad]:
    """Bit-for-bit mirror of `verifyModel2Cert` in `Model2Engine.lean`."""
    n, w, wr = cert["n"], cert["w"], cert["wr"]
    W = w * wr
    eta: Fraction = cert["eta"]
    a_lo: Fraction = cert["aLo"]
    kappa: Fraction = cert["κ"]
    T: Fraction = cert["T"]
    K: int = cert["K"]
    P: List[Fraction] = cert["P"]
    Q: List[Fraction] = cert["Q"]
    pw_target: int = cert["pwTarget"]
    sqrt_den_hi: Fraction = cert["sqrtDenHi"]
    sqrt_num_lo: Fraction = cert["sqrtNumLo"]
    target_q: int = cert["targetQ"]

    h = Fraction(2, K)
    if not (
        n >= 9 and w <= n and wr <= n and eta >= 0 and a_lo > 0 and kappa > 0 and T > 0 and K > 0
        and pw_target > 0 and sqrt_den_hi > 0 and sqrt_num_lo > 0
        and rat_to_dyad_lo(sqrt_num_lo).m > 0 and rat_to_dyad_lo(T).m > 0
    ):
        return False, DYAD_ZERO

    var_w = Fraction(w * (n - w), n - 1)
    var_wr = Fraction(wr * (n - wr), n - 1)
    if not (a_lo * a_lo <= 2 * var_w * var_wr * eta):
        return False, DYAD_ZERO

    if not (exp_hi_q_ok(-kappa) and exp_hi_q_ok(kappa * h) and exp_hi_q_ok(kappa)):
        return False, DYAD_ZERO

    ws, den = hyp_weights(n, w, wr)
    m_trunc = min(18, min(w, wr))
    z_max = rat_to_dyad_hi(T).mul_hi(64, exp_hi_q(kappa))
    tail_hi = DYAD_ZERO
    zpow = DYAD_ONE
    for j in range(min(w, wr) + 1 - m_trunc):
        tail_hi = tail_hi.add_hi(64, dyad_of_nat(ws[m_trunc + j]).mul_hi(64, zpow))
        zpow = zpow.mul_hi(64, z_max)
    hyp_rev = [ws[k] for k in range(m_trunc - 1, -1, -1)]
    sj_rev = [ws[k] * ws[k + 1] for k in range(m_trunc - 1, -1, -1)]
    den_d = dyad_of_nat(den)
    den_sq_d = dyad_of_nat(den * den)

    def eval_mh_horner(z_d: Dyad) -> Dyad:
        acc = tail_hi
        for wt in hyp_rev:
            acc = acc.mul_hi(64, z_d).add_hi(64, dyad_of_nat(wt))
        return acc.div_hi(64, den_d)

    def eval_sj_horner(z_d: Dyad) -> Dyad:
        z2 = z_d.mul_lo(64, z_d)
        acc = DYAD_ZERO
        for pr in sj_rev:
            acc = acc.mul_lo(64, z2).add_lo(64, dyad_of_nat(pr))
        return acc.mul_lo(64, z_d).div_lo(64, den_sq_d)

    p_pad = poly_d2_bound_q(P, Fraction(-1), Fraction(1)) * h * h / 8
    q_pad = poly_d2_bound_q(Q, Fraction(-1), Fraction(1)) * h * h / 8
    z_lo = rat_to_dyad_lo(T).mul_lo(64, exp_lo_q(-kappa))
    z_hi = rat_to_dyad_hi(T).mul_hi(64, exp_hi_q(-kappa))
    e_step_lo = exp_lo_q(kappa * h)
    e_step_hi = exp_hi_q(kappa * h)
    mh_hi_i = eval_mh_horner(z_hi)
    ep_i = exp_lo_q(eval_poly_q(P, Fraction(-1)) - p_pad)
    qv_i = eval_poly_q(Q, Fraction(-1))

    for i in range(K):
        tnext = Fraction(-1) + (i + 1) * h
        z_lo_next = z_lo.mul_lo(64, e_step_lo)
        z_hi_next = z_hi.mul_hi(64, e_step_hi)
        mh_hi_next = eval_mh_horner(z_hi_next)
        ep_next = exp_lo_q(eval_poly_q(P, tnext) - p_pad)
        qv_next = eval_poly_q(Q, tnext)
        if not mh_hi_i.le(ep_i):
            return False, DYAD_ZERO
        if not mh_hi_next.le(ep_next):
            return False, DYAD_ZERO
        q_bound = max(qv_i, qv_next) + q_pad
        if q_bound > 0:
            sj_lo = eval_sj_horner(z_lo)
            lhs = rat_to_dyad_hi(q_bound).mul_hi(64, mh_hi_next.mul_hi(64, mh_hi_next))
            if not lhs.le(sj_lo):
                return False, DYAD_ZERO
        z_lo, z_hi, mh_hi_i, ep_i, qv_i = z_lo_next, z_hi_next, mh_hi_next, ep_next, qv_next

    p_sum_q = 2 * n * poly_cos_avg_q(P)
    s0_lo_q = n * poly_cos_avg_q(Q)
    if s0_lo_q <= 0:
        return False, DYAD_ZERO

    kpiw_hi = rat_to_dyad_hi(2 * kappa * W / n).mul_hi(64, PI_HI)
    f1_arg_q = Fraction(kpiw_hi.m) * (Fraction(2) ** kpiw_hi.e)
    if not exp_hi_q_ok(f1_arg_q):
        return False, DYAD_ZERO
    f1_hi = exp_hi_q(f1_arg_q)

    xA = kappa * a_lo
    if not rat_to_dyad_hi(2 * xA).mul_hi(64, PI_HI).le(rat_to_dyad_lo(sqrt_den_hi * sqrt_den_hi)):
        return False, DYAD_ZERO
    if not exp_hi_q_ok(-xA / 2):
        return False, DYAD_ZERO

    term1_lo = DYAD_ONE.div_lo(64, rat_to_dyad_hi(sqrt_den_hi))
    term2_hi = rat_to_dyad_hi(2 / xA).div_hi(64, PI_LO).mul_hi(64, exp_hi_q(-xA / 2))
    scaled_i0_lo = term1_lo.sub_lo(term2_hi)
    if scaled_i0_lo.m <= 0:
        return False, DYAD_ZERO
    if not exp_hi_q_ok(-xA):
        return False, DYAD_ZERO
    f2_hi = exp_hi_q(-xA).div_hi(64, scaled_i0_lo)

    if not rat_to_dyad_hi(sqrt_num_lo * sqrt_num_lo).le(
        rat_to_dyad_lo(Fraction(2 * 1199, 1200) * s0_lo_q).mul_lo(64, PI_LO)
    ):
        return False, DYAD_ZERO
    if not exp_hi_q_ok(Fraction(-1199, 240000) * s0_lo_q):
        return False, DYAD_ZERO
    bessel_s0_hi = DYAD_ONE.div_hi(64, rat_to_dyad_lo(sqrt_num_lo)).add_hi(
        64, exp_hi_q(Fraction(-1199, 240000) * s0_lo_q)
    )
    ratio_hi = bessel_s0_hi.div_hi(64, Dyad(pw_target, -64))
    f3_hi = ratio_hi.mul_hi(64, ratio_hi)

    if not (2 * W < (1 << 16)):
        return False, DYAD_ZERO
    if not exp_hi_q_ok(p_sum_q):
        return False, DYAD_ZERO
    t_inv_hi = DYAD_ONE.div_hi(64, rat_to_dyad_lo(T))
    t_pow_hi = t_inv_hi.pow_hi_aux(64, 16, 2 * W)
    f4_hi = t_pow_hi.mul_hi(64, exp_hi_q(p_sum_q))

    total_hi = f1_hi.mul_hi(64, f2_hi).mul_hi(64, f3_hi).mul_hi(64, f4_hi)
    ok = total_hi.le_pow2_neg100(target_q)
    return ok, total_hi


def build_model2_cert(n: int, w: int, wr: int, eta: int, pw_target: int, target_q: int, K: int) -> dict:
    """Search optimal (κ, T) and degree-8 Chebyshev polynomials P, Q with power-of-2 denominators."""
    ws, den = hyp_weights(n, w, wr)
    probs = [wt / den for wt in ws]
    W = w * wr
    var_w = w * (n - w) / (n - 1)
    var_wr = wr * (n - wr) / (n - 1)
    A = math.sqrt(2.0 * var_w * var_wr * eta)
    a_lo = Fraction(math.floor(A * 10**6), 10**6)

    def eval_mh_f(z: float) -> float:
        s, zp = 0.0, 1.0
        for p in probs:
            s += p * zp
            zp *= z
        return s

    def eval_dlog_mh(z: float) -> float:
        s0, s1, zp = 0.0, 0.0, 1.0
        for k, p in enumerate(probs):
            t = p * zp
            s0 += t
            s1 += k * t
            zp *= z
        return s1 / s0

    theta_grid = np.pi * (np.arange(500) + 0.5) / 500.0

    def solve_T(kap: float) -> float:
        lo_t, hi_t = 1e-4, 50.0
        target_mean = W / n
        for _ in range(60):
            mid = math.sqrt(lo_t * hi_t)
            mean_val = float(np.mean([eval_dlog_mh(mid * math.exp(kap * math.cos(th))) for th in theta_grid]))
            if mean_val < target_mean:
                lo_t = mid
            else:
                hi_t = mid
        return math.sqrt(lo_t * hi_t)

    def obj(kap: float) -> Tuple[float, float]:
        T_f = solve_T(kap)
        log_mhs = [math.log(eval_mh_f(T_f * math.exp(kap * math.cos(th)))) for th in theta_grid]
        val = (
            -kap * A
            + 0.5 * math.log(2.0 * math.pi * kap * A)
            + 2.0 * n * float(np.mean(log_mhs))
            - 2.0 * W * math.log(T_f)
            + 2.0 * kap * math.pi * W / n
        ) / math.log(2.0)
        return val, T_f

    lo_k, hi_k = 0.001, 0.8
    for _ in range(45):
        m1 = lo_k + (hi_k - lo_k) * 0.382
        m2 = lo_k + (hi_k - lo_k) * 0.618
        if obj(m1)[0] < obj(m2)[0]:
            hi_k = m2
        else:
            lo_k = m1
    kap_opt = 0.5 * (lo_k + hi_k)
    _, T_opt = obj(kap_opt)

    kappa_q = float_to_rat(kap_opt, 10**6)
    T_q = float_to_rat(T_opt, 10**6)
    kap_f = float(kappa_q)
    T_f = float(T_q)

    c_nodes = np.cos(np.pi * (np.arange(9) + 0.5) / 9.0)

    def sj_f(z: float) -> float:
        mh = eval_mh_f(z)
        num = sum(probs[k] * probs[k + 1] * (z ** (2 * k + 1)) for k in range(len(probs) - 1))
        return num / (mh * mh)

    yP = np.array([math.log(eval_mh_f(T_f * math.exp(kap_f * c))) for c in c_nodes])
    yQ = np.array([sj_f(T_f * math.exp(kap_f * c)) for c in c_nodes])
    V = np.vander(c_nodes, 9, increasing=True)
    coefP = np.linalg.solve(V, yP)
    coefQ = np.linalg.solve(V, yQ)

    # Power-of-2 denominators (2^40) keep rational denominators tiny across K steps!
    DEN_PQ = 1 << 40
    P_q = [Fraction(round(float(c) * DEN_PQ), DEN_PQ) for c in coefP]
    Q_q = [Fraction(round(float(c) * DEN_PQ), DEN_PQ) for c in coefQ]

    h = Fraction(2, K)
    z_lo = rat_to_dyad_lo(T_q).mul_lo(64, exp_lo_q(-kappa_q))
    z_hi = rat_to_dyad_hi(T_q).mul_hi(64, exp_hi_q(-kappa_q))
    e_step_lo = exp_lo_q(kappa_q * h)
    e_step_hi = exp_hi_q(kappa_q * h)
    mh_hi_i = eval_mh_hi(ws, den, z_hi)
    shift_P = 0.0
    shift_Q = 0.0
    for i in range(K):
        ti = Fraction(-1) + i * h
        tnext = ti + h
        z_lo_next = z_lo.mul_lo(64, e_step_lo)
        z_hi_next = z_hi.mul_hi(64, e_step_hi)
        mh_hi_next = eval_mh_hi(ws, den, z_hi_next)
        mp = float(poly_d2_bound_q(P_q, ti, tnext) * h * h / 8)
        need1 = math.log(mh_hi_i.to_float()) - float(eval_poly_q(P_q, ti)) + mp
        need2 = math.log(mh_hi_next.to_float()) - float(eval_poly_q(P_q, tnext)) + mp
        shift_P = max(shift_P, need1, need2)

        mq = float(poly_d2_bound_q(Q_q, ti, tnext) * h * h / 8)
        sj_lo = eval_sj_num_lo(ws, den, z_lo)
        mh_sq = mh_hi_next.mul_hi(64, mh_hi_next).to_float()
        max_q_allowed = sj_lo.to_float() / mh_sq
        cur_q_hi = max(float(eval_poly_q(Q_q, ti)), float(eval_poly_q(Q_q, tnext))) + mq
        shift_Q = max(shift_Q, cur_q_hi - max_q_allowed)

        z_lo, z_hi, mh_hi_i = z_lo_next, z_hi_next, mh_hi_next

    P_q[0] += Fraction(math.ceil((shift_P + 1e-10) * DEN_PQ), DEN_PQ)
    Q_q[0] -= Fraction(math.ceil((shift_Q + 1e-10) * DEN_PQ), DEN_PQ)

    xA_f = float(kappa_q * a_lo)
    sqrt_den_hi = Fraction(math.ceil(math.sqrt(2.0 * math.pi * xA_f) * 10**6) + 2, 10**6)
    s0_lo_f = float(n * poly_cos_avg_q(Q_q))
    sqrt_num_lo = Fraction(math.floor(math.sqrt(2.0 * math.pi * (1199.0 / 1200.0) * s0_lo_f) * 10**6) - 2, 10**6)

    return {
        "n": n,
        "w": w,
        "wr": wr,
        "eta": Fraction(eta),
        "aLo": a_lo,
        "κ": kappa_q,
        "T": T_q,
        "K": K,
        "P": P_q,
        "Q": Q_q,
        "pwTarget": pw_target,
        "sqrtDenHi": sqrt_den_hi,
        "sqrtNumLo": sqrt_num_lo,
        "targetQ": target_q,
    }


# =============================================================================
# Section 3: Cosine Quantization (`CosBinCert`) & `AcosTableCert`
# =============================================================================


def build_cos_bins(n: int, L: int) -> dict:
    """Build exact frequency-independent `CosBinCert` verified by `cosAngleLoIntGe`/`HiIntLe`."""
    H = (n - 1) // 2
    bounds = [0]
    k = 0
    for i in range(2 * L + 1):
        v = L - i
        while k <= H and cos_angle_lo_int_ge(n, L, v, k):
            k += 1
        bounds.append(k)
    assert bounds[-1] == H + 1
    # Find minimal δc with denominator 10^7 passing cosAngleHiIntLe on all non-empty bins
    dc_den = 10**7
    # Start from float estimate
    max_gap = 0.0
    for i in range(2 * L + 1):
        a, b = bounds[i], bounds[i + 1]
        if a < b:
            v = L - i
            max_gap = max(max_gap, math.cos(2.0 * math.pi * a / n) - v / L)
    dc_num = math.ceil(max_gap * dc_den) + 1
    dc = Fraction(dc_num, dc_den)
    for i in range(2 * L + 1):
        a, b = bounds[i], bounds[i + 1]
        if a < b:
            v = L - i
            while not cos_angle_hi_int_le(n, L, v, dc, a):
                dc_num += 1
                dc = Fraction(dc_num, dc_den)
    cert = {"n": n, "L": L, "δc": dc, "bounds": bounds}
    assert verify_cos_bins_exact(cert)
    return cert


def verify_cos_bins_exact(cert: dict) -> bool:
    """Bit-for-bit mirror of `verifyCosineBins` in `CyclicEngine.lean`."""
    n, L, dc, bounds = cert["n"], cert["L"], cert["δc"], cert["bounds"]
    H = (n - 1) // 2
    if not (n >= 3 and n % 2 == 1 and L > 0 and dc >= 0):
        return False
    if len(bounds) != 2 * L + 2 or bounds[0] != 0 or bounds[-1] != H + 1:
        return False
    for i in range(2 * L + 1):
        a, b = bounds[i], bounds[i + 1]
        v = L - i
        if a > b:
            return False
        if a < b:
            if not (cos_angle_lo_int_ge(n, L, v, b - 1) and cos_angle_hi_int_le(n, L, v, dc, a)):
                return False
    return True


def cos_bin_counts(cert: dict) -> Dict[int, int]:
    L, bounds = cert["L"], cert["bounds"]
    cnt: Dict[int, int] = {}
    for i in range(2 * L + 1):
        v = L - i
        a, b = bounds[i], bounds[i + 1]
        cnt[v] = 2 * (b - a) - 1 if (a == 0 and b > 0) else 2 * (b - a)
    return cnt


def arccos_witness_lo(x: Fraction, den: int = 10**6) -> Fraction:
    xf = max(-1.0, min(1.0, float(x)))
    th = math.acos(xf)
    max_num = int(PI_LO_Q * den)
    num = min(max_num, max(0, math.floor(th * den)))
    while num > 0 and not check_arccos_lo(x, Fraction(num, den)):
        num -= 1
    assert check_arccos_lo(x, Fraction(num, den)), f"arccos_witness_lo failed for x={x}"
    return Fraction(num, den)


def arccos_witness_hi(x: Fraction, den: int = 10**6) -> Fraction:
    xf = max(-1.0, min(1.0, float(x)))
    th = math.acos(xf)
    max_num = int(PI_LO_Q * den)
    num = min(max_num, max(0, math.ceil(th * den)))
    while num < max_num and not check_arccos_hi(x, Fraction(num, den)):
        num += 1
    assert check_arccos_hi(x, Fraction(num, den)), f"arccos_witness_hi failed for x={x}"
    return Fraction(num, den)


def build_acos_table() -> dict:
    lo_vals: List[Fraction] = []
    hi_vals: List[Fraction] = []
    for k in range(1025):
        u = Fraction(-1) + Fraction(2 * k, 1024)
        lo_vals.append(arccos_witness_lo(u, 10**5))
        if k == 0:
            hi_vals.append(PI_HI_Q)
        else:
            hi_vals.append(arccos_witness_hi(u, 10**5))
    return {"loVals": lo_vals, "hiVals": hi_vals}


def verify_acos_table_exact(cert: dict) -> bool:
    lo_vals, hi_vals = cert["loVals"], cert["hiVals"]
    if len(lo_vals) != 1025 or len(hi_vals) != 1025:
        return False
    for k in range(1025):
        u = Fraction(-1) + Fraction(2 * k, 1024)
        hi_ok = (PI_HI_Q <= hi_vals[0]) if k == 0 else check_arccos_hi(u, hi_vals[k])
        if not (check_arccos_lo(u, lo_vals[k]) and hi_ok):
            return False
    return True


# =============================================================================
# Section 4: 2D Tilted DP (`MergePlan`) & Per-Tilt Abel Survival Queries
# =============================================================================


def dyad_to_u64_lo(d: Dyad) -> int:
    if d.e + 64 >= 0:
        return d.m << (d.e + 64)
    return d.m >> (-(d.e + 64))


def dyad_to_u64_hi(d: Dyad) -> int:
    if d.e + 64 >= 0:
        return d.m << (d.e + 64)
    s = -(d.e + 64)
    return (d.m + (1 << s) - 1) >> s


def build_tilt_tables_exact(L: int, cnt: Dict[int, int], kappa: Fraction, T: Fraction):
    """Exact bit-for-bit mirror of pure-Nat `buildTiltTables` in `CyclicEngine.lean`."""
    assert 2 * L + 1 <= 2048
    t_lo = dyad_to_u64_lo(rat_to_dyad_lo(T))
    t_hi = dyad_to_u64_hi(rat_to_dyad_hi(T))
    e_lo = dyad_to_u64_lo(exp_lo_q(-kappa))
    e_hi = dyad_to_u64_hi(exp_hi_q(-kappa))
    e_step_lo = dyad_to_u64_lo(exp_lo_q(kappa / L))
    e_step_hi = dyad_to_u64_hi(exp_hi_q(kappa / L))
    z_lo = DYAD_ONE
    z_hi = DYAD_ONE
    q_tab: Dict[int, Tuple[Dyad, Dyad, Dyad, Dyad]] = {}
    for i in range(2 * L + 1):
        v = i - L
        c = cnt[v]
        e_lo_next = (e_lo * e_step_lo) >> 64
        e_hi_next = (e_hi * e_step_hi + UNIT64 - 1) >> 64
        if c == 0:
            q_tab[v] = (DYAD_ZERO, DYAD_ONE, DYAD_ZERO, DYAD_ONE)
        else:
            assert c < (1 << 16)
            te_lo = (t_lo * e_lo) >> 64
            te_hi = (t_hi * e_hi + UNIT64 - 1) >> 64
            d_lo = UNIT64 + te_lo
            d_hi = UNIT64 + te_hi
            q_lo = Dyad((te_lo << 56) // d_lo, -56)
            q_hi = Dyad(((te_hi << 56) + d_hi - 1) // d_hi, -56)
            oq_lo = Dyad((UNIT64 << 56) // d_hi, -56)
            oq_hi = Dyad(((UNIT64 << 56) + d_lo - 1) // d_lo, -56)
            q_tab[v] = (q_lo, q_hi, oq_lo, oq_hi)
            z_lo = z_lo.mul_lo(64, Dyad(d_lo, -64).pow_lo_aux(64, 16, c))
            z_hi = z_hi.mul_hi(64, Dyad(d_hi, -64).pow_hi_aux(64, 16, c))
        e_lo, e_hi = e_lo_next, e_hi_next
    return q_tab, z_lo, z_hi


def box_mask_86(s: int, a_len: int, k_len: int) -> int:
    if s == 0 or a_len == 0 or k_len == 0:
        return 0
    row = int(((fmpz(1) << (86 * k_len)) - 1) // (BASE86 - 1))
    rows = int(((fmpz(1) << (86 * s * a_len)) - 1) // ((fmpz(1) << (86 * s)) - 1))
    return int(fmpz(row) * fmpz(rows))


def mod_base86_m1(x: int) -> int:
    return int(fmpz(x) % (BASE86 - 1))


def ceil_bias_86(s: int, a_len: int, k_len: int) -> int:
    return box_mask_86(s, a_len, k_len) * (UNIT40 - 1)


def _repack_dc_raw(old_s: int, eff_s: int, row_mask, a_len: int, val):
    if a_len == 0:
        return fmpz(0) if HAS_FLINT else 0
    if a_len == 1:
        return val & row_mask
    mid = a_len // 2
    shift_in = 86 * mid * old_s
    one = fmpz(1) if HAS_FLINT else 1
    lo_val = val & ((one << shift_in) - 1)
    hi_val = val >> shift_in
    r_lo = _repack_dc_raw(old_s, eff_s, row_mask, mid, lo_val)
    r_hi = _repack_dc_raw(old_s, eff_s, row_mask, a_len - mid, hi_val)
    return r_lo + (r_hi << (86 * mid * eff_s))


def repack_2d_exact(w_dict: dict, new_s: int) -> dict:
    old_s, a_len, k_len, val = w_dict["stride"], w_dict["aLen"], w_dict["kLen"], w_dict["val"]
    assert new_s > 0 and k_len <= new_s, f"repack_2d_exact precondition: k_len={k_len}, new_s={new_s}"
    one = fmpz(1) if HAS_FLINT else 1
    row_mask = (one << (86 * k_len)) - 1
    v_raw = fmpz(val) if HAS_FLINT else val
    acc = int(_repack_dc_raw(old_s, new_s, row_mask, a_len, v_raw))
    return {
        "a0": w_dict["a0"],
        "aLen": a_len,
        "k0": w_dict["k0"],
        "kLen": k_len,
        "stride": new_s,
        "val": acc,
    }


def shear_2d_exact(w_dict: dict, ds: int, new_s: int) -> dict:
    """Bit-for-bit mirror of `shear2D` in `Kronecker.lean`."""
    a0, a_len, k0, k_len, old_s, val = (
        w_dict["a0"], w_dict["aLen"], w_dict["k0"], w_dict["kLen"], w_dict["stride"], w_dict["val"]
    )
    d = abs(ds)
    k_len_new = k_len + d * max(0, a_len - 1)
    assert new_s > 0 and k_len_new <= new_s, f"shear_2d_exact stride: k_len_new={k_len_new}, new_s={new_s}"
    if ds > 0 and a_len >= 2:
        assert d < new_s, f"shear_2d_exact ds: d={d}, new_s={new_s}"
    one = fmpz(1) if HAS_FLINT else 1
    row_mask = (one << (86 * k_len)) - 1
    v_raw = fmpz(val) if HAS_FLINT else val
    if ds <= 0:
        eff_s = new_s + d
        k0_new = k0 - ds * a0
        new_val = int(_repack_dc_raw(old_s, eff_s, row_mask, a_len, v_raw))
    elif a_len <= 1:
        k0_new = k0 - ds * a0
        new_val = int(v_raw & row_mask) if a_len == 1 else 0
    else:
        eff_s = new_s - d
        k0_new = k0 - ds * (a0 + a_len - 1)
        raw = _repack_dc_raw(old_s, eff_s, row_mask, a_len, v_raw)
        new_val = int(raw << (86 * (a_len - 1) * d))
    return {
        "a0": a0,
        "aLen": a_len,
        "k0": k0_new,
        "kLen": k_len_new,
        "stride": new_s,
        "val": new_val,
    }


def mul_lo_2d_exact(wa: dict, wb: dict, a_off: int, a_len_new: int, k_off: int, k_len_new: int) -> dict:
    s = wa["stride"]
    prod = fast_mul(wa["val"], wb["val"])
    shift = 86 * (a_off * s + k_off) + 40
    mask = fast_mul(box_mask_86(s, a_len_new, k_len_new), UNIT46 - 1)
    return {
        "a0": wa["a0"] + wb["a0"] + a_off,
        "aLen": a_len_new,
        "k0": wa["k0"] + wb["k0"] + k_off,
        "kLen": k_len_new,
        "stride": s,
        "val": (prod >> shift) & mask,
    }


def mul_hi_2d_exact(ua: dict, ub: dict, a_off: int, a_len_new: int, k_off: int, k_len_new: int) -> dict:
    """Bit-for-bit mirror of `mulHi2D` in `Kronecker.lean`."""
    wa, wb = ua["w"], ub["w"]
    s = wa["stride"]
    prod = fast_mul(wa["val"], wb["val"])
    bm = box_mask_86(s, a_len_new, k_len_new)
    sh = a_off * s + k_off
    kept_shifted = (prod >> (86 * sh)) & fast_mul(bm, BASE86 - 1)
    val_new = ((kept_shifted + fast_mul(bm, UNIT40 - 1)) >> 40) & fast_mul(bm, UNIT46 - 1)
    sum_a = mod_base86_m1(wa["val"])
    sum_b = mod_base86_m1(wb["val"])
    kept_sum = mod_base86_m1(kept_shifted)
    dropped_sum = max(0, sum_a * sum_b - kept_sum)
    edrop_new = (
        ua["edrop"]
        + (sum_a * ub["edrop"] + UNIT40 - 1) // UNIT40
        + (dropped_sum + UNIT40 - 1) // UNIT40
    )
    return {
        "w": {
            "a0": wa["a0"] + wb["a0"] + a_off,
            "aLen": a_len_new,
            "k0": wa["k0"] + wb["k0"] + k_off,
            "kLen": k_len_new,
            "stride": s,
            "val": val_new,
        },
        "edrop": edrop_new,
    }


def pow_rev_lo(p: int, q: Dyad, rem: int, cur: Dyad) -> List[Dyad]:
    acc: List[Dyad] = []
    for _ in range(rem):
        acc.append(cur)
        cur = cur.mul_lo(p, q)
    acc.reverse()
    return acc


def pow_rev_hi(p: int, q: Dyad, rem: int, cur: Dyad) -> List[Dyad]:
    acc: List[Dyad] = []
    for _ in range(rem):
        acc.append(cur)
        cur = cur.mul_hi(p, q)
    acc.reverse()
    return acc


def bin_leaf_lo_2d_exact(v: int, c: int, w_max: int, q_entry: Tuple[Dyad, Dyad, Dyad, Dyad]) -> dict:
    """Bit-for-bit mirror of `binLeafLo2D 0` in `Kronecker.lean` (local slope = `v`)."""
    q_lo, _, omp_lo, _ = q_entry
    m = min(c, w_max)
    a_len = m + 1
    omp_lo_list = pow_rev_lo(56, omp_lo, a_len, omp_lo.pow_lo_aux(56, 16, c - m))
    val_lo = 0
    comb = 1
    q_pow_lo = DYAD_ONE
    for a in range(a_len):
        p_lo = dyad_of_nat(comb).mul_lo(56, q_pow_lo).mul_lo(56, omp_lo_list[a]).to_unit40_lo()
        val_lo += p_lo << (86 * a)
        comb = comb * (c - a) // (a + 1)
        q_pow_lo = q_pow_lo.mul_lo(56, q_lo)
    return {"a0": 0, "aLen": a_len, "k0": 0, "kLen": 1, "stride": 1, "val": val_lo}


def bin_leaf_hi_2d_exact(v: int, c: int, w_max: int, q_entry: Tuple[Dyad, Dyad, Dyad, Dyad]) -> dict:
    """Bit-for-bit mirror of `binLeafHi2D 0` in `Kronecker.lean` (local slope = `v`)."""
    q_lo, q_hi, omp_lo, omp_hi = q_entry
    m = min(c, w_max)
    a_len = m + 1
    omp_lo_list = pow_rev_lo(56, omp_lo, a_len, omp_lo.pow_lo_aux(56, 16, c - m))
    omp_hi_list = pow_rev_hi(56, omp_hi, a_len, omp_hi.pow_hi_aux(56, 16, c - m))
    val_hi, sum_lo, sum_hi = 0, 0, 0
    comb = 1
    q_pow_lo = DYAD_ONE
    q_pow_hi = DYAD_ONE
    for a in range(a_len):
        comb_d = dyad_of_nat(comb)
        p_lo = comb_d.mul_lo(56, q_pow_lo).mul_lo(56, omp_lo_list[a]).to_unit40_lo()
        p_hi = comb_d.mul_hi(56, q_pow_hi).mul_hi(56, omp_hi_list[a]).to_unit40_hi()
        val_hi += p_hi << (86 * a)
        sum_lo += p_lo
        sum_hi += p_hi
        comb = comb * (c - a) // (a + 1)
        q_pow_lo = q_pow_lo.mul_lo(56, q_lo)
        q_pow_hi = q_pow_hi.mul_hi(56, q_hi)
    assert sum_hi <= 2 * UNIT40, f"binLeafHi2D overflow: sum_hi={sum_hi}"
    return {
        "w": {"a0": 0, "aLen": a_len, "k0": 0, "kLen": 1, "stride": 1, "val": val_hi},
        "edrop": UNIT40 - min(UNIT40, sum_lo),
    }


def plan_slope(plan: dict) -> int:
    kind = plan["kind"]
    if kind == "bin":
        return plan["v"]
    if kind == "repack":
        return plan_slope(plan["p"])
    if kind == "shear":
        return plan_slope(plan["p"]) + plan["ds"]
    sa = plan_slope(plan["a"])
    sb = plan_slope(plan["b"])
    assert sa == sb, f"plan_slope mismatch in mul: {sa} != {sb}"
    return sa


def eval_plan_lo_exact(plan: dict, q_tab: Dict[int, Tuple[Dyad, Dyad, Dyad, Dyad]]) -> dict:
    kind = plan["kind"]
    if kind == "bin":
        return bin_leaf_lo_2d_exact(plan["v"], plan["c"], plan["wMax"], q_tab[plan["v"]])
    if kind == "repack":
        return repack_2d_exact(eval_plan_lo_exact(plan["p"], q_tab), plan["newStride"])
    if kind == "shear":
        return shear_2d_exact(eval_plan_lo_exact(plan["p"], q_tab), plan["ds"], plan["newStride"])
    assert plan_slope(plan["a"]) == plan_slope(plan["b"]), "eval_plan_lo_exact slope mismatch"
    wa = eval_plan_lo_exact(plan["a"], q_tab)
    wb = eval_plan_lo_exact(plan["b"], q_tab)
    assert wa["stride"] == wb["stride"], "eval_plan_lo_exact stride mismatch"
    assert wa["kLen"] + wb["kLen"] <= wa["stride"] + 1, "eval_plan_lo_exact kLen wrap"
    assert plan["kOff"] + plan["kLenNew"] <= wa["stride"], "eval_plan_lo_exact kOff fit"
    return mul_lo_2d_exact(wa, wb, plan["aOff"], plan["aLenNew"], plan["kOff"], plan["kLenNew"])


def eval_plan_hi_exact(plan: dict, q_tab: Dict[int, Tuple[Dyad, Dyad, Dyad, Dyad]]) -> dict:
    kind = plan["kind"]
    if kind == "bin":
        return bin_leaf_hi_2d_exact(plan["v"], plan["c"], plan["wMax"], q_tab[plan["v"]])
    if kind == "repack":
        ua = eval_plan_hi_exact(plan["p"], q_tab)
        return {"w": repack_2d_exact(ua["w"], plan["newStride"]), "edrop": ua["edrop"]}
    if kind == "shear":
        ua = eval_plan_hi_exact(plan["p"], q_tab)
        return {"w": shear_2d_exact(ua["w"], plan["ds"], plan["newStride"]), "edrop": ua["edrop"]}
    assert plan_slope(plan["a"]) == plan_slope(plan["b"]), "eval_plan_hi_exact slope mismatch"
    ua = eval_plan_hi_exact(plan["a"], q_tab)
    ub = eval_plan_hi_exact(plan["b"], q_tab)
    wa, wb = ua["w"], ub["w"]
    assert wa["stride"] == wb["stride"], "eval_plan_hi_exact stride mismatch"
    assert wa["kLen"] + wb["kLen"] <= wa["stride"] + 1, "eval_plan_hi_exact kLen wrap"
    assert plan["kOff"] + plan["kLenNew"] <= wa["stride"], "eval_plan_hi_exact kOff fit"
    assert plan["aLenNew"] * plan["kLenNew"] < 4 * UNIT40, "eval_plan_hi_exact cell limit"
    res = mul_hi_2d_exact(ua, ub, plan["aOff"], plan["aLenNew"], plan["kOff"], plan["kLenNew"])
    assert res["w"]["val"] % (BASE86 - 1) <= 2 * UNIT40, "mulHi2D sum overflow"
    return res


def extract_row_digits(w_dict: dict, target_a: int) -> List[int]:
    a0, a_len, k_len, s, val = w_dict["a0"], w_dict["aLen"], w_dict["kLen"], w_dict["stride"], w_dict["val"]
    if not (a0 <= target_a < a0 + a_len):
        return [0] * k_len
    row = (val >> (86 * (target_a - a0) * s)) & ((1 << (86 * k_len)) - 1)
    mask = BASE86 - 1
    return [(row >> (86 * i)) & mask for i in range(k_len)]


def _shear_arr_float(a0: int, k0: int, arr: np.ndarray, ds: int) -> Tuple[int, np.ndarray]:
    """Float mirror of `shear2D` coordinates."""
    a_len, k_len = arr.shape
    d = abs(ds)
    k_len_new = k_len + d * max(0, a_len - 1)
    if ds <= 0:
        k0_new = k0 - ds * a0
        out = np.zeros((a_len, k_len_new), dtype=np.float64)
        for da in range(a_len):
            off = da * d
            out[da, off : off + k_len] = arr[da, :]
        return k0_new, out
    if a_len <= 1:
        k0_new = k0 - ds * a0
        return k0_new, arr.copy()
    k0_new = k0 - ds * (a0 + a_len - 1)
    out = np.zeros((a_len, k_len_new), dtype=np.float64)
    for da in range(a_len):
        off = (a_len - 1 - da) * d
        out[da, off : off + k_len] = arr[da, :]
    return k0_new, out


def design_merge_plan_fft(
    L: int,
    cnt: Dict[int, int],
    w_target: int,
    root_slope: int,
    q_tab: Dict[int, Tuple[Dyad, Dyad, Dyad, Dyad]],
    is_hi: bool,
    tau: float,
) -> Tuple[dict, int]:
    """Design a compact balanced `MergePlan` using contiguous-`v` weighted-mean local-shear pairing.
    Every bin leaf `v` starts at local slope `s = v` (`kLen = 1, stride = 1`), and adjacent
    subtrees shear to their weighted-mean slope before each `mul` (and to `root_slope` at the root).
    Includes ALL `2*L + 1` bins (even `c == 0`) to satisfy `MergePlan.checkBins`.
    """
    leaves = []
    for v in range(-L, L + 1):
        c = cnt[v]
        q_f = q_tab[v][1].to_float()
        p = (1.0 - q_f) ** c if q_f < 1.0 else (1.0 if c == 0 else 0.0)
        probs = [p]
        a_cap = c if is_hi else min(c, w_target)
        for a in range(1, a_cap + 1):
            p = p * (c - a + 1) / a * (q_f / (1.0 - q_f)) if 0.0 < q_f < 1.0 else 0.0
            probs.append(p)
            if a > c * q_f + 2 and p < 1e-14:
                break
        m = len(probs) - 1
        arr = np.array(probs, dtype=np.float64).reshape((m + 1, 1))
        plan = {"kind": "bin", "v": v, "c": c, "wMax": m}
        ea = c * q_f
        ev = ea * v
        # Track (ea, ev, slope, a0, k0, stride, arr, plan)
        leaves.append((ea, ev, v, 0, 0, 1, arr, plan))

    nodes = leaves
    max_stride = 1
    while len(nodes) > 1:
        nxt = []
        n_nodes = len(nodes)
        i = 0
        while i + 1 < n_nodes:
            eaa, eva, sa_slope, a0a, k0a, sa, aa, pa = nodes[i]
            eab, evb, sb_slope, a0b, k0b, sb, ab, pb = nodes[i + 1]
            i += 2
            ea_new = eaa + eab
            ev_new = eva + evb
            if n_nodes == 2:
                s_target = root_slope
            elif ea_new > 1e-30:
                s_target = int(round(ev_new / ea_new))
            else:
                s_target = (sa_slope + sb_slope) // 2
            ds_a = s_target - sa_slope
            ds_b = s_target - sb_slope
            k_len_a_sh = aa.shape[1] + abs(ds_a) * max(0, aa.shape[0] - 1)
            k_len_b_sh = ab.shape[1] + abs(ds_b) * max(0, ab.shape[0] - 1)
            s_need = max(1, k_len_a_sh + k_len_b_sh - 1)
            if ds_a > 0 and aa.shape[0] >= 2:
                s_need = max(s_need, abs(ds_a) + 1)
            if ds_b > 0 and ab.shape[0] >= 2:
                s_need = max(s_need, abs(ds_b) + 1)
            max_stride = max(max_stride, s_need)
            if ds_a != 0:
                pa = {"kind": "shear", "p": pa, "ds": ds_a, "newStride": s_need}
                k0a, aa = _shear_arr_float(a0a, k0a, aa, ds_a)
            elif sa != s_need:
                pa = {"kind": "repack", "p": pa, "newStride": s_need}
            if ds_b != 0:
                pb = {"kind": "shear", "p": pb, "ds": ds_b, "newStride": s_need}
                k0b, ab = _shear_arr_float(a0b, k0b, ab, ds_b)
            elif sb != s_need:
                pb = {"kind": "repack", "p": pb, "newStride": s_need}
            conv = fftconvolve(aa, ab, mode="full")
            a0_full = a0a + a0b
            k0_full = k0a + k0b
            if not is_hi:
                max_row = w_target - a0_full
                if max_row >= 0 and max_row + 1 < conv.shape[0]:
                    conv = conv[: max(1, max_row + 1), :]
            mask_nz = conv >= tau
            if mask_nz.any():
                rs = np.where(mask_nz.any(axis=1))[0]
                cs = np.where(mask_nz.any(axis=0))[0]
                ao, ae = int(rs[0]), int(rs[-1]) + 1
                ko, ke = int(cs[0]), int(cs[-1]) + 1
            else:
                ao, ae, ko, ke = 0, 1, 0, 1
            kept = np.maximum(conv[ao:ae, ko:ke], 0.0)
            p_new = {
                "kind": "mul",
                "a": pa,
                "b": pb,
                "aOff": ao,
                "aLenNew": ae - ao,
                "kOff": ko,
                "kLenNew": ke - ko,
            }
            nxt.append((ea_new, ev_new, s_target, a0_full + ao, k0_full + ko, s_need, kept, p_new))
        if i < n_nodes:
            nxt.append(nodes[i])
        nodes = nxt

    _, _, final_slope, _, _, _, final_arr, final_plan = nodes[0]
    if final_slope != root_slope:
        ds = root_slope - final_slope
        k_len_sh = final_arr.shape[1] + abs(ds) * max(0, final_arr.shape[0] - 1)
        s_need = max(1, k_len_sh)
        if ds > 0 and final_arr.shape[0] >= 2:
            s_need = max(s_need, abs(ds) + 1)
        max_stride = max(max_stride, s_need)
        final_plan = {"kind": "shear", "p": final_plan, "ds": ds, "newStride": s_need}
    assert plan_slope(final_plan) == root_slope
    return final_plan, max_stride


def abel_kernel_f(r: float, d: float, y: float) -> float:
    if y <= r - d:
        return 0.0
    if y <= r:
        return (2.0 * y / d) * math.acos(min(1.0, max(-1.0, (r - d) / y)))
    return (2.0 * y / d) * (
        math.acos(min(1.0, max(-1.0, (r - d) / y))) - math.acos(min(1.0, max(-1.0, r / y)))
    )


def check_abel_pt_lo(r: Fraction, d: Fraction, y: Fraction, th1_lo: Fraction, th2_hi: Fraction, val_lo: Dyad) -> bool:
    if y <= r - d:
        return val_lo.m == 0
    if y <= r:
        return check_arccos_lo((r - d) / y, th1_lo) and val_lo.le(rat_to_dyad_lo(2 * y / d * th1_lo))
    return (
        check_arccos_lo((r - d) / y, th1_lo)
        and check_arccos_hi(r / y, th2_hi)
        and th2_hi <= th1_lo
        and val_lo.le(rat_to_dyad_lo(2 * y / d * (th1_lo - th2_hi)))
    )


def check_abel_pt_hi(r: Fraction, d: Fraction, y: Fraction, th1_hi: Fraction, th2_lo: Fraction, val_hi: Dyad) -> bool:
    if y <= r - d:
        return True
    if y <= r:
        return check_arccos_hi((r - d) / y, th1_hi) and rat_to_dyad_hi(2 * y / d * th1_hi).le(val_hi)
    return (
        check_arccos_hi((r - d) / y, th1_hi)
        and check_arccos_lo(r / y, th2_lo)
        and th2_lo <= th1_hi
        and rat_to_dyad_hi(2 * y / d * (th1_hi - th2_lo)).le(val_hi)
    )


def make_abel_pt_lo_witness(r: Fraction, d: Fraction, y: Fraction) -> Tuple[Fraction, Fraction, Dyad]:
    if y <= r - d:
        return Fraction(0), Fraction(0), DYAD_ZERO
    if y <= r:
        th1 = arccos_witness_lo((r - d) / y, 10**5)
        val = rat_to_dyad_lo(2 * y / d * th1)
        assert check_abel_pt_lo(r, d, y, th1, Fraction(0), val)
        return th1, Fraction(0), val
    th1 = arccos_witness_lo((r - d) / y, 10**5)
    th2 = arccos_witness_hi(r / y, 10**5)
    if th2 > th1:
        th2 = th1
        if not check_arccos_hi(r / y, th2):
            return th1, th2, DYAD_ZERO
    val = rat_to_dyad_lo(2 * y / d * (th1 - th2))
    assert check_abel_pt_lo(r, d, y, th1, th2, val)
    return th1, th2, val


def make_abel_pt_hi_witness(r: Fraction, d: Fraction, y: Fraction) -> Tuple[Fraction, Fraction, Dyad]:
    if y <= r - d:
        return Fraction(0), Fraction(0), DYAD_ZERO
    if y <= r:
        th1 = arccos_witness_hi((r - d) / y, 10**5)
        val = rat_to_dyad_hi(2 * y / d * th1)
        assert check_abel_pt_hi(r, d, y, th1, Fraction(0), val)
        return th1, Fraction(0), val
    th1 = arccos_witness_hi((r - d) / y, 10**5)
    th2 = arccos_witness_lo(r / y, 10**5)
    val = rat_to_dyad_hi(2 * y / d * (th1 - th2))
    assert check_abel_pt_hi(r, d, y, th1, th2, val)
    return th1, th2, val


def partition_range(a: int, b: int, n_parts: int) -> List[Tuple[int, int]]:
    if a >= b or n_parts <= 0:
        return []
    step = max(1, (b - a + n_parts - 1) // n_parts)
    out = []
    cur = a
    while cur < b:
        nxt = min(b, cur + step)
        out.append((cur, nxt))
        cur = nxt
    return out


def _abel_kernel_vec(r: float, d: float, y: np.ndarray) -> np.ndarray:
    out = np.zeros_like(y)
    m1 = (y > r - d) & (y <= r)
    if np.any(m1):
        ym = y[m1]
        out[m1] = (2.0 * ym / d) * np.arccos(np.clip((r - d) / ym, -1.0, 1.0))
    m2 = y > r
    if np.any(m2):
        ym = y[m2]
        out[m2] = (2.0 * ym / d) * (
            np.arccos(np.clip((r - d) / ym, -1.0, 1.0)) - np.arccos(np.clip(r / ym, -1.0, 1.0))
        )
    return out


def est_abel_lo_float(
    n: int, w: int, L: int, dc_f: float, kap_f: float, row_lo_f: np.ndarray, k0_base: int, c_lo_f: float, r_f: float, d_f: float
) -> float:
    """Fast vectorized float64 estimate of Abel lower bound for (tilt, δ) selection."""
    k_len = len(row_lo_f)
    dk0 = max(0, math.floor(r_f * L) + 1 - k0_base)
    if dk0 >= k_len:
        return 0.0
    vals = row_lo_f[dk0:]
    nz = vals > 0.0
    if not np.any(nz):
        return 0.0
    ks = (k0_base + dk0 + np.flatnonzero(nz)).astype(np.float64)
    vals_nz = vals[nz]
    yA = ks / L
    yB = yA + w * dc_f
    rp = r_f + d_f
    env = np.minimum(_abel_kernel_vec(rp, d_f, yA), _abel_kernel_vec(rp, d_f, yB))
    acc = float(np.sum(vals_nz * env * np.exp(-kap_f * ks / L)))
    abel_max = (2.0 * rp / d_f) * math.acos(r_f / rp)
    den = 1.0 + 2.0 * abel_max / n
    return (c_lo_f * acc / UNIT40) / den


def est_abel_hi_float(
    n: int, w: int, L: int, dc_f: float, kap_f: float, row_hi_f: np.ndarray, edrop: int, k0_base: int, c_hi_f: float, r_f: float, d_f: float
) -> float:
    """Fast vectorized float64 estimate of Abel upper bound for (tilt, δ) selection."""
    k_len = len(row_hi_f)
    eps = w * dc_f
    abel_max = (2.0 * r_f / d_f) * math.acos((r_f - d_f) / r_f)
    den = 1.0 - 2.0 * abel_max / n
    if den <= 0.0:
        return 1.0
    dk0 = max(0, min(k_len, math.floor(L * (r_f - d_f - eps)) - k0_base + 1))
    acc = 0.0
    if dk0 < k_len:
        vals = row_hi_f[dk0:]
        nz = vals > 0.0
        if np.any(nz):
            ks = (k0_base + dk0 + np.flatnonzero(nz)).astype(np.float64)
            vals_nz = vals[nz]
            yA = ks / L
            yB = yA + eps
            env = np.full_like(yA, abel_max)
            mL = yB <= r_f
            if np.any(mL):
                env[mL] = _abel_kernel_vec(r_f, d_f, yB[mL])
            mR = yA >= r_f
            if np.any(mR):
                env[mR] = _abel_kernel_vec(r_f, d_f, yA[mR])
            acc = float(np.sum(vals_nz * env * np.exp(-kap_f * ks / L)))
    drop_term = abel_max * math.exp(-kap_f * (r_f - d_f - eps)) * edrop
    return min(1.0, (c_hi_f * (acc + drop_term) / UNIT40) / den)


def build_abel_query_lo(
    n: int,
    w: int,
    L: int,
    dc: Fraction,
    kappa: Fraction,
    row_lo: List[int],
    k0_base: int,
    c_lo: Dyad,
    r: Fraction,
    d: Fraction,
) -> Tuple[dict, Dyad]:
    """Build adaptive peak-centered `AbelQueryLo` maximizing certified lower bound `targetFL`."""
    k_len = len(row_lo)
    dk_start = max(0, math.floor(float(r) * L) + 1 - k0_base)
    dk_end = k_len
    while dk_start < dk_end and row_lo[dk_start] == 0:
        dk_start += 1
    while dk_end > dk_start and row_lo[dk_end - 1] == 0:
        dk_end -= 1

    max_arc_hi = arccos_witness_hi(r / (r + d), 10**7)
    abel_max_hi = rat_to_dyad_hi(2 * (r + d) / d * max_arc_hi)
    den_hi = DYAD_ONE.add_hi(64, dyad_of_nat(2).mul_hi(64, abel_max_hi).div_hi(64, dyad_of_nat(n)))

    slices = []
    acc = DYAD_ZERO
    if dk_start < dk_end:
        # Physical-scale zones around peak y = r + d
        cuts = [dk_start]
        for off in (float(d), float(d) + 0.4, float(d) + 1.5, float(d) + 4.0, float(d) + 9.0):
            cuts.append(max(cuts[-1], min(dk_end, math.ceil((float(r) + off) * L) - k0_base)))
        cuts.append(dk_end)
        segs = []
        for c0, c1, np_ in zip(cuts[:-1], cuts[1:], (8, 8, 10, 8, 6, 4)):
            segs.extend(partition_range(c0, c1, np_))
        for s0, s1 in segs:
            s_sum = sum(row_lo[s0:s1])
            if s_sum <= 0:
                continue
            k_lo = k0_base + s0
            k_hi = k0_base + s1 - 1
            yA = Fraction(k_lo, L)
            yB = Fraction(k_hi, L) + w * dc
            th1A, th2A, valA = make_abel_pt_lo_witness(r + d, d, yA)
            th1B, th2B, valB = make_abel_pt_lo_witness(r + d, d, yB)
            env_lo = valA if valA.le(valB) else valB
            if env_lo.m > 0:
                exp_lo = exp_lo_q(-kappa * k_hi / L)
                wt_lo = env_lo.mul_lo(64, exp_lo)
                term = wt_lo.mul_lo(64, dyad_of_nat(s_sum))
                acc = acc.add_lo(64, term)
                slices.append(
                    {
                        "s0": s0,
                        "len": s1 - s0,
                        "θ1LoA": th1A,
                        "θ2HiA": th2A,
                        "valLoA": valA,
                        "θ1LoB": th1B,
                        "θ2HiB": th2B,
                        "valLoB": valB,
                    }
                )

    num_lo = c_lo.mul_lo(64, acc).div_lo(64, dyad_of_nat(UNIT40))
    target_fl = num_lo.div_lo(64, den_hi)
    query = {"r": r, "δ": d, "maxArcHi": max_arc_hi, "targetFL": target_fl, "slices": slices}
    return query, target_fl


def build_abel_query_hi(
    n: int,
    w: int,
    L: int,
    dc: Fraction,
    kappa: Fraction,
    row_hi: List[int],
    edrop: int,
    k0_base: int,
    c_hi: Dyad,
    r: Fraction,
    d: Fraction,
) -> Tuple[dict, Dyad]:
    """Build adaptive peak-centered contiguous `AbelQueryHi` minimizing certified upper bound."""
    k_len = len(row_hi)
    max_k_zero = math.floor(L * (r - d - w * dc))
    dk_min = max(0, min(k_len, max_k_zero - k0_base + 1))

    max_arc_hi = arccos_witness_hi((r - d) / r, 10**7)
    abel_max_hi = rat_to_dyad_hi(2 * r / d * max_arc_hi)
    drop_arg = -kappa * (r - d - w * dc)
    assert exp_hi_q_ok(drop_arg)
    den_sub = dyad_of_nat(2).mul_hi(64, abel_max_hi).div_hi(64, dyad_of_nat(n))
    den_lo = DYAD_ONE.sub_lo(den_sub)
    assert den_lo.m > 0

    dk_left_end = max(dk_min, min(k_len, math.floor(L * (r - w * dc)) - k0_base + 1))
    dk_right_start = max(dk_left_end, min(k_len, math.ceil(L * r) - k0_base))
    # Physical-scale right zones: [r, r+0.4], [r+0.4, r+1.5], [r+1.5, r+4.0], [r+4.0, r+9.0], [r+9.0, end]
    cuts = [dk_right_start]
    for off in (0.4, 1.5, 4.0, 9.0):
        cuts.append(max(cuts[-1], min(k_len, math.ceil((float(r) + off) * L) - k0_base)))
    cuts.append(k_len)

    segs = []
    segs.extend(("left", a, b) for a, b in partition_range(dk_min, dk_left_end, 8))
    segs.extend(("peak", a, b) for a, b in partition_range(dk_left_end, dk_right_start, 6))
    for c0, c1, np_ in zip(cuts[:-1], cuts[1:], (10, 10, 8, 4, 3)):
        segs.extend(("right", a, b) for a, b in partition_range(c0, c1, np_))

    slices = []
    acc = DYAD_ZERO
    for kind, s0, s1 in segs:
        k_lo = k0_base + s0
        k_hi = k0_base + s1 - 1
        yA = Fraction(k_lo, L)
        yB = Fraction(k_hi, L) + w * dc
        if kind == "peak":
            is_peak = True
            th1, th2, val_hi = Fraction(0), Fraction(0), abel_max_hi
        elif kind == "left":
            assert yB <= r
            is_peak = False
            th1, th2, val_hi = make_abel_pt_hi_witness(r, d, yB)
        else:
            assert r <= yA
            is_peak = False
            th1, th2, val_hi = make_abel_pt_hi_witness(r, d, yA)
        exp_arg = -kappa * k_lo / L
        assert exp_hi_q_ok(exp_arg)
        wt_hi = val_hi.mul_hi(64, exp_hi_q(exp_arg))
        s_sum = sum(row_hi[s0:s1])
        term = wt_hi.mul_hi(64, dyad_of_nat(s_sum))
        acc = acc.add_hi(64, term)
        slices.append(
            {
                "s0": s0,
                "len": s1 - s0,
                "isPeak": is_peak,
                "θ1Hi": th1,
                "θ2Lo": th2,
                "valHi": val_hi,
            }
        )

    drop_term = abel_max_hi.mul_hi(64, exp_hi_q(drop_arg)).mul_hi(64, dyad_of_nat(edrop))
    total_num = c_hi.mul_hi(64, acc.add_hi(64, drop_term)).div_hi(64, dyad_of_nat(UNIT40))
    target_fh = total_num.div_hi(64, den_lo)
    query = {
        "r": r,
        "δ": d,
        "maxArcHi": max_arc_hi,
        "targetFH": target_fh,
        "dkMin": dk_min,
        "slices": slices,
    }
    return query, target_fh


# =============================================================================
# Section 5: Pure-ℕ 2D Cyclic Enclosure (`verifyCyclic2D`) & Gaussian Lower Bound
# =============================================================================


def build_acos_tree_py(acos_cert: dict) -> List[Tuple[Dyad, Dyad]]:
    lo_vals, hi_vals = acos_cert["loVals"], acos_cert["hiVals"]
    tree = []
    for k in range(1024):
        lo = rat_to_dyad_lo(lo_vals[k + 1]).div_lo(64, PI_HI)
        hi = rat_to_dyad_hi(hi_vals[k]).div_hi(64, PI_LO)
        tree.append((lo, hi))
    return tree


def bin_idx_lo_nat(B_lo: int, dP: Fraction, x: Fraction, y: Fraction) -> int:
    num = x.numerator * y.numerator * dP.denominator
    den = x.denominator * y.denominator * dP.numerator
    return min(B_lo, num // den)


def bin_idx_hi_nat(B_hi: int, dP: Fraction, x: Fraction, y: Fraction) -> int:
    num = x.numerator * y.numerator * dP.denominator
    den = x.denominator * y.denominator * dP.numerator
    if num <= B_hi * den:
        return min(B_hi, (num + den - 1) // den)
    return B_hi + 1


def verify_cyclic_2d_exact(acos_cert: dict, cert: dict) -> Tuple[bool, Dyad, Dyad]:
    """Bit-for-bit mirror of pure-ℕ `verifyCyclic2D` in `CyclicEngine.lean`."""
    n, w, wr = cert["n"], cert["w"], cert["wr"]
    eta, a_lo, a_hi, dP = cert["η"], cert["aLo"], cert["aHi"], cert["ΔP"]
    B_lo, B_hi = cert["B_lo"], cert["B_hi"]
    rW, FLW, FHW = cert["rW"], cert["FLW"], cert["FHW"]
    rWr, FLWr, FHWr = cert["rWr"], cert["FLWr"], cert["FHWr"]

    var_w = Fraction(w * (n - w), n - 1)
    var_wr = Fraction(wr * (n - wr), n - 1)
    a2 = 2 * var_w * var_wr * eta
    assert a_lo * a_lo <= a2 <= a_hi * a_hi
    assert B_lo < 1024 and B_hi + 1 < 1024

    Mw = len(rW) - 1
    Mwr = len(rWr) - 1
    acos_tree = build_acos_tree_py(acos_cert)

    q_lo = [DYAD_ZERO] * (B_lo + 1)
    for i in range(Mw + 1):
        mW = FLW[i].sub_lo(FLW[i + 1]) if i < Mw else FLW[Mw]
        if mW.m == 0:
            continue
        x = rW[i]
        for j in range(Mwr + 1):
            mWr = FLWr[j].sub_lo(FLWr[j + 1]) if j < Mwr else FLWr[Mwr]
            if mWr.m == 0:
                continue
            b = bin_idx_lo_nat(B_lo, dP, x, rWr[j])
            q_lo[b] = q_lo[b].add_lo(64, mW.mul_lo(64, mWr))

    q_hi = [DYAD_ZERO] * (B_hi + 2)
    for i in range(Mw + 1):
        mW = FHW[i].sub_hi(64, FHW[i + 1]) if i < Mw else FHW[Mw]
        if mW.m == 0:
            continue
        x = rW[i + 1] if i < Mw else Fraction(w)
        for j in range(Mwr + 1):
            mWr = FHWr[j].sub_hi(64, FHWr[j + 1]) if j < Mwr else FHWr[Mwr]
            if mWr.m == 0:
                continue
            y = rWr[j + 1] if j < Mwr else Fraction(wr)
            b = bin_idx_hi_nat(B_hi, dP, x, y)
            q_hi[b] = q_hi[b].add_hi(64, mW.mul_hi(64, mWr))

    suf_lo = [DYAD_ZERO] * (B_lo + 1)
    acc = DYAD_ZERO
    for b in range(B_lo, -1, -1):
        acc = acc.add_lo(64, q_lo[b])
        suf_lo[b] = acc

    suf_hi = [DYAD_ZERO] * (B_hi + 2)
    acc = DYAD_ZERO
    for b in range(B_hi + 1, -1, -1):
        acc = acc.add_hi(64, q_hi[b])
        suf_hi[b] = acc

    n_inv_hi = DYAD_ONE.div_hi(64, dyad_of_nat(n))
    half_minus_n_lo = Dyad(1, -1).sub_lo(n_inv_hi)

    A_hi = a_hi.numerator * dP.denominator
    D_hi = dP.numerator * a_hi.denominator
    A_lo = a_lo.numerator * dP.denominator
    D_lo = dP.numerator * a_lo.denominator

    lo_sum = DYAD_ZERO
    for b1 in range(B_lo + 1):
        if q_lo[b1].m == 0:
            continue
        inner = DYAD_ZERO
        for b2 in range(B_lo + 1):
            if A_hi * A_hi <= (b1 * b1 + b2 * b2) * D_hi * D_hi:
                inner = inner.add_lo(64, suf_lo[b2].mul_lo(64, half_minus_n_lo))
                break
            if q_lo[b2].m == 0 or (b1 + b2) * D_hi < A_hi:
                continue
            diff = abs(b1 - b2)
            idx = min(1023, ((A_hi * A_hi - diff * diff * D_hi * D_hi) * 512) // (2 * b1 * b2 * D_hi * D_hi))
            psi = acos_tree[idx][0].sub_lo(n_inv_hi)
            inner = inner.add_lo(64, q_lo[b2].mul_lo(64, psi))
        lo_sum = lo_sum.add_lo(64, q_lo[b1].mul_lo(64, inner))

    hi_sum = DYAD_ZERO
    for b1 in range(B_hi + 2):
        if q_hi[b1].m == 0:
            continue
        if b1 > B_hi or A_lo <= b1 * D_lo:
            hi_sum = hi_sum.add_hi(64, q_hi[b1].mul_hi(64, suf_hi[0]))
            continue
        inner = DYAD_ZERO
        for b2 in range(B_hi + 2):
            if b2 > B_hi or A_lo <= b2 * D_lo:
                inner = inner.add_hi(64, suf_hi[b2])
                break
            if q_hi[b2].m == 0 or (b1 + b2) * D_lo < A_lo:
                continue
            diff = abs(b1 - b2)
            if A_lo <= b1 * D_lo or A_lo <= b2 * D_lo or A_lo <= diff * D_lo:
                psi = DYAD_ONE
            else:
                idx = min(1023, ((A_lo * A_lo - diff * diff * D_lo * D_lo) * 512) // (2 * b1 * b2 * D_lo * D_lo))
                s_val = acos_tree[idx][1].add_hi(64, n_inv_hi)
                psi = s_val if s_val.le(DYAD_ONE) else DYAD_ONE
            inner = inner.add_hi(64, q_hi[b2].mul_hi(64, psi))
        hi_sum = hi_sum.add_hi(64, q_hi[b1].mul_hi(64, inner))

    ok = cert["lCycLo"].le(lo_sum) and hi_sum.le(cert["uCycHi"])
    return ok, lo_sum, hi_sum


def build_gauss_lower_cert(eta: int, n_strips: int = 1000) -> Tuple[dict, Dyad]:
    u_star = math.sqrt(2.0 * eta)
    u_lo = max(1.0, u_star - 12.0)
    u_hi = u_star + 22.0
    u = [Fraction(round((u_lo + (u_hi - u_lo) * i / n_strips) * 1000), 1000) for i in range(n_strips + 1)]
    # Ensure strict monotonicity
    for i in range(len(u) - 1):
        assert u[i] < u[i + 1], f"non-monotone u at {i}"
    acc = DYAD_ZERO
    for i in range(n_strips):
        a, b = u[i], u[i + 1]
        term = rat_to_dyad_lo(b - a).mul_lo(64, rat_to_dyad_lo(a)).mul_lo(64, exp_lo_q(-b - 2 * Fraction(eta) / a))
        acc = acc.add_lo(64, term)
    return {"η": Fraction(eta), "u": u, "targetLo": acc}, acc


# =============================================================================
# Section 6: Lean Code Emitters (`FourierBounds/HQC1/Data/*.lean`)
# =============================================================================


def emit_plan1d_lean(plan: dict) -> str:
    if plan["kind"] == "one":
        return ".one"
    if plan["kind"] == "square":
        return f"(.square {emit_plan1d_lean(plan['arg'])} {plan['off']} {plan['len']})"
    return f"(.join {emit_plan1d_lean(plan['a'])} {emit_plan1d_lean(plan['b'])} {plan['off']} {plan['len']})"


def emit_merge_plan_flat(plan: dict, prefix: str = "pn") -> Tuple[List[str], str]:
    """Emit a `MergePlan` as flat `private def pn_i : MergePlan := ...` bindings."""
    lines: List[str] = []
    counter = [0]

    def walk(p: dict) -> str:
        kind = p["kind"]
        if kind == "bin":
            v = p["v"]
            v_str = f"({v})" if v < 0 else str(v)
            expr = f"MergePlan.bin {v_str} {p['c']} {p['wMax']}"
        elif kind == "repack":
            sub = walk(p["p"])
            expr = f"MergePlan.repack {sub} {p['newStride']}"
        elif kind == "shear":
            sub = walk(p["p"])
            ds = p["ds"]
            ds_str = f"({ds})" if ds < 0 else str(ds)
            expr = f"MergePlan.shear {sub} {ds_str} {p['newStride']}"
        else:
            sa = walk(p["a"])
            sb = walk(p["b"])
            expr = f"MergePlan.mul {sa} {sb} {p['aOff']} {p['aLenNew']} {p['kOff']} {p['kLenNew']}"
        idx = counter[0]
        counter[0] += 1
        name = f"{prefix}_{idx}"
        lines.append(f"def {name} : MergePlan := {expr}")
        return name

    root = walk(plan)
    return lines, root


def emit_abel_query_lo_lean(q: dict) -> str:
    sl_strs = []
    for sl in q["slices"]:
        sl_strs.append(
            f"⟨{sl['s0']}, {sl['len']}, {rat_lean(sl['θ1LoA'])}, {rat_lean(sl['θ2HiA'])}, {sl['valLoA'].lean_str()}, "
            f"{rat_lean(sl['θ1LoB'])}, {rat_lean(sl['θ2HiB'])}, {sl['valLoB'].lean_str()}⟩"
        )
    return (
        f"⟨{rat_lean(q['r'])}, {rat_lean(q['δ'])}, {rat_lean(q['maxArcHi'])}, {q['targetFL'].lean_str()}, "
        f"[{', '.join(sl_strs)}]⟩"
    )


def emit_abel_query_hi_lean(q: dict) -> str:
    sl_strs = []
    for sl in q["slices"]:
        pk = "true" if sl["isPeak"] else "false"
        sl_strs.append(
            f"⟨{sl['s0']}, {sl['len']}, {pk}, {rat_lean(sl['θ1Hi'])}, {rat_lean(sl['θ2Lo'])}, {sl['valHi'].lean_str()}⟩"
        )
    return (
        f"⟨{rat_lean(q['r'])}, {rat_lean(q['δ'])}, {rat_lean(q['maxArcHi'])}, {q['targetFH'].lean_str()}, "
        f"{q['dkMin']}, [{', '.join(sl_strs)}]⟩"
    )


def emit_all_data_files(
    data_dir: Path,
    pw_plan: dict,
    pw_target: int,
    m2_certs: Dict[int, dict],
    cos300: dict,
    cos550: dict,
    acos_cert: dict,
    gauss_certs: Dict[int, dict],
    tilt_data: Dict[str, List[dict]],
    radial_grids: Dict[str, List[Fraction]],
    radial_bounds: Dict[str, Tuple[List[Dyad], List[Dyad], List[int], List[int]]],
    cyclic_certs: Dict[int, dict],
) -> Dict[str, List[int]]:
    data_dir.mkdir(parents=True, exist_ok=True)

    def _write_if_changed(path: Path, text: str) -> None:
        if not path.exists() or path.read_text() != text:
            path.write_text(text)

    # 1. Model2Data.lean
    m2_lines = [
        "module",
        "",
        "public import FourierBounds.Cert.Model2Engine",
        "",
        "@[expose] public section",
        "",
        "namespace FourierBounds.HQC1.Data",
        "open FourierBounds.Cert",
        "",
        f"def pwPlan : Plan1D := {emit_plan1d_lean(pw_plan)}",
        f"def pwTarget : ℕ := {pw_target}",
        "",
    ]
    for eta in (40, 100, 200, 275):
        c = m2_certs[eta]
        p_str = emit_fin9_poly_lean(c["P"])
        q_str = emit_fin9_poly_lean(c["Q"])
        m2_lines.append(
            f"def model2Cert_{eta} : Model2Cert :=\n"
            f"  ⟨{c['n']}, {c['w']}, {c['wr']}, {rat_lean(c['eta'])}, {rat_lean(c['aLo'])},\n"
            f"   {rat_lean(c['κ'])}, {rat_lean(c['T'])}, {c['K']},\n"
            f"   {p_str},\n"
            f"   {q_str},\n"
            f"   pwTarget, {rat_lean(c['sqrtDenHi'])}, {rat_lean(c['sqrtNumLo'])}, {c['targetQ']}⟩\n"
        )
    m2_lines.append("end FourierBounds.HQC1.Data\n")
    _write_if_changed(data_dir / "Model2Data.lean", "\n".join(m2_lines))

    # 2. BaseData.lean
    base_lines = [
        "module",
        "",
        "public import FourierBounds.Cert.CyclicEngine",
        "",
        "@[expose] public section",
        "",
        "namespace FourierBounds.HQC1.Data",
        "open FourierBounds.Cert",
        "",
        chunk_array_lean("cos200Bounds", "ℕ", [str(x) for x in cos300["bounds"]]),
        f"def cosBin200 : CosBinCert := ⟨{cos300['n']}, {cos300['L']}, {rat_lean(cos300['δc'])}, cos200Bounds⟩",
        "",
        chunk_array_lean("cos480Bounds", "ℕ", [str(x) for x in cos550["bounds"]]),
        f"def cosBin480 : CosBinCert := ⟨{cos550['n']}, {cos550['L']}, {rat_lean(cos550['δc'])}, cos480Bounds⟩",
        "",
        chunk_array_lean("acosLoVals", "ℚ", [rat_lean(x) for x in acos_cert["loVals"]]),
        "",
        chunk_array_lean("acosHiVals", "ℚ", [rat_lean(x) for x in acos_cert["hiVals"]]),
        "def acosTable : AcosTableCert := ⟨acosLoVals, acosHiVals⟩",
        "",
    ]
    for eta in sorted(gauss_certs.keys()):
        gc = gauss_certs[eta]
        base_lines.append(chunk_array_lean(f"gaussU_{eta}", "ℚ", [rat_lean(x) for x in gc["u"]]))
        base_lines.append(
            f"def gaussCert_{eta} : GaussLowerCert := ⟨{rat_lean(gc['η'])}, gaussU_{eta}, {gc['targetLo'].lean_str()}⟩\n"
        )
    base_lines.append("end FourierBounds.HQC1.Data\n")
    _write_if_changed(data_dir / "BaseData.lean", "\n".join(base_lines))

    # 3. Active TiltLo / TiltHi data files
    active_tilts: Dict[str, List[int]] = {"WLo": [], "WHi": [], "WrLo": [], "WrHi": []}
    written_tilt_files = set()
    for label, wt in [("W", 67), ("Wr", 76)]:
        for t in tilt_data[label]:
            idx = t["idx"]
            cos_name = "cosBin200" if t["L"] == 200 else "cosBin480"
            slope_s = f"({t['slope']})" if t["slope"] < 0 else str(t["slope"])
            if t["queriesLo"]:
                active_tilts[f"{label}Lo"].append(idx)
                sub_ns = f"TiltLo{label}_{idx}"
                p_lines, root = emit_merge_plan_flat(t["planLo"], "pl")
                q_lines = []
                for qi, (_, q) in enumerate(t["queriesLo"]):
                    q_lines.append(f"def ql_{qi} : AbelQueryLo := {emit_abel_query_lo_lean(q)}")
                q_list_def = chunk_list_lean("queries", "AbelQueryLo", [f"ql_{qi}" for qi in range(len(t["queriesLo"]))])
                src = [
                    "module",
                    "",
                    "public import FourierBounds.HQC1.Data.BaseData",
                    "",
                    "@[expose] public section",
                    "",
                    "namespace FourierBounds.HQC1.Data",
                    "open FourierBounds.Cert",
                    "",
                    f"namespace {sub_ns}",
                    *p_lines,
                    "",
                    *q_lines,
                    "",
                    q_list_def,
                    f"end {sub_ns}",
                    "",
                    f"def tiltLo{label}_{idx} : TiltLoCert :=",
                    f"  ⟨{cos_name}, {wt}, {rat_lean(t['κ'])}, {rat_lean(t['T'])}, {slope_s}, {sub_ns}.{root}, {sub_ns}.queries⟩",
                    "",
                    "end FourierBounds.HQC1.Data",
                    "",
                ]
                fname = f"TiltLo{label}_{idx}.lean"
                written_tilt_files.add(fname)
                _write_if_changed(data_dir / fname, "\n".join(src))
            if t["queriesHi"]:
                active_tilts[f"{label}Hi"].append(idx)
                sub_ns = f"TiltHi{label}_{idx}"
                p_lines, root = emit_merge_plan_flat(t["planHi"], "ph")
                q_lines = []
                for qi, (_, q) in enumerate(t["queriesHi"]):
                    q_lines.append(f"def qh_{qi} : AbelQueryHi := {emit_abel_query_hi_lean(q)}")
                q_list_def = chunk_list_lean("queries", "AbelQueryHi", [f"qh_{qi}" for qi in range(len(t["queriesHi"]))])
                src = [
                    "module",
                    "",
                    "public import FourierBounds.HQC1.Data.BaseData",
                    "",
                    "@[expose] public section",
                    "",
                    "namespace FourierBounds.HQC1.Data",
                    "open FourierBounds.Cert",
                    "",
                    f"namespace {sub_ns}",
                    *p_lines,
                    "",
                    *q_lines,
                    "",
                    q_list_def,
                    f"end {sub_ns}",
                    "",
                    f"def tiltHi{label}_{idx} : TiltHiCert :=",
                    f"  ⟨{cos_name}, {wt}, {rat_lean(t['κ'])}, {rat_lean(t['T'])}, {slope_s}, {sub_ns}.{root}, {sub_ns}.queries⟩",
                    "",
                    "end FourierBounds.HQC1.Data",
                    "",
                ]
                fname = f"TiltHi{label}_{idx}.lean"
                written_tilt_files.add(fname)
                _write_if_changed(data_dir / fname, "\n".join(src))

    for stale in list(data_dir.glob("TiltLo*.lean")) + list(data_dir.glob("TiltHi*.lean")):
        if stale.name not in written_tilt_files:
            stale.unlink()

    # 4. Cyclic2DData.lean
    c2d_lines = [
        "module",
        "",
        "public import FourierBounds.Cert.CyclicEngine",
        "",
        "@[expose] public section",
        "",
        "namespace FourierBounds.HQC1.Data",
        "open FourierBounds.Cert",
        "",
        chunk_array_lean("rW", "ℚ", [rat_lean(x) for x in radial_grids["W"]]),
        "",
        chunk_array_lean("FLW", "Dyad", [x.lean_str() for x in radial_bounds["W"][0]]),
        "",
        chunk_array_lean("FHW", "Dyad", [x.lean_str() for x in radial_bounds["W"][1]]),
        "",
        chunk_array_lean("rWr", "ℚ", [rat_lean(x) for x in radial_grids["Wr"]]),
        "",
        chunk_array_lean("FLWr", "Dyad", [x.lean_str() for x in radial_bounds["Wr"][0]]),
        "",
        chunk_array_lean("FHWr", "Dyad", [x.lean_str() for x in radial_bounds["Wr"][1]]),
        "",
    ]
    for eta in (40, 100, 200, 275):
        c = cyclic_certs[eta]
        c2d_lines.append(
            f"def cyclic2DCert_{eta} : Cyclic2DCert :=\n"
            f"  ⟨{c['n']}, {c['w']}, {c['wr']}, {rat_lean(c['η'])}, {rat_lean(c['aLo'])}, {rat_lean(c['aHi'])},\n"
            f"   {rat_lean(c['ΔP'])}, {c['B_lo']}, {c['B_hi']},\n"
            f"   rW, FLW, FHW, rWr, FLWr, FHWr,\n"
            f"   {c['lCycLo'].lean_str()}, {c['uCycHi'].lean_str()}⟩\n"
        )
    c2d_lines.append("end FourierBounds.HQC1.Data\n")
    _write_if_changed(data_dir / "Cyclic2DData.lean", "\n".join(c2d_lines))
    return active_tilts


# =============================================================================
# Section 7: Main HQC-1 Pipeline (`--dry-run` and `--emit`)
# =============================================================================


def solve_tilt_T_slope(L: int, cnt: Dict[int, int], w: int, kappa_f: float) -> Tuple[Fraction, int]:
    lo_t, hi_t = 1e-6, 1.0
    for _ in range(60):
        mid = math.sqrt(lo_t * hi_t)
        ew = 0.0
        for v in range(-L, L + 1):
            c = cnt[v]
            if c == 0:
                continue
            x = mid * math.exp(kappa_f * v / L)
            ew += c * (x / (1.0 + x))
        if ew < w:
            lo_t = mid
        else:
            hi_t = mid
    T_f = math.sqrt(lo_t * hi_t)
    ek = 0.0
    for v in range(-L, L + 1):
        c = cnt[v]
        if c == 0:
            continue
        x = T_f * math.exp(kappa_f * v / L)
        ek += c * v * (x / (1.0 + x))
    return float_to_rat(T_f, 10**6), int(round(ek / w))


def make_radial_grid(w: int) -> List[Fraction]:
    """Compact saddle-focused radial grid."""
    pts = [Fraction(0)]
    if w == 67:
        segs = [(0, 14, Fraction(1)), (14, 21, Fraction(1, 2)), (21, 24, Fraction(1, 6)), (24, 33, Fraction(1, 8)), (33, 44, Fraction(1, 2)), (44, 60, Fraction(2))]
    else:
        segs = [(0, 16, Fraction(1)), (16, 23, Fraction(1, 2)), (23, 27, Fraction(1, 6)), (27, 36, Fraction(1, 8)), (36, 48, Fraction(1, 2)), (48, 66, Fraction(2))]
    for a, b, step in segs:
        x = Fraction(a) + step
        while x <= b:
            pts.append(x)
            x += step
    return pts


def run_pipeline(emit: bool, save_cache: Optional[str] = None, load_cache: Optional[str] = None) -> int:
    t0 = time.time()
    if load_cache:
        print(f"Loading cached pipeline data from {load_cache}...", flush=True)
        with open(load_cache, "rb") as f:
            cached = pickle.load(f)
        if emit:
            data_dir = Path(__file__).resolve().parent.parent / "FourierBounds" / "HQC1" / "Data"
            print(f"[5] Emitting Lean data files to {data_dir}...", flush=True)
            active = emit_all_data_files(
                data_dir,
                cached["pw_plan"],
                cached["pw_target"],
                cached["m2_certs"],
                cached["cos300"],
                cached["cos550"],
                cached["acos_cert"],
                cached["gauss_certs"],
                cached["tilt_data"],
                cached["radial_grids"],
                cached["radial_bounds"],
                cached["cyclic_certs"],
            )
            print(f"    Emitted active tilts: {active}", flush=True)
        print(f"=== Finished from cache in {time.time() - t0:.1f}s ===", flush=True)
        return 0
    n, w, wr = 17669, 67, 76
    print(f"=== HQC-1 Certificate Pipeline (n={n}, w={w}, wr={wr}, mixed L=200/480) ===", flush=True)

    # 0. AcosTableCert
    print("[0] Building & verifying AcosTableCert (1025 points)...", flush=True)
    acos_cert = build_acos_table()
    assert verify_acos_table_exact(acos_cert)
    print("    verifyAcosTable = True", flush=True)

    # 1. Model 2 PW + 4 eta values
    print("[1] Building & verifying 1D Plan1D for PW(17669, 67, 76)...", flush=True)
    pw_plan, pw_target = build_pw_plan1d(n, w, wr)
    assert verify_pw_exact(n, w, wr, pw_plan, pw_target)
    print(f"    verifyPW = True, pwTarget/2^64 = {pw_target / UNIT64:.10e}", flush=True)

    m2_targets = [(40, 5219, 256), (100, 13819, 512), (200, 28280, 512), (275, 39192, 2048)]
    m2_certs = {}
    m2_bounds = {}
    for eta, tq, K_eta in m2_targets:
        cert = build_model2_cert(n, w, wr, eta, pw_target, tq, K=K_eta)
        ok, tot = verify_model2_exact(cert)
        print(f"    Model2 eta={eta:3d} (K={K_eta:4d}): ok={ok}, boundHi=2^({tot.to_log2():.4f}) <= 2^(-{tq/100:.2f})", flush=True)
        assert ok, f"Model2 failed at eta={eta}"
        m2_certs[eta] = cert
        m2_bounds[eta] = tot

    # 2. Mixed-L cosine quantizations (L=200 and L=480)
    print("[2] Building & verifying CosBinCert (L=200 and L=480)...", flush=True)
    cos300 = build_cos_bins(n, 200)
    cos550 = build_cos_bins(n, 480)
    cnt300 = cos_bin_counts(cos300)
    cnt550 = cos_bin_counts(cos550)
    print(f"    cosBin200: ok=True, δc={float(cos300['δc']):.7f}; cosBin480: ok=True, δc={float(cos550['δc']):.7f}", flush=True)

    # 3. Per-tilt 2D DP for w=67 and wr=76 (7 compact tilts)
    kappas_spec = [
        (0.00, 200),
        (0.40, 200),
        (0.75, 480),
        (1.10, 480),
        (1.55, 480),
        (2.20, 200),
        (3.00, 200),
    ]
    deltas = [
        Fraction(6, 100),
        Fraction(9, 100),
        Fraction(12, 100),
        Fraction(18, 100),
        Fraction(28, 100),
        Fraction(45, 100),
    ]

    tilt_data: Dict[str, List[dict]] = {}
    radial_grids: Dict[str, List[Fraction]] = {}
    radial_bounds: Dict[str, Tuple[List[Dyad], List[Dyad], List[int], List[int]]] = {}

    for label, wt in [("W", w), ("Wr", wr)]:
        print(f"[3.{label}] Running {len(kappas_spec)} tilted 2D DPs for w={wt}...", flush=True)
        tilts = []
        den_comb = dyad_of_nat(math.comb(n, wt))
        for idx, (kf, L_val) in enumerate(kappas_spec):
            cos_c = cos300 if L_val == 200 else cos550
            cnt = cnt300 if L_val == 200 else cnt550
            kq = float_to_rat(kf, 100)
            Tq, slope = solve_tilt_T_slope(L_val, cnt, wt, float(kq))
            t1 = time.time()
            q_tab, z_lo, z_hi = build_tilt_tables_exact(L_val, cnt, kq, Tq)
            plan_lo, max_s_lo = design_merge_plan_fft(L_val, cnt, wt, slope, q_tab, is_hi=False, tau=1e-10)
            plan_hi, max_s_hi = design_merge_plan_fft(L_val, cnt, wt, slope, q_tab, is_hi=True, tau=1e-10)
            assert plan_slope(plan_lo) == slope and plan_slope(plan_hi) == slope
            w_lo = eval_plan_lo_exact(plan_lo, q_tab)
            u_hi = eval_plan_hi_exact(plan_hi, q_tab)
            dt = time.time() - t1
            row_lo = extract_row_digits(w_lo, wt)
            row_hi = extract_row_digits(u_hi["w"], wt)
            k0_lo = w_lo["k0"] + wt * slope
            k0_hi = u_hi["w"]["k0"] + wt * slope
            t_inv_lo = DYAD_ONE.div_lo(64, rat_to_dyad_hi(Tq))
            c_lo = t_inv_lo.pow_lo_aux(64, 16, wt).mul_lo(64, z_lo).div_lo(64, den_comb)
            t_inv_hi = DYAD_ONE.div_hi(64, rat_to_dyad_lo(Tq))
            c_hi = t_inv_hi.pow_hi_aux(64, 16, wt).mul_hi(64, z_hi).div_hi(64, den_comb)
            print(
                f"    tilt[{idx}] κ={float(kq):.2f} (L={L_val}), slope={slope:4d}: "
                f"Lo(kLen={w_lo['kLen']:4d}, s={max_s_lo:4d}), Hi(kLen={u_hi['w']['kLen']:4d}, s={max_s_hi:4d}, edrop={u_hi['edrop']}), ({dt:.1f}s)",
                flush=True,
            )
            tilts.append(
                {
                    "idx": idx,
                    "L": L_val,
                    "δc": cos_c["δc"],
                    "κ": kq,
                    "T": Tq,
                    "slope": slope,
                    "planLo": plan_lo,
                    "planHi": plan_hi,
                    "rowLo": row_lo,
                    "rowHi": row_hi,
                    "rowLoF": np.array(row_lo, dtype=np.float64),
                    "rowHiF": np.array(row_hi, dtype=np.float64),
                    "k0Lo": k0_lo,
                    "k0Hi": k0_hi,
                    "edrop": u_hi["edrop"],
                    "cLo": c_lo,
                    "cHi": c_hi,
                    "queriesLo": [],
                    "queriesHi": [],
                }
            )
        tilt_data[label] = tilts

        # Build radial grid & assign each r_i > 0 to best tilt + delta
        r_grid = make_radial_grid(wt)
        FL = [DYAD_ONE]
        FH = [DYAD_ONE]
        assign_lo = [-1]
        assign_hi = [-1]
        for i_r in range(1, len(r_grid)):
            r = r_grid[i_r]
            r_f = float(r)
            # Fast float64 shortlist: top 2 (tilt, delta) for Lo and top 2 for Hi
            lo_cands = []
            hi_cands = []
            for t_obj in tilts:
                dc_f = float(t_obj["δc"])
                kap_f = float(t_obj["κ"])
                c_lo_f = t_obj["cLo"].to_float()
                c_hi_f = t_obj["cHi"].to_float()
                for d in deltas:
                    if d >= r:
                        continue
                    d_f = float(d)
                    est_l = est_abel_lo_float(n, wt, t_obj["L"], dc_f, kap_f, t_obj["rowLoF"], t_obj["k0Lo"], c_lo_f, r_f, d_f)
                    if est_l > 0.0:
                        lo_cands.append((est_l, t_obj["idx"], d))
                    est_h = est_abel_hi_float(n, wt, t_obj["L"], dc_f, kap_f, t_obj["rowHiF"], t_obj["edrop"], t_obj["k0Hi"], c_hi_f, r_f, d_f)
                    hi_cands.append((est_h, t_obj["idx"], d))
            lo_cands.sort(key=lambda x: -x[0])
            hi_cands.sort(key=lambda x: x[0])

            best_fl = DYAD_ZERO
            best_lo_q = None
            best_lo_t = -1
            for _, tidx, d in lo_cands[:3]:
                t_obj = tilts[tidx]
                q_lo, fl = build_abel_query_lo(
                    n, wt, t_obj["L"], t_obj["δc"], t_obj["κ"], t_obj["rowLo"], t_obj["k0Lo"], t_obj["cLo"], r, d
                )
                if best_fl.lt(fl):
                    best_fl = fl
                    best_lo_q = q_lo
                    best_lo_t = tidx

            best_fh = DYAD_ONE
            best_hi_q = None
            best_hi_t = -1
            for _, tidx, d in hi_cands[:3]:
                t_obj = tilts[tidx]
                q_hi, fh = build_abel_query_hi(
                    n, wt, t_obj["L"], t_obj["δc"], t_obj["κ"], t_obj["rowHi"], t_obj["edrop"], t_obj["k0Hi"], t_obj["cHi"], r, d
                )
                if fh.lt(best_fh):
                    best_fh = fh
                    best_hi_q = q_hi
                    best_hi_t = tidx

            # Enforce monotonicity on FL (lower bound can only be clamped down to prev FL)
            if FL[-1].lt(best_fl):
                best_fl = FL[-1]
                if best_lo_q is not None:
                    best_lo_q["targetFL"] = best_fl
            FL.append(best_fl)
            assign_lo.append(best_lo_t)
            if best_lo_q is not None and best_fl.m > 0:
                tilts[best_lo_t]["queriesLo"].append((i_r, best_lo_q))
            # Enforce monotonicity on FH: if best_fh < FH[-1], record query; else reuse FH[-1]
            if best_fh.lt(FH[-1]):
                FH.append(best_fh)
                assign_hi.append(best_hi_t)
                if best_hi_q is not None and best_fh.lt(DYAD_ONE):
                    tilts[best_hi_t]["queriesHi"].append((i_r, best_hi_q))
            else:
                FH.append(FH[-1])
                assign_hi.append(-1)

        radial_grids[label] = r_grid
        radial_bounds[label] = (FL, FH, assign_lo, assign_hi)
        qlo_counts = [(t["idx"], len(t["queriesLo"])) for t in tilts if t["queriesLo"]]
        qhi_counts = [(t["idx"], len(t["queriesHi"])) for t in tilts if t["queriesHi"]]
        print(
            f"    Grid {label}: M={len(r_grid)-1}, FL[-1]=2^({FL[-1].to_log2():.2f}), FH[-1]=2^({FH[-1].to_log2():.2f})\n"
            f"    Active queries {label}: Lo={qlo_counts}, Hi={qhi_counts}",
            flush=True,
        )

    # 4. 2D Cyclic enclosures & Gaussian lower bound (peak eta=275)
    print("[4] Computing & verifying 2D Cyclic enclosures and Gaussian lower bound (eta=275)...", flush=True)
    gap_targets = {40: 29, 100: 100, 200: 226, 275: 325}
    dP_map = {40: Fraction(2), 100: Fraction(2), 200: Fraction(2), 275: Fraction(2)}
    var_w = Fraction(w * (n - w), n - 1)
    var_wr = Fraction(wr * (n - wr), n - 1)
    cyclic_certs: Dict[int, dict] = {}
    gauss_certs: Dict[int, dict] = {}
    all_ok = True
    for eta in (40, 100, 200, 275):
        A_f = math.sqrt(float(2 * var_w * var_wr * eta))
        a_lo = Fraction(math.floor(A_f * 10**6), 10**6)
        a_hi = Fraction(math.ceil(A_f * 10**6), 10**6)
        dP = dP_map[eta]
        B_lo = min(1000, int(math.ceil(A_f * 1.05 / float(dP))))
        B_hi = min(1000, int(math.ceil(A_f * 1.05 / float(dP))))
        cert2d = {
            "n": n,
            "w": w,
            "wr": wr,
            "η": Fraction(eta),
            "aLo": a_lo,
            "aHi": a_hi,
            "ΔP": dP,
            "B_lo": B_lo,
            "B_hi": B_hi,
            "rW": radial_grids["W"],
            "FLW": radial_bounds["W"][0],
            "FHW": radial_bounds["W"][1],
            "rWr": radial_grids["Wr"],
            "FLWr": radial_bounds["Wr"][0],
            "FHWr": radial_bounds["Wr"][1],
            "lCycLo": DYAD_ZERO,
            "uCycHi": DYAD_ONE,
        }
        ok, lo_sum, hi_sum = verify_cyclic_2d_exact(acos_cert, cert2d)
        cert2d["lCycLo"] = lo_sum
        cert2d["uCycHi"] = hi_sum
        ok2, _, _ = verify_cyclic_2d_exact(acos_cert, cert2d)
        assert ok and ok2
        cyclic_certs[eta] = cert2d
        gap_bits = lo_sum.to_log2() - m2_bounds[eta].to_log2()
        gap_ok = gap_bits >= gap_targets[eta]
        msg = (
            f"    eta={eta:3d} (dP={dP}, B={B_lo}): L_cyc=2^({lo_sum.to_log2():.3f}), U_cyc=2^({hi_sum.to_log2():.3f}), "
            f"gap={gap_bits:.2f} bits (target >= {gap_targets[eta]}, ok={gap_ok})"
        )
        if eta == 275:
            g_cert, g_lo = build_gauss_lower_cert(eta, 2000)
            gauss_certs[eta] = g_cert
            g_ok = hi_sum.lt(g_lo)
            msg += f", L_G=2^({g_lo.to_log2():.3f}), U_cyc < L_G: {g_ok} (+{g_lo.to_log2() - hi_sum.to_log2():.2f} bits)"
            all_ok = all_ok and g_ok
        print(msg, flush=True)
        all_ok = all_ok and gap_ok

    if save_cache and all_ok:
        # Strip numpy arrays before pickling to keep cache compact
        clean_tilt_data = {
            lbl: [{k: v for k, v in t.items() if k not in ("rowLoF", "rowHiF")} for t in ts]
            for lbl, ts in tilt_data.items()
        }
        cache_obj = {
            "pw_plan": pw_plan,
            "pw_target": pw_target,
            "m2_certs": m2_certs,
            "cos300": cos300,
            "cos550": cos550,
            "acos_cert": acos_cert,
            "gauss_certs": gauss_certs,
            "tilt_data": clean_tilt_data,
            "radial_grids": radial_grids,
            "radial_bounds": radial_bounds,
            "cyclic_certs": cyclic_certs,
        }
        Path(save_cache).parent.mkdir(parents=True, exist_ok=True)
        with open(save_cache, "wb") as f:
            pickle.dump(cache_obj, f)
        print(f"    Saved cache to {save_cache}", flush=True)

    if emit and all_ok:
        data_dir = Path(__file__).resolve().parent.parent / "FourierBounds" / "HQC1" / "Data"
        print(f"[5] Emitting Lean data files to {data_dir}...", flush=True)
        active = emit_all_data_files(
            data_dir,
            pw_plan,
            pw_target,
            m2_certs,
            cos300,
            cos550,
            acos_cert,
            gauss_certs,
            tilt_data,
            radial_grids,
            radial_bounds,
            cyclic_certs,
        )
        print(f"    Emitted active tilts: {active}", flush=True)

    print(f"=== Finished in {time.time() - t0:.1f}s: ALL_OK = {all_ok} ===", flush=True)
    return 0 if all_ok else 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--emit", action="store_true")
    ap.add_argument("--save-cache", type=str, default=None)
    ap.add_argument("--load-cache", type=str, default=None)
    args = ap.parse_args()
    return run_pipeline(emit=args.emit, save_cache=args.save_cache, load_cache=args.load_cache)


if __name__ == "__main__":
    sys.exit(main())
