"""Exact logarithmic certificates for two-mass endpoint and extreme-ray bounds.

Run with: uv run research/scalar-eft-moment-convex-hull/work/finite-mass-endpoint.py
Only rational arithmetic enters the certificate. Decimal output is descriptive.
"""

from fractions import Fraction as F


def log_interval(x: int | F, terms: int = 40) -> tuple[F, F]:
    t = (F(x) - 1) / (F(x) + 1)
    lower = 2 * sum((t ** (2 * k + 1) / (2 * k + 1) for k in range(terms)), F(0))
    error = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return lower, lower + error


al, ah = log_interval(2)
bl, bh = log_interval(3)
delta_lower = -96 * ah * ah + F(753, 8) * al * bl + F(79, 2) * al - F(2361, 32) * bh + F(225, 8)
delta_upper = -96 * al * al + F(753, 8) * ah * bh + F(79, 2) * ah - F(2361, 32) * bl + F(225, 8)
assert F(2485, 10**8) < delta_lower <= delta_upper < F(2486, 10**8)

ql, qh = (13 * al - 9) / 2, (13 * ah - 9) / 2
rl, rh = (11 * bl - 12) / 4, (11 * bh - 12) / 4
hl, hh = (37 * (bl - ah) - 15) / 2, (37 * (bh - al) - 15) / 2
t3l, t3h = F(3, 8) - ah / 2, F(3, 8) - al / 2
t2l, t2h = F(2, 3) - bh / 2, F(2, 3) - bl / 2
t5l, t5h = F(5, 24) - (bh - al) / 2, F(5, 24) - (bl - ah) / 2
assert min(ql, rl, hl, t3l, t2l, t5l) > 0
dl = 2 * t5l + (t2l - rh * t3h / ql) / 8
dh = 2 * t5h + (t2h - rl * t3l / qh) / 8
assert dl > 0
b_ist_lower, b_ist_upper = 5 * ql / t3h, 5 * qh / t3l
b_mix_lower, b_mix_upper = 10 * hl / dh, 10 * hh / dl
assert F(9597, 10000) < b_ist_lower <= b_ist_upper < F(9599, 10000)
assert F(9145, 10000) < b_mix_lower <= b_mix_upper < F(9146, 10000)
assert b_mix_upper < b_ist_lower

print("Exact rational certificates passed.")
print(f"Delta = {float((delta_lower + delta_upper) / 2):.15g}")
print(f"b_IST = {float((b_ist_lower + b_ist_upper) / 2):.15g}")
print(f"b_mix = {float((b_mix_lower + b_mix_upper) / 2):.15g}")

# The counterexample candidate uses masses {1, 100}. Range reduction keeps
# every logarithm series rapidly convergent: 101 = (101/100) (5/4)^2 2^6.
vl, vh = log_interval(F(101, 100))
wl, wh = log_interval(F(5, 4))
log101_lower, log101_upper = vl + 2 * wl + 6 * al, vh + 2 * wh + 6 * ah


def q2_and_t(z: F, log_ratio_lower: F, log_ratio_upper: F) -> tuple[F, F, F, F]:
    q_lower = ((3 * z * z - 1) * log_ratio_lower / 2 - 3 * z) / 2
    q_upper = ((3 * z * z - 1) * log_ratio_upper / 2 - 3 * z) / 2
    t_lower = z / (z * z - 1) - log_ratio_upper / 2
    t_upper = z / (z * z - 1) - log_ratio_lower / 2
    assert min(q_lower, t_lower) > 0
    return q_lower, q_upper, t_lower, t_upper


qal, qah, tal, tah = q2_and_t(F(51, 50), log101_lower, log101_upper)
qbl, qbh, tbl, tbh = q2_and_t(F(201), vl, vh)
d100_lower = 100 * tbl + (tal - qah * t3h / ql) / 100**3
d100_upper = 100 * tbh + (tah - qal * t3l / qh) / 100**3
assert d100_lower > 0
b100_lower = 500 * qbl / d100_upper
b100_upper = 500 * qbh / d100_lower
assert F(3113, 10000) < b100_lower <= b100_upper < F(3114, 10000) < F(2, 5)
print(f"b_mix(100) = {float((b100_lower + b100_upper) / 2):.15g} < 2/5")
