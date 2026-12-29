#!/usr/bin/env python3
"""Enclose the integer counts in Appendix B using rational arithmetic only."""

from fractions import Fraction as Q
from functools import lru_cache
from math import floor
from pathlib import Path


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def logarithm(x):
    """Return a center and absolute error by the series for 2 atanh((x-1)/(x+1))."""
    require(x > 0, "Expected a positive argument")
    y = (x - 1) / (x + 1)
    y2, power = y**2, y
    center = Q(0)
    for j in range(160):
        center += 2 * power / (2*j + 1)
        power *= y2
    return center, 2 * abs(power) / (321 * (1 - y2))


def euler_constant():
    """DLMF 5.4.14 and 5.11.2 with the first omitted term bound on the positive axis."""
    n = 256
    log2, err = logarithm(Q(2))
    approx = sum(Q(1, j) for j in range(1, n+1)) - 8*log2 - Q(1, 2*n)
    bernoulli = [Q(1, 6), Q(-1, 30), Q(1, 42), Q(-1, 30), Q(5, 66), Q(-691, 2730)]
    for j, value in enumerate(bernoulli, 1):
        approx += value / (2*j * n**(2*j))
    return approx, 8*err + Q(7, 6) / (14 * n**14)


GAMMA, ERROR = euler_constant()


@lru_cache(maxsize=None)
def reading(z):
    """Lower and upper bounds for (z² K₂(z))². The common scale cancels."""
    if z == 0:
        return Q(4), Q(4)
    require(Q(1, 2) <= z <= 16, "Outside the range of the series tail estimate")
    log, error = logarithm(z/2)
    shift, radius = GAMMA + log, ERROR + error
    require(abs(shift) + radius <= 4, "Unexpected logarithm bound")
    # DLMF 10.31.1 at n = 2, with 10.25.2 for the I₂ power series.
    value, uncertainty = 2 - z**2 / 2, Q(0)
    harmonic, term = Q(0), z**4 / 8
    for k in range(64):
        average = harmonic + (Q(1, k+1) + Q(1, k+2)) / 2
        value += term * (average - shift)
        uncertainty += term * radius
        harmonic += Q(1, k+1)
        term *= z**2 / (4 * (k+1) * (k+3))
    # For k >= 64 the bracket is bounded by k+6, and successive
    # absolute majorants have ratio at most 2*64/(65*67) < 1/2.
    uncertainty += 2 * (64 + 6) * term
    require(value > uncertainty, "Could not bound a positive shear factor away from zero")
    return (value - uncertainty)**2, (value + uncertainty)**2


def minimum(R, light):
    def difference(a, b):
        x, y = reading(a*R), reading(b*R)
        return x[0] - y[1], x[1] - y[0]

    num = difference(light, Q(3, 4))
    den = difference(Q(1), Q(2))
    require(num[0] > 0 and den[0] > 0, "Unresolved sign of a shear difference")
    lo, hi = num[0] / den[1], num[1] / den[0]
    require(floor(lo) == floor(hi), "Increase the precision to resolve the integer count")
    return 1 + floor(lo)


def main():
    times = [1, 2, 4, 6, 8]
    rows = [r"\(aR\) & " + " & ".join(map(str, times)) + r"\\", r"\midrule"]
    for label, light in [("0", Q(0)), ("1/2", Q(1, 2))]:
        values = [minimum(t, light) for t in times]
        rows.append(r"\(\lambda/a=" + label + r"\) & " +
                    " & ".join(f"{v:,}" for v in values) + r"\\")
    output = Path(__file__).resolve().parents[1] / ".work/paper/shear-table.tex"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(r"\newcommand{\shearTable}{" + "\n".join(rows) + "}\n", encoding="utf-8")
    print("Enclosed all ten integer counts in the shear example")


if __name__ == "__main__":
    main()
