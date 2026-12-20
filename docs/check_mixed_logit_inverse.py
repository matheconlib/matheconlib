"""Exact-input, outward-decimal certificate for equal-weight two-type inversion.

certify(x, s, sigma, delta) returns an UP-rounded bound on max utility error,
rejecting bounds above 1e-9. The outside share is ONE MINUS THE EXACT SUM of
inside binary64 shares; the supplied outside column is checked but not used.
The target has utilities delta +/- sigma*x, normalized outside utility zero.

Trust boundary: Python integers/Fraction, Decimal's correctly rounded exp/ln,
and directed decimal arithmetic, plus the scalar posterior/decoder identities.
Adjacent decimal numbers enlarge exp/ln results; NumPy only proposes a root
bracket. This checks actual bracket signs and decoder intervals, not solver
residual tolerances. It is not a kernel proof or an end-to-end program proof.
A failed bracket may reject an accurate input; certification is one-sided.
"""

import math
from decimal import ROUND_CEILING, ROUND_FLOOR, Context, localcontext
from decimal import Decimal as D
from fractions import Fraction

import numpy as np

_CTX = Context(prec=60)


def _op(a, b, op, rounding):
    with localcontext(_CTX) as ctx:
        ctx.rounding = rounding
        return op(a, b)


class _I:
    def __init__(self, lo, hi=None):
        self.lo = (
            lo if isinstance(lo, D) else (D(lo) if isinstance(lo, int) else D.from_float(float(lo)))
        )
        self.hi = self.lo if hi is None else hi

    def __add__(self, b):
        b = b if isinstance(b, _I) else _I(b)
        return _I(
            _op(self.lo, b.lo, lambda x, y: x + y, ROUND_FLOOR),
            _op(self.hi, b.hi, lambda x, y: x + y, ROUND_CEILING),
        )

    __radd__ = __add__

    def __neg__(self):
        return _I(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, b):
        return self + -(b if isinstance(b, _I) else _I(b))

    def __mul__(self, b):
        b = b if isinstance(b, _I) else _I(b)
        pairs = [(x, y) for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return _I(
            min(_op(x, y, lambda a, b: a * b, ROUND_FLOOR) for x, y in pairs),
            max(_op(x, y, lambda a, b: a * b, ROUND_CEILING) for x, y in pairs),
        )

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = b if isinstance(b, _I) else _I(b)
        if b.lo <= 0:
            raise ArithmeticError("nonpositive interval denominator")
        return self * _I(
            _op(D(1), b.hi, lambda x, y: x / y, ROUND_FLOOR),
            _op(D(1), b.lo, lambda x, y: x / y, ROUND_CEILING),
        )

    def trans(self, name):
        with localcontext(_CTX):
            return _I(getattr(self.lo, name)().next_minus(), getattr(self.hi, name)().next_plus())


def certify(x, s, sigma, delta):
    """Certify each market; return max_j |supplied delta_j - exact delta_j| bound."""
    x, s, delta = (np.asarray(a) for a in (x, s, delta))
    if (
        x.ndim != 2
        or min(x.shape) == 0
        or s.shape != (x.shape[0], x.shape[1] + 1)
        or delta.shape != (x.size,)
        or any(a.dtype != np.float64 for a in (x, s, delta))
        or not all(np.isfinite(a).all() for a in (x, s, delta))
        or not math.isfinite(float(sigma))
        or not (s > 0).all()
    ):
        raise ValueError("expected finite float64 arrays, positive shares, and matching shapes")
    bound = D(0)
    for xx, ss, dd in zip(x, s, delta.reshape(x.shape)):
        outside = 1 - sum((Fraction(float(z)) for z in ss[1:]), Fraction(0))
        if outside <= 0:
            raise ValueError("inside shares must sum to less than one exactly")
        so = _I(outside.numerator) / _I(outside.denominator)
        if abs(float(outside) - float(ss[0])) > 1e-12:
            raise ValueError("inconsistent outside share")
        shares = [so] + [_I(float(z)) for z in ss[1:]]
        a = [_I(0)] + [_I(float(sigma)) * _I(float(z)) for z in xx]
        shift = float(sigma) * xx
        proposal = float(
            np.logaddexp.reduce(np.r_[0.0, dd - shift])
            - np.logaddexp.reduce(np.r_[0.0, dd + shift])
        )
        if not math.isfinite(proposal):
            raise ArithmeticError("nonfinite root proposal")
        bracket = _I(proposal) + _I(D("-1e-11"), D("1e-11"))

        def mass(g):
            terms = [(g + 2 * z).trans("exp") for z in a]
            return sum((sh * e / (1 + e) for sh, e in zip(shares, terms)), _I(0))

        left, right = mass(_I(bracket.lo)), mass(_I(bracket.hi))
        if left.hi > D(".5") or right.lo < D(".5"):
            raise ArithmeticError("posterior bracket signs not certified")
        outside_log = (1 + bracket.trans("exp")).trans("ln")
        for sh, z, d in zip(shares[1:], a[1:], dd):
            recovered = (
                (sh / so).trans("ln")
                + z
                + outside_log
                - (1 + (bracket + 2 * z).trans("exp")).trans("ln")
            )
            error = recovered - _I(float(d))
            bound = max(bound, error.lo.copy_abs(), error.hi.copy_abs())
    if not bound.is_finite() or bound > D("1e-9"):
        raise ArithmeticError("utility error exceeds 1e-9")
    result = float(bound)
    if D.from_float(result) < bound:
        result = math.nextafter(result, math.inf)
    if result > 1e-9:
        raise ArithmeticError("rounded utility bound exceeds 1e-9")
    return result
