"""Exact finite checks for Theorem I.6. Run with Python 3, no packages needed."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, isqrt, prod
from unittest import TestCase, main


# Gaussian integers. Scale the roots by S before taking powers, so even the
# first moment at which conjugate spectra differ needs no floating point.
def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def times(n, z):
    return n*z[0], n*z[1]


def total(terms):
    a = b = 0
    for x, y in terms:
        a += x
        b += y
    return a, b


def norm2(z):
    return z[0]**2 + z[1]**2


def pair(m):
    # beta = 1/2, lambda = i/4. Use a coefficient recurrence.
    scale = 10**6 * 4 * factorial(2*m + 2)

    def q(n):
        row = [(1, 0)]
        for j in range(1, n+1):
            coef = F((n+1-j)*scale, 4*j*(2*n+1-j))
            assert coef.denominator == 1
            row.append(mul(row[-1], (0, -int(coef))))
        return row

    f = [total([u, times(-scale//2, v)])
         for u, v in zip(q(m+1), [(0, 0)] + q(m))]
    return scale, f


def newton(f, limit):
    p = [(0, 0)]
    for j in range(1, limit+1):
        terms = [mul(f[i], p[j-i]) for i in range(1, min(j, len(f)))]
        if j < len(f):
            terms.append(times(j, f[j]))
        p.append(times(-1, total(terms)))
    return p


def shifted(f, center):
    # Taylor coefficients in ascending order by repeated Horner steps.
    row = [f[0]]
    for c in f[1:]:
        row = [total([u, mul(center, v)])
               for u, v in zip([c] + row, row + [(0, 0)])]
    return row


class FiniteMoments(TestCase):
    def identities(self, m, scale, f):
        k = 2*m+1
        p = newton(f, 2*k+4)
        self.assertEqual(2*p[1][1], scale//4)
        self.assertTrue(all(z[1] == 0 for z in p[2:k+1]))
        c = F(factorial(m)**2, factorial(k-1)*factorial(k))
        # A = -i beta c tau^k. Check sign and order independently of W.
        self.assertEqual(2*p[k+1][1], (k+1)*c*(scale//2)*(scale//4)**k)
        g = [(x, -y) for x, y in f]
        # W = lambda F G + F'G - FG' in the scaled variable.
        w = []
        for n in range(k+2):
            terms = []
            for i, u in enumerate(f):
                for j, v in enumerate(g):
                    if i+j == n:
                        terms.append(mul((0, scale//4), mul(u, v)))
                    if i+j == n+1:
                        terms.append(times(i-j, mul(u, v)))
            w.append(total(terms))
        self.assertEqual(w[:k], [(0, 0)]*k)
        self.assertEqual(w[k], (0, -2*p[k+1][1]))
        ratio = F(1, 4*k*(k+2))
        d = (k*F(1, 2) + (k+2)*ratio/8)/(k+1)
        self.assertEqual(w[k+1], times(-scale*d, w[k]))
        for n in range(k+1, len(p)):
            self.assertLessEqual(2*abs(p[n][1]), 2*k*c*(scale//4)**k*scale**(n-k))

    def test_pade(self):
        for m in range(1, 17):
            self.identities(m, *pair(m))

    def test_changed_coefficient(self):
        scale, f = pair(6)
        f[2] = total([f[2], (0, 1)])
        with self.assertRaises(AssertionError):
            self.identities(6, scale, f)

    def enclose(self, centers):
        # Coordinates and common radius (2) in millionths. Strict linear
        # dominance on each circle certifies one root by Rouche's theorem.
        scale, f = pair(6)
        unit = scale//10**6
        self.assertEqual(len(centers), len(f)-1)
        for u, v in combinations(centers, 2):
            self.assertGreater(norm2(total([u, times(-1, v)])), 4**2)
        for z in centers:
            row = shifted(f, times(unit, z))
            err = sum((isqrt(norm2(c))+1)*(2*unit)**j
                      for j, c in enumerate(row) if j != 1)
            self.assertLess(err**2, norm2(row[1])*(2*unit)**2)
        radii = [isqrt(norm2(z))+3 for z in centers[1:]]
        self.assertLess(max(radii), 30000)
        self.assertLess(2*sum(radii)**2, 250000**2)

    def test_disks(self):
        centers = [(500219, 0), (21228, 11941), (15700, 22503), (5648, 28292),
                   (-21133, 11787), (-15778, 22286), (-5883, 28192)]
        self.enclose(centers)
        with self.assertRaises(AssertionError):
            self.enclose(centers[:-1] + [(-5883, 28299)])

    def annihilation(self, tail, k, omit=False):
        points = sorted(set(tail) - {0})
        budget = sum(map(abs, tail))
        if len(points) <= k:
            roots = points + [0]*(k-len(points))
        else:
            def score(xs):
                return abs(prod(xs)*prod(x-y for x, y in combinations(xs, 2)))
            xs = max(combinations(points, k+1), key=score)
            drop = min(xs, key=lambda x: abs(x*prod(x-y for y in xs if y != x)))
            roots = [x for x in xs if x != drop]
        if omit:
            roots.pop()
        residual = sum(t*t*abs(prod(t-x for x in roots)) for t in tail)
        self.assertLessEqual(residual, budget**2*(budget/F(k+1))**k)

    def test_interpolation(self):
        for data in [[], [0], [1, 1, -2], [-5, -2, -1, 8], [-6, -3, -1, 0, 1, 1, 2, 4, 5]]:
            for k in range(1, 9):
                self.annihilation([F(x, 100) for x in data], k)
        with self.assertRaises(AssertionError):
            self.annihilation([F(1, 100)], 1, omit=True)


if __name__ == "__main__":
    main()
