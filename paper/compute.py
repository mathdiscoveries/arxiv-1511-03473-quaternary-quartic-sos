"""Hermetic exact checks for the q = a counterexample (Draft 3).

Every number the manuscript derives is either emitted here as `\\val{key}` or
is a defining coefficient bound in `claims.toml`. All arithmetic is exact
(`fractions.Fraction` over dict-of-monomials polynomials in u, x, y, z); no
floating point and no third-party packages. The only input is
`trust-boundary.json`, read for the Lean claim counts.
"""
# Standard Library
import contextlib
from fractions import Fraction
from fractions import Fraction as F
import io
import itertools
from itertools import product as P
import json
from pathlib import Path

# Third Party
from ouropen_emit import Emitter

e = Emitter()
NV = 4  # variables (u, x, y, z)


class Poly:
    """Polynomial in (u, x, y, z) with exact rational coefficients."""

    def __init__(self, terms=None):
        self.t = {k: Fraction(v) for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def const(c):
        return Poly({(0, 0, 0, 0): c})

    @staticmethod
    def var(i):
        exp = [0] * NV
        exp[i] = 1
        return Poly({tuple(exp): 1})

    def __add__(self, other):
        other = other if isinstance(other, Poly) else Poly.const(other)
        out = dict(self.t)
        for k, v in other.t.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, other):
        return self + (-(other if isinstance(other, Poly) else
                         Poly.const(other)))

    def __rsub__(self, other):
        return Poly.const(other) - self

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly({k: v * other for k, v in self.t.items()})
        out = {}
        for (k1, v1), (k2, v2) in itertools.product(self.t.items(),
                                                    other.t.items()):
            k = tuple(a + b for a, b in zip(k1, k2))
            out[k] = out.get(k, 0) + v1 * v2
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Poly.const(1)
        for _ in range(n):
            out = out * self
        return out

    def __eq__(self, other):
        other = other if isinstance(other, Poly) else Poly.const(other)
        return self.t == other.t

    def degrees(self):
        return {sum(k) for k in self.t}

    def is_homogeneous(self, d):
        return self.degrees() == {d}

    def coeff(self, exp):
        return self.t.get(tuple(exp), Fraction(0))

    def subs(self, images):
        """Substitute the polynomial `images[i]` for variable i."""
        out = Poly()
        for k, v in self.t.items():
            term = Poly.const(v)
            for i, p in enumerate(k):
                term = term * (images[i]**p)
            out = out + term
        return out

    def at(self, point):
        return self.subs([Poly.const(c) for c in point]).coeff((0, 0, 0, 0))

    def diff(self, i):
        out = {}
        for k, v in self.t.items():
            if k[i]:
                kk = list(k)
                kk[i] -= 1
                out[tuple(kk)] = out.get(tuple(kk), 0) + v * k[i]
        return Poly(out)


u, x, y, z = (Poly.var(i) for i in range(NV))

# The counterexample triple in equation (2), labelled eq:triple.
a0 = x**2 + y**2
b0 = 121 * x**3 - 22 * x**2 * y + 96 * y * z**2
c0 = (22385 * x**4 + 17908 * x**3 * y + 7139 * x**2 * y**2 -
      10032 * x**2 * z**2 + 1452 * x * y**3 + 121 * y**4 + 9216 * z**4)
f0 = a0 * u**2 + 2 * b0 * u + c0
disc0 = a0 * c0 - b0**2


def S_of(X, Y, Z):
    """The sextic S_0 of Lemma lem:S0 evaluated at polynomials X, Y, Z."""
    return (F(144, 121) * X**2 * Z**4 + F(75, 44) * X**4 * Z**2 + Y**6 -
            3 * X**2 * Y**2 * Z**2)


S0 = S_of(x, y, z)
motzkin = x**2 * z**4 + x**4 * z**2 + y**6 - 3 * x**2 * y**2 * z**2

e.check('a0_homogeneous_deg2', a0.is_homogeneous(2))
e.check('b0_homogeneous_deg3', b0.is_homogeneous(3))
e.check('c0_homogeneous_deg4', c0.is_homogeneous(4))
e.check('f0_homogeneous_deg4', f0.is_homogeneous(4))
e.check('completing_square_identity',
        a0 * f0 == (a0 * u + b0)**2 + disc0,
        'a f = (a u + b)^2 + (a c - b^2) for the triple')

# Lemma lem:S0: the discriminant is 7744 S0 after the change y -> x + y/2.
scale = 88**2
e.check('disc_scale_is_88_squared', scale == 7744)
e.check('disc_equals_scaled_S0',
        disc0 == scale * S_of(x, x + F(1, 2) * y, z),
        'a0 c0 - b0^2 = 7744 S0(x, x + y/2, z)')
e.check('S0_equals_scaled_disc_inverse',
        S0 * scale == disc0.subs([u, x, 2 * (y - x), z]),
        '7744 S0(x, y, z) = Delta0(x, 2(y - x), z)')

# The proof of Lemma lem:S0 compares both sides power by power in z.
def z_part(P, k):
    """The terms of P whose z-exponent is k."""
    return Poly({m: v for m, v in P.t.items() if m[3] == k})


rhs = scale * S_of(x, x + F(1, 2) * y, z)
mid = z_part(disc0, 2)
mid_coef = [mid.coeff((0, 4, 0, 2)), mid.coeff((0, 3, 1, 2)),
            mid.coeff((0, 2, 2, 2))]
e.check('disc_z4_part', z_part(disc0, 4) == 9216 * x**2 * z**4)
e.check('disc_z0_part', z_part(disc0, 0) == 121 * (2 * x + y)**6,
        'a0 c0(z=0) - (121x^3 - 22x^2y)^2 = 121 (2x + y)^6')
e.check('disc_z2_part', mid == x**2 * z**2 * (
    mid_coef[0] * x**2 + mid_coef[1] * x * y + mid_coef[2] * y**2))
e.check('disc_parts_match_rhs',
        all(z_part(rhs, k) == z_part(disc0, k) for k in range(7)))
e.check('disc_parts_exhaust', sum((z_part(disc0, k) for k in (0, 2, 4)),
                                  Poly()) == disc0)
e.check('disc_z2_x4', mid_coef[0] == -10032)
for key, val, note in (
        ('zz_xy', -mid_coef[1], 'minus the x^3 y z^2 coefficient of Delta0'),
        ('zz_yy', -mid_coef[2], 'minus the x^2 y^2 z^2 coefficient'),
        ('scaled_75_44', scale * F(75, 44), '7744 * 75/44'),
        ('scaled_3', 3 * scale * F(1, 4), '3 * 7744 / 4')):
    e.check(f'{key}_integral', val.denominator == 1)
    e.emit(key, int(val), tex=f'{int(val)}', note=note)

# The z-free part, coefficient by coefficient (binary sextics in x, y).
beta = 121 * x**3 - 22 * x**2 * y
gamma = z_part(c0, 0)
ag = a0 * gamma
bb = beta**2
dd = ag - bb
e.check('b0_z_free_part', z_part(b0, 0) == beta)
e.check('z_free_difference', dd == z_part(disc0, 0))
for key, P_, k in (('ag2', ag, 2), ('ag3', ag, 3), ('ag4', ag, 4),
                   ('bb0', bb, 0), ('bb1', -bb, 1), ('bb2', bb, 2),
                   ('dd2', dd, 2)):
    val = P_.coeff((0, 6 - k, k, 0))
    e.check(f'{key}_positive_integer', val > 0 and val == int(val))
    e.emit(key, int(val), tex=f'{int(val)}',
           note=f'coefficient of x^{6 - k} y^{k} in a z-free sextic')
e.check('S0_is_motzkin_plus_positive_terms',
        S0 - motzkin == F(23, 121) * x**2 * z**4 + F(31, 44) * x**4 * z**2)
e.check('motzkin_vanishes_at_ones', motzkin.at((0, 1, 1, 1)) == 0)
e.check('f0_on_axis_xy_zero',
        f0.subs([u, Poly(), Poly(), z]) == 9216 * z**4,
        'f0(u, 0, 0, z) = 9216 z^4')

# Newton polytope of S0 (Lemma lem:notsos): support, half-polytope lattice
# points, and the only way x^2 y^2 z^2 arises as a product of two of them.
support = sorted(k[1:] for k in S0.t)
e.check('S0_support', support == [(0, 6, 0), (2, 0, 4), (2, 2, 2),
                                  (4, 0, 2)])
verts = [(2, 0, 4), (4, 0, 2), (0, 6, 0)]


def in_hull(p):
    """Is p (exponent sum 6) in the triangle `verts`? Exact barycentrics."""
    # p = l1 v1 + l2 v2 + l3 v3 with l1 + l2 + l3 = 1; y = 6 l3,
    # x = 2 l1 + 4 l2, so l3 = y/6, l2 = (x - 2 + 2 l3)/2.
    if sum(p) != 6:
        return False
    l3 = F(p[1], 6)
    l2 = (F(p[0]) - 2 + 2 * l3) / 2
    l1 = 1 - l2 - l3
    ok = all(lam >= 0 for lam in (l1, l2, l3))
    return ok and p == tuple(l1 * a + l2 * b + l3 * c
                             for a, b, c in zip(*verts))


half = sorted(p for p in itertools.product(range(4), repeat=3)
              if sum(p) == 3 and in_hull(tuple(2 * c for c in p)))
e.check('half_newton_points', half == [(0, 3, 0), (1, 0, 2), (1, 1, 1),
                                        (2, 0, 1)])
e.emit('half_newton_count', len(half), note='lattice points of Newt(S0)/2')
pairs = sorted({tuple(sorted((p, q))) for p in half for q in half
                if tuple(a + b for a, b in zip(p, q)) == (2, 2, 2)})
e.check('xyz_square_unique_pair', pairs == [((1, 1, 1), (1, 1, 1))])
e.check('S0_xyz_coeff_negative', S0.coeff((0, 2, 2, 2)) == -3)

# Check the two stated real zeros and their gradients (Remark rem:zeros).
p2 = (-33, 1, -2, 0)
e.check('f0_zero_at_eu', f0.at((1, 0, 0, 0)) == 0)
e.check('f0_zero_at_p2', f0.at(p2) == 0)
e.check('triple_at_p2',
        (a0.at(p2), b0.at(p2), c0.at(p2)) == (5, 165, 5445))
grad = [f0.diff(i) for i in range(NV)]
e.check('f0_singular_at_p2', all(g.at(p2) == 0 for g in grad))
e.check('f0_singular_at_eu', all(g.at((1, 0, 0, 0)) == 0 for g in grad))
hess_half = Poly()
for i in range(NV):
    for j in range(NV):
        h = grad[i].diff(j).at(p2)
        hess_half = hess_half + F(1, 2) * h * Poly.var(i) * Poly.var(j)
q_p2 = 5 * (u + 77 * x + 22 * y)**2 + 2640 * z**2
e.check('multiplier_at_p2', hess_half == q_p2,
        'half the Hessian of f0 at p2 is 5 (u + 77x + 22y)^2 + 2640 z^2')

# Self-contained algebraic obstruction at the second projective zero p2
# (Remark rem:zeros): set l = u + 77x + 22y, t = 2x + y, so u = l - 33x - 22t,
# y = t - 2x. Reusing variable slots (u, x, y, z) as (l, x, t, z).
l_var, t_var = u, y
f_p2 = f0.subs([l_var - 33 * x - 22 * t_var, x, t_var - 2 * x, z])
x_degs = {k[1] for k in f_p2.t}
e.check('p2_transformed_deg2_in_x', x_degs <= {0, 1, 2} and 2 in x_degs)


def x_coeff(P_, d):
    return Poly({(k[0], 0, k[2], k[3]): v for k, v in P_.t.items()
                 if k[1] == d})


A_p2 = x_coeff(f_p2, 2)
B_p2 = x_coeff(f_p2, 1) * F(1, 2)
C_p2 = x_coeff(f_p2, 0)
e.check('p2_quadratic_decomp', f_p2 == A_p2 * x**2 + 2 * B_p2 * x + C_p2)
e.check('p2_leading_coeff', A_p2 == 5 * l_var**2 + 2640 * z**2)
D_p2 = A_p2 * C_p2 - B_p2**2
p2_l3t = int(D_p2.coeff((3, 0, 1, 2)))
p2_l2t2 = int(D_p2.coeff((2, 0, 2, 2)))
p2_lt3 = int(-D_p2.coeff((1, 0, 3, 2)))
p2_t4 = int(D_p2.coeff((0, 0, 4, 2)))
p2_l2 = int(D_p2.coeff((2, 0, 0, 4)))
p2_lt = int(D_p2.coeff((1, 0, 1, 4)))
p2_t2 = int(-D_p2.coeff((0, 0, 2, 4)))
p2_z6 = int(D_p2.coeff((0, 0, 0, 6)))
D_p2_expected = (
    l_var**4 * t_var**2 +
    z**2 * (p2_l3t * l_var**3 * t_var + p2_l2t2 * l_var**2 * t_var**2 -
            p2_lt3 * l_var * t_var**3 + p2_t4 * t_var**4) +
    z**4 * (p2_l2 * l_var**2 + p2_lt * l_var * t_var - p2_t2 * t_var**2) +
    p2_z6 * z**6)
e.check('p2_disc_exact_expansion', D_p2 == D_p2_expected,
        'exact 9-term discriminant D(l, t, z) at second zero p2')
e.check('p2_disc_even_in_z', all(k[3] % 2 == 0 for k in D_p2.t))
e.check('p2_disc_l4z2_zero', D_p2.coeff((4, 0, 0, 2)) == 0)
p2_vw = p2_l3t // 2
e.check('p2_w_collinear_identity',
        p2_l3t == 2 * p2_vw and p2_vw**2 == p2_l2)
e.check('p2_p_collinear_identity',
        p2_lt % p2_vw == 0 and p2_z6 % p2_l2 == 0 and
        p2_l2t2 - p2_lt // p2_vw + p2_z6 // p2_l2 == 0,
        '||p - r/96||^2 = 0 from coefficient identities')
# Along (l,t,z) = (1,-96s^2,s), every summand before squaring
# must vanish to order at least four. Check the two cancellations
# and the dependence of the cubic coefficient on the chosen arc.
arc = D_p2.subs([Poly.const(1), x, -p2_vw * z**2, z])
e.check('p2_arc_order', arc.t and min(k[3] for k in arc.t) == 8)
e.check('p2_arc_degree_4',
        p2_vw**2 - p2_l3t * p2_vw + p2_l2 == 0)
e.check('p2_arc_degree_6',
        p2_l2t2 * p2_vw**2 - p2_lt * p2_vw + p2_z6 == 0)
e.check('p2_cubic_terms',
        {(i, j, k) for i, j, k in P(range(4), repeat=3)
         if i + j + k == 3 and 2 * j + k == 3} == {(1, 1, 1), (0, 0, 3)})
nearby = D_p2.subs([Poly.const(1), x, (1 - p2_vw) * z**2, z])
e.check('p2_arc_perturbation', nearby.coeff((0, 0, 0, 4)) == 1)
p2_p_sq = p2_z6 // p2_l2
p2_pq = p2_lt3 // 2
p2_cs_lhs = p2_pq**2
p2_cs_rhs = p2_p_sq * p2_t4
e.check('p2_cauchy_schwarz_contradiction',
        p2_lt3 == 2 * p2_pq and p2_p_sq == 2640 and
        p2_cs_lhs == 13493145600 and p2_cs_rhs == 4216608000 and
        p2_cs_lhs > p2_cs_rhs,
        '<p, q>^2 = 116160^2 > 2640 * 1597200 = ||p||^2 ||q||^2')
for key, val, note in (
        ('p2_l3t', p2_l3t, 'l^3 t z^2 coeff of D(l, t, z) at p2'),
        ('p2_l2t2', p2_l2t2, 'l^2 t^2 z^2 coeff of D(l, t, z) at p2'),
        ('p2_lt3', p2_lt3, 'minus l t^3 z^2 coeff of D(l, t, z) at p2'),
        ('p2_t4', p2_t4, 't^4 z^2 coeff of D(l, t, z) at p2'),
        ('p2_l2', p2_l2, 'l^2 z^4 coeff of D(l, t, z) at p2'),
        ('p2_lt', p2_lt, 'l t z^4 coeff of D(l, t, z) at p2'),
        ('p2_t2', p2_t2, 'minus t^2 z^4 coeff of D(l, t, z) at p2'),
        ('p2_z6', p2_z6, 'z^6 coeff of D(l, t, z) at p2'),
        ('p2_vw', p2_vw, 'scale in t = -96s^2 on the arc at p2'),
        ('p2_p_sq', p2_p_sq, 'squared norm ||p||^2 = 2640 at p2'),
        ('p2_pq', p2_pq, 'minus inner product <p, q> = 116160 at p2'),
        ('p2_cs_lhs', p2_cs_lhs, 'Cauchy-Schwarz LHS 116160^2 at p2'),
        ('p2_cs_rhs', p2_cs_rhs, 'Cauchy-Schwarz RHS 2640 * 1597200 at p2')):
    e.emit(key, val, tex=f'{val}', note=note)

# Rank-2 Reduction (Theorem thm:rank2): the two algebraic identities.
d_form = x**2 - y**2
e_form = 2 * x * y
e.check('d2_plus_e2', d_form**2 + e_form**2 == a0**2)
r1, r2, Q1, W = (Poly.var(i) for i in range(NV))
e.check('lagrange_identity',
        (r1**2 + r2**2) * (Q1**2 + W**2) - (r1 * Q1 + r2 * W)**2 ==
        (r2 * Q1 - r1 * W)**2)

# Cross-check of the route the Lean proof takes (Remark rem:lean-route): a
# linear functional L on sextics, nonnegative on squares of cubics, with
# L(S0) < 0. Moment matrix on the ten cubic monomials, exact LDL^T.
Lmom = {(2, 2, 2): F(1), (4, 0, 2): F(1, 100), (2, 0, 4): F(1, 2),
        (0, 6, 0): F(1, 2), (2, 4, 0): F(3), (4, 2, 0): F(20),
        (6, 0, 0): F(450), (0, 4, 2): F(200), (0, 2, 4): F(10**6),
        (0, 0, 6): F(10**12)}


def L_of(P):
    return sum((Lmom.get(k[1:], F(0)) * v for k, v in P.t.items()), F(0))


cubics = sorted(p for p in itertools.product(range(4), repeat=3)
                if sum(p) == 3)
M = [[Lmom.get(tuple(a + b for a, b in zip(p, q)), F(0)) for q in cubics]
     for p in cubics]
A = [row[:] for row in M]
pivots = []
for k in range(len(A)):
    piv = A[k][k]
    pivots.append(piv)
    if piv <= 0:
        break
    for i in range(k + 1, len(A)):
        fct = A[i][k] / piv
        for j in range(k, len(A)):
            A[i][j] -= fct * A[k][j]
e.check('moment_matrix_positive_definite',
        len(pivots) == len(cubics) and all(p > 0 for p in pivots))
LS0 = L_of(S0)
e.check('L_S0_value', LS0 == F(-3655, 1936))
e.emit('L_S0', LS0,
       tex=rf'-\tfrac{{{-LS0.numerator}}}{{{LS0.denominator}}}',
       note='the functional of Remark rem:lean-route at S0')
e.emit('moment_size', len(cubics), note='cubic monomials in three variables')

# --- witness box (printed verbatim in Section 1) begin ---
a = lambda x, y, z: x*x + y*y
b = lambda x, y, z: 121*x**3 - 22*x*x*y + 96*y*z*z
c = lambda x, y, z: (22385*x**4 + 17908*x**3*y
    + 7139*(x*y)**2 - 10032*(x*z)**2 + 1452*x*y**3
    + 121*y**4 + 9216*z**4)
S = lambda X, Y, Z: (F(144, 121)*X*X*Z**4
    + F(75, 44)*X**4*Z*Z + Y**6 - 3*(X*Y*Z)**2)


def witness_box():  # the box's last three lines, run as printed
    print(all(a(x, y, z)*c(x, y, z) - b(x, y, z)**2
          == 7744*S(x, x + F(y, 2), z)
          for x, y, z in P(range(-3, 4), repeat=3)))
# --- witness box end ---


buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    witness_box()
e.check('witness_box_prints_true', buf.getvalue() == 'True\n',
        repr(buf.getvalue()))


def claim_share():
    """Lean claim counts from the trust manifest (the only input file)."""
    tb = json.loads(Path('trust-boundary.json').read_text(encoding='utf-8'))
    claims = tb['claims']
    main = [c for c in claims if c.get('in_main')]
    lean = [c for c in claims if c.get('tier') == 'lean_kernel']
    e.emit('main_claims', len(main), note='main-result claims')
    e.emit('main_lean', sum(c.get('tier') == 'lean_kernel' for c in main),
           note='main-result claims proved in Lean')
    e.emit('all_claims', len(claims), note='all manifest claims')
    e.emit('lean_claims', len(lean), note='all claims proved in Lean')
    e.emit('support_claims', len(claims) - len(main),
           note='supporting claims')


claim_share()
e.save()
