# Explicit Integer Counterexample and Lean 4 Proof for the Multiplier $q = a$ on Quaternary Quartics (`QuaternaryQuarticSos`)

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization giving an explicit integer-coefficient witness against Dmitrii V. Pasechnik's
$q = a$ conjecture in *An efficient sum of squares nonnegativity certificate for quaternary quartic*,
[arXiv:1511.03473v4](https://arxiv.org/abs/1511.03473v4) (submitted 11 Nov 2015; revised 18 Mar 2026),
Abstract and Section 1: that for every globally nonnegative real quaternary quartic
$f(u, x, y, z) = a(x, y, z) u^2 + 2 b(x, y, z) u + c(x, y, z)$ with homogeneous ternary forms
$a, b, c \in \mathbb{R}[x, y, z]$ of degrees $2, 3, 4$, the product $a \cdot f$ is a sum of squares
in $\mathbb{R}[u, x, y, z]$.

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Definitions & Counterexample

Ternary polynomials in $\mathbb{R}[x, y, z]$ are embedded into $\mathbb{R}[u, x, y, z]$ via
`embed3 := MvPolynomial.rename Fin.succ` (variable `0` is $u$; variables `1, 2, 3` are $x, y, z$),
and `IsSumOfSquares P` asserts $P = \sum_{i : \mathrm{Fin}\, m} g_i^2$ for some $m \in \mathbb{N}$
and $g : \mathrm{Fin}\, m \to \mathbb{R}[x_1, \dots, x_n]$.

The explicit integer counterexample $(a_0, b_0, c_0)$ is:
- $a_0(x, y, z) = x^2 + y^2$ (homogeneous degree $2$, rank $2$),
- $b_0(x, y, z) = 121 x^3 - 22 x^2 y + 96 y z^2$ (homogeneous degree $3$),
- $c_0(x, y, z) = 22385 x^4 + 17908 x^3 y + 7139 x^2 y^2 - 10032 x^2 z^2 + 1452 x y^3 + 121 y^4 + 9216 z^4$
  (homogeneous degree $4$),
- $S_0(X, Y, Z) = \tfrac{144}{121} X^2 Z^4 + \tfrac{75}{44} X^4 Z^2 + Y^6 - 3 X^2 Y^2 Z^2$
  (homogeneous degree $6$, Motzkin-type ternary sextic).

## Results (9 of 9 Compared Theorems)

1. **`QuaternaryQuarticSos.not_quaternary_quartic_single_multiplier_sos`:** Pasechnik's $q = a$
   conjecture (`arXiv:1511.03473v4`, Abstract and Section 1) is false.
2. **`QuaternaryQuarticSos.counterexample_homogeneous_and_nonneg`:** $(a_0, b_0, c_0)$ are
   homogeneous of degrees $(2, 3, 4)$ and $f_0 = a_0 u^2 + 2 b_0 u + c_0 \ge 0$ everywhere on
   $\mathbb{R}^4$.
3. **`QuaternaryQuarticSos.counterexample_disc_not_sos`:** The ternary sextic discriminant
   $\Delta_0 = a_0 c_0 - b_0^2$ is not a sum of squares in $\mathbb{R}[x, y, z]$.
4. **`QuaternaryQuarticSos.rank2_reduction`:** **Rank-2 Reduction Theorem** — for $a_0 = x^2 + y^2$
   and any $b, c \in \mathbb{R}[x, y, z]$, if $a_0 (a_0 u^2 + 2 b u + c)$ is a sum of squares in
   $\mathbb{R}[u, x, y, z]$, then the discriminant $a_0 c - b^2$ is a sum of squares in
   $\mathbb{R}[x, y, z]$.
5. **`QuaternaryQuarticSos.counterexample_af_not_sos`:** $a_0 f_0$ is not a sum of squares in
   $\mathbb{R}[u, x, y, z]$.
6. **`QuaternaryQuarticSos.counterexample_S0_not_sos`:** The Motzkin-type ternary sextic $S_0$ is
   not a sum of squares in $\mathbb{R}[X, Y, Z]$.
7. **`QuaternaryQuarticSos.counterexample_disc_change_of_vars`:** Both directions of the
   change-of-variables identity in $\mathbb{R}[x, y, z]$:
   $\Delta_0(x, y, z) = 7744 \, S_0(x, x + y/2, z)$ and
   $7744 \, S_0(X, Y, Z) = \Delta_0(X, 2(Y - X), Z)$.
8. **`QuaternaryQuarticSos.counterexample_S0_nonneg`:** For all $(X, Y, Z) \in \mathbb{R}^3$,
   $S_0(X, Y, Z) \ge 0$, with equality if and only if $Y = 0$ and $X Z = 0$.
9. **`QuaternaryQuarticSos.newton_support_of_squares`** For any finite family of real polynomials
   in finitely many variables, each monomial exponent $d$ occurring in a summand
   satisfies $2d \in N(\sum_j g_j^2)$, where $N$ denotes the Newton polytope.
   The finite variable and summand index types lie in Lean universe 0.
   A doubled exponent can disappear from the support. For instance,
   $(1-X^2)^2+X^2+X^2=1+X^4$, yet $2$ lies in the interval $[0,4]$.

**Proof idea.** Completing the square gives $a_0 f_0 = (a_0 u + b_0)^2 + \Delta_0$, where the exact
identity $\Delta_0 = a_0 c_0 - b_0^2 = 7744 \cdot S_0(x, x + y/2, z)$ expresses $\Delta_0$ as a
scaled linear shift of the Motzkin perturbation
$$S_0(X, Y, Z) = (Z^4 X^2 + Z^2 X^4 + Y^6 - 3 X^2 Y^2 Z^2) + \tfrac{23}{121} X^2 Z^4 + \tfrac{31}{44} X^4 Z^2 \ge 0;$$
together with $f_0(u, 0, 0, z) = 9216 z^4 \ge 0$, this proves $f_0 \ge 0$ on $\mathbb{R}^4$.
An explicit parity-even rational dual functional `evalL` with strictly positive-definite
$1 + 3 + 3 + 3$ block-diagonal moment matrix (verified by exact rational $LDL^\top$ decompositions)
satisfies $\mathrm{evalL}(S_0) = -\frac{3655}{1936} < 0$, certifying $\Delta_0 \notin \Sigma_{3,6}$.
Finally, `rank2_reduction` expands any SOS decomposition $a_0 f = \sum_i (p_i u + q_i)^2$ via the
orthogonal basis $\{x^2 + y^2, x^2 - y^2, 2xy\}$ for $p_i(x, y)$, applies the
Brahmagupta–Fibonacci identity $X_{\mathrm{poly}}^2 + Y_{\mathrm{poly}}^2 = a_0^2(Q_2^2 + Q_3^2)$
together with square-freeness of $x^2 + y^2 \in \mathbb{R}[x, y, z]$ to factor $a_0 \mid Y_{\mathrm{poly}}$,
and constructs an explicit SOS decomposition of $a_0 c - b^2$ (`QuaternaryQuarticSos/Basic.lean`).

The paper uses Reznick's Newton polytope bound. Here is why it holds.
Take the convex hull of the doubled exponents in the summands. At a vertex $2d$,
a pair of contributing exponents $a+b=2d$ must satisfy $a=b=d$, since $2d$
is the midpoint of $2a$ and $2b$. The coefficient is then a positive sum of
squares. Each vertex survives in the support, so the whole hull lies in the
Newton polytope. The formal counterexample proof uses the moment functional
above and does not depend on this lemma.

All 9 explicitly listed declarations of `QuaternaryQuarticSos` in `QuaternaryQuarticSos/Verify.lean`
(excluding the 30 calibration checks in `QuaternaryQuarticSos/Sanity.lean`) are proved with
`0 sorry` outside `Challenge.lean`, `0 native_decide`, and standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) only.

## Scope & Remarks Not Formalized Here

- **Rank-2 scope and full-rank continuity:** Rank-2 multipliers $a = x^2 + y^2$ lie squarely inside
  the scope of `arXiv:1511.03473v4` (Section 1 uses the Choi–Lam quartic with $a = y^2 + z^2$,
  Section 3.1 lists easy degenerate cases without excluding rank-2 $a$, and Section 4.1 invokes
  continuity for non-full-rank $a$). Moreover, because $\Sigma_{4,6}$ is closed in
  $\mathbb{R}[u, x, y, z]_6$, $a_\varepsilon f_{\varepsilon,\delta} \notin \Sigma_{4,6}$ persists
  for all sufficiently small full-rank positive-definite perturbations
  $a_\varepsilon = x^2 + y^2 + \varepsilon z^2$ and
  $f_{\varepsilon,\delta} = a_\varepsilon u^2 + 2 b_0 u + c_0 + \delta(x^4 + y^4 + z^4)$
  (continuity remark outside Lean).
- **Arbitrary-multiplier scope:** This package treats only the prescribed coefficient multiplier
  $q = a$ ($a f \in \Sigma_{4,6}$) via an explicit integer witness. It does not answer
  Blekherman's broader question of whether *some other* nonzero nonnegative quadratic multiplier
  $q$ always makes $q f \in \Sigma_{4,6}$ (on 10 Nov 2026, Pasechnik announced a rank-two
  quadratic multiplier giving at most five squares in preparation; see Prior Work below).

## Prior Work

- **D. V. Pasechnik**, *An efficient sum of squares nonnegativity certificate for quaternary quartic*,
  arXiv:1511.03473v4 (submitted 11 Nov 2015; revised 18 Mar 2026) (`https://arxiv.org/abs/1511.03473v4`):
  proves that two quadratic multipliers always suffice ($q q' f \in \Sigma_{4,8}$) via Hilbert's 1893
  theorem on $\Delta = ac - b^2$, gives examples where $\Delta \notin \Sigma_{3,6}$ yet $af \in \Sigma_{4,6}$,
  and conjectures (Abstract and Section 1) that $q = a$ always suffices.
- **D. V. Pasechnik**, *Sharp degree bounds for SOS nonnegativity certificates for 4-ary 4-ics*,
  Rutgers University Symmetric Functions & Probability Theory Seminar abstract (10 Nov 2026; accessed 15 Dec 2026) (`https://math.rutgers.edu/subscribe-to-events/eventdetail/23618/-/sharp-degree-bounds-for-sos-nonnegativity-certificates-for-4-ary-4-ics`):
  earlier public announcement by Pasechnik, joint with Nicholas Coleman, of a disproof of the
  general prescribed-multiplier assertion $a f \in \Sigma_{4,6}$ and of a rank-two quadratic
  multiplier giving at most five squares in the unrestricted problem, both described as in
  preparation. The seminar abstract gives no explicit example or proof, so it cannot be compared
  with our witness; this archive makes no claim of priority, independence-with-precedence, or
  disjoint examples.

Additional background references (companion archive:
https://mathdiscoveries.org/results/arxiv-1511-03473-quaternary-quartic-sos):

- **G. Blekherman, R. Sinn, G. G. Smith, and M. Velasco**, *Nonnegativity certificates on real
  algebraic surfaces*, arXiv:2409.08834 (2024) (`https://arxiv.org/abs/2409.08834`): develops
  geometric tools for transferring SOS nonnegativity certificates and degree bounds on real
  algebraic surfaces (cited in Pasechnik v4).
- **G. Blekherman**, *Positive Gorenstein ideals*, Proc. Amer. Math. Soc. 143(1) (2015) 69-86,
  arXiv:1203.3775 (`https://arxiv.org/abs/1203.3775`): asks whether a quadratic multiplier always
  suffices for nonnegative quartics in the smallest case (Question and Corollary 2.8).
- **G. Blekherman**, *Nonnegative polynomials and sums of squares*, J. Amer. Math. Soc. 25(3)
  (2012) 617-635, arXiv:1010.3465 (`https://arxiv.org/abs/1010.3465`): background on the gap
  between nonnegative forms and sums of squares in the smallest cases.
- **M. D. Choi and T. Y. Lam**, *Extremal positive semidefinite forms*, Math. Ann. 231(1) (1977)
  1-18, doi:10.1007/BF01360024 (`https://doi.org/10.1007/BF01360024`): Proposition 2.1 supplies
  the nonnegative non-SOS quartic $Q$ discussed in Pasechnik v4 with rank-two $a = y^2 + z^2$.
- **D. Hilbert**, *Ueber die Darstellung definiter Formen als Summe von Formenquadraten*,
  Math. Ann. 32(3) (1888) 342-350, doi:10.1007/BF01443605 (`https://doi.org/10.1007/BF01443605`):
  shows nonnegative quaternary quartics need not be sums of squares.
- **D. Hilbert**, *Ueber ternaere definite Formen*, Acta Math. 17 (1893) 169-197,
  doi:10.1007/BF02391990 (`https://doi.org/10.1007/BF02391990`): every nonnegative ternary form
  becomes a sum of squares after multiplication by a suitable form (quadratic for ternary sextics).
- **B. Reznick**, [*Extremal PSD forms with few terms*](https://doi.org/10.1215/S0012-7094-78-04519-2),
  Duke Math. J. **45** (1978), no. 2, 363–374. We credit the support bound
  in item 9 above to Reznick, following P. A. Parrilo's
  [MIT 6.972, Lecture 10](https://ocw.mit.edu/courses/6-972-algebraic-techniques-and-semidefinite-optimization-spring-2006/a4337243b7dfbd98173565dfca7d6ce9_lecture_10.pdf#page=4),
  §4.2, Theorem 7, p. 10-4, which cites Reznick's Theorem 1.
  We read that passage and checked the journal metadata. We have not read
  the original 1978 article. The Lean proof derives the bound directly.
- **B. Reznick**, *On the absence of uniform denominators in Hilbert's 17th problem*, Proc. Amer.
  Math. Soc. 133 (2005), doi:10.1090/S0002-9939-05-07879-2
  (`https://doi.org/10.1090/S0002-9939-05-07879-2`), arXiv:math/0306163
  (`https://arxiv.org/abs/math/0306163`): whenever nonnegative non-SOS forms exist in a given
  number of variables and degree, no single nonzero form $h$ makes $hp$ a sum of squares for every
  nonnegative $p$ of that degree.
- **O. Benoist**, *On the bad points of positive semidefinite polynomials*, Math. Z.,
  doi:10.1007/s00209-021-02804-9 (`https://doi.org/10.1007/s00209-021-02804-9`), arXiv:2103.16134
  (`https://arxiv.org/abs/2103.16134`): nonnegative quartics in three affine variables have no
  bad points.
- **A. A. Ahmadi and P. A. Parrilo**, *A convex polynomial that is not sos-convex*,
  arXiv:0903.1287 (2009) (`https://arxiv.org/abs/0903.1287`): Example 2.1 displays Motzkin's
  form $x_1^4x_2^2+x_1^2x_2^4-3x_1^2x_2^2x_3^2+x_3^6$.
- **J. Hartzer, O. Röhrig, T. de Wolff and O. Yürük**,
  [*Initial Steps in the Classification of Maximal Mediated Sets*](https://arxiv.org/abs/1910.00502),
  arXiv:1910.00502v2, pp. 2–3. Setting $Y=1$ in $S_0$ gives the support of
  the Motzkin polynomial. These pages explain the mediated-set criterion
  for nonnegative circuit polynomials. The Lean proof uses a separating
  functional and does not invoke that criterion.

Companion page and verification archive:
<https://mathdiscoveries.org/results/arxiv-1511-03473-quaternary-quartic-sos>
- **Grigoriy Blekherman, Gregory G. Smith, Mauricio Velasco** (2018), *"Sharp degree bounds for sum-of-squares certificates on projective curves"* ([arXiv:1605.08330](https://arxiv.org/abs/1605.08330))

## Package Layout

- `Challenge.lean`: standalone statement-first specification declaring all 7 domain definitions
  (`embed3`, `IsSumOfSquares`, `a₀`, `b₀`, `c₀`, `S₀`, `exponentPoint`) and all 9 compared theorems (9 intentional
  `sorry` placeholders per the Palomar Comparator interface).
- `Solution.lean`: re-exports the 9 proved theorems from `QuaternaryQuarticSos`.
- `comparator.json`: Comparator manifest listing all 9 theorems and the standard permitted axioms.
- `QuaternaryQuarticSos.lean`: library root importing `Defs`, `Basic` and `Newton`.
- `QuaternaryQuarticSos/Defs.lean`: verbatim copies of the 7 definitions in `Challenge.lean`.
- `QuaternaryQuarticSos/Basic.lean`: proofs of the first 8 compared theorems.
- `QuaternaryQuarticSos/Newton.lean` proves the support bound for sums of squares.
- `QuaternaryQuarticSos/Sanity.lean`: affirmative and negative tests for all 7 domain definitions
  (including `choi_lam_af_sos_sanity`, concrete evaluations of `a₀`, `b₀`, `c₀`, `S₀`, and `f₀`,
  a concrete SOS-premise witness for `rank2_reduction`, and a domain-inhabitation check for
  `counterexample_S0_nonneg`). The Newton checks include a nonempty support, coordinate
  evaluations, a test of doubling and a cancellation example. The third
  witness tests the support hypothesis of the Newton lemma on a nonzero
  term. The file header lists only the first two witnesses.
- `QuaternaryQuarticSos/Verify.lean`: `#print axioms` audit for all 9 explicitly listed compared theorems.
- `formalization.yaml`, `CITATION.cff`, `.zenodo.json`: package and archival metadata.

## Building

```bash
lake exe cache get
lake build QuaternaryQuarticSos Challenge Solution QuaternaryQuarticSos.Sanity QuaternaryQuarticSos.Verify
```

To compare `Challenge` and `Solution` with the external Palomar `comparator` binary, run
`comparator comparator.json` in this directory.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
