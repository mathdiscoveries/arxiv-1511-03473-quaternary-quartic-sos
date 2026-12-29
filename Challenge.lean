/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Palomar Challenge: Disproof of Pasechnik's Conjecture on Quaternary Quartics (arXiv:1511.03473v4)

Definitions verbatim as in `QuaternaryQuarticSos/Defs.lean`; 9 compared theorems matched by
`Solution.lean` via `comparator.json`. The prescribed multiplier problem comes from D. V. Pasechnik,
arXiv:1511.03473v4, Abstract & §1. The last theorem bounds supports in an SOS proof.
-/

@[expose] public section

namespace QuaternaryQuarticSos

/-- Embedding `ℝ[x, y, z] ↪ ℝ[u, x, y, z]` sending `(0, 1, 2) ↦ (1, 2, 3)`, leaving `0` for `u`. -/
noncomputable def embed3 :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.rename Fin.succ

/-- `IsSumOfSquares P` means that `P` is a finite sum of squares of real polynomials. -/
def IsSumOfSquares {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (m : ℕ) (g : Fin m → MvPolynomial (Fin n) ℝ), P = ∑ i : Fin m, (g i) ^ 2

/-- The rank-2 quadratic form `a₀(x, y, z) = x² + y²` of our counterexample. -/
noncomputable def a₀ : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

/-- The ternary cubic form `b₀(x, y, z) = 121 x³ - 22 x² y + 96 y z²` of our counterexample. -/
noncomputable def b₀ : MvPolynomial (Fin 3) ℝ :=
  121 * MvPolynomial.X 0 ^ 3 - 22 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
  96 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2

/-- The ternary quartic form `c₀(x, y, z)` of our counterexample. -/
noncomputable def c₀ : MvPolynomial (Fin 3) ℝ :=
  22385 * MvPolynomial.X 0 ^ 4 + 17908 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
  7139 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 -
  10032 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 +
  1452 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
  121 * MvPolynomial.X 1 ^ 4 + 9216 * MvPolynomial.X 2 ^ 4

/-- Motzkin-type sextic `S₀ = (144/121) X² Z⁴ + (75/44) X⁴ Z² + Y⁶ - 3 X² Y² Z²`. -/
noncomputable def S₀ : MvPolynomial (Fin 3) ℝ :=
  (144 / 121 : ℝ) • (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 4) +
  (75 / 44 : ℝ) • (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 2 ^ 2) +
  MvPolynomial.X 1 ^ 6 - 3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2

/-- Pasechnik's `q = a` conjecture (arXiv:1511.03473v4) is false: there exist homogeneous ternary
forms `a, b, c` of degrees `2, 3, 4` with `f = a u² + 2 b u + c ≥ 0` on `ℝ⁴` yet `a · f` not SOS. -/
theorem not_quaternary_quartic_single_multiplier_sos :
    ¬ (∀ (a b c : MvPolynomial (Fin 3) ℝ),
      a.IsHomogeneous 2 →
      b.IsHomogeneous 3 →
      c.IsHomogeneous 4 →
      (∀ p : Fin 4 → ℝ,
        0 ≤ MvPolynomial.eval p
          (embed3 a * MvPolynomial.X 0 ^ 2 +
            2 * embed3 b * MvPolynomial.X 0 + embed3 c)) →
      IsSumOfSquares
        (embed3 a *
          (embed3 a * MvPolynomial.X 0 ^ 2 +
            2 * embed3 b * MvPolynomial.X 0 + embed3 c))) := by
  sorry

/-- The explicit integer forms `(a₀, b₀, c₀)` are homogeneous of degrees `2, 3, 4`, and
`f₀ = a₀ u² + 2 b₀ u + c₀` is globally nonnegative on `ℝ⁴`. -/
theorem counterexample_homogeneous_and_nonneg :
    a₀.IsHomogeneous 2 ∧ b₀.IsHomogeneous 3 ∧ c₀.IsHomogeneous 4 ∧
    (∀ p : Fin 4 → ℝ,
      0 ≤ MvPolynomial.eval p
        (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
          2 * embed3 b₀ * MvPolynomial.X 0 + embed3 c₀)) := by
  sorry

/-- The ternary sextic discriminant `Δ₀ = a₀ c₀ - b₀²` is not a sum of squares in `ℝ[x, y, z]`. -/
theorem counterexample_disc_not_sos :
    ¬ IsSumOfSquares (a₀ * c₀ - b₀ ^ 2) := by
  sorry

/-- Rank-2 Reduction Theorem: for `a₀ = x² + y²` and any `b, c ∈ ℝ[x, y, z]`, if
`a₀ · (a₀ u² + 2 b u + c)` is a sum of squares in `ℝ[u, x, y, z]`, then the discriminant
`a₀ c - b²` is a sum of squares in `ℝ[x, y, z]`. -/
theorem rank2_reduction (b c : MvPolynomial (Fin 3) ℝ)
    (hsos : IsSumOfSquares
      (embed3 a₀ * (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
        2 * embed3 b * MvPolynomial.X 0 + embed3 c))) :
    IsSumOfSquares (a₀ * c - b ^ 2) := by
  sorry

/-- For `(a₀, b₀, c₀)`, the sextic `a₀ · f₀` is not a sum of squares in `ℝ[u, x, y, z]`. -/
theorem counterexample_af_not_sos :
    ¬ IsSumOfSquares
      (embed3 a₀ *
        (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
          2 * embed3 b₀ * MvPolynomial.X 0 + embed3 c₀)) := by
  sorry

/-- The Motzkin-type ternary sextic `S₀` is not a sum of squares in `ℝ[X, Y, Z]`. -/
theorem counterexample_S0_not_sos :
    ¬ IsSumOfSquares S₀ := by
  sorry

/-- Change of variables between `Δ₀ = a₀ c₀ - b₀²` and `S₀` in `ℝ[x, y, z]`. -/
theorem counterexample_disc_change_of_vars :
    a₀ * c₀ - b₀ ^ 2 =
      7744 * MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 0 + (1 / 2 : ℝ) • MvPolynomial.X 1,
          MvPolynomial.X 2] S₀ ∧
    7744 * S₀ =
      MvPolynomial.aeval
        ![MvPolynomial.X 0, 2 * (MvPolynomial.X 1 - MvPolynomial.X 0),
          MvPolynomial.X 2] (a₀ * c₀ - b₀ ^ 2) := by
  sorry

/-- Nonnegativity and exact zero locus of `S₀` on `ℝ³`. -/
theorem counterexample_S0_nonneg (p : Fin 3 → ℝ) :
    0 ≤ MvPolynomial.eval p S₀ ∧
      (MvPolynomial.eval p S₀ = 0 ↔ p 1 = 0 ∧ p 0 * p 2 = 0) := by
  sorry

/-- View a monomial exponent as a point of the real coordinate space. -/
noncomputable def exponentPoint {σ : Type} (d : σ →₀ ℕ) : σ → ℝ :=
  fun j => (d j : ℝ)

/-- Every monomial of a summand occurs in half the Newton polytope of
the sum of the squares, equivalently its doubled exponent is in that
Newton polytope. No homogeneity or nonzero assumption is needed. -/
theorem newton_support_of_squares {σ ι : Type} [Fintype σ] [Fintype ι]
    (g : ι → MvPolynomial σ ℝ) (i : ι)
    (d : σ →₀ ℕ) (hd : d ∈ (g i).support) :
    exponentPoint (d + d) ∈ convexHull ℝ
      (exponentPoint '' (↑(∑ j, (g j)^2).support : Set (σ →₀ ℕ))) := by
  sorry

end QuaternaryQuarticSos
