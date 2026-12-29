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
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Core Definitions (`QuaternaryQuarticSos.Defs`)

Definitions matching `Challenge.lean` verbatim for the disproof of Pasechnik's `q = a`
conjecture (arXiv:1511.03473v4, Abstract and Section 1).
-/

@[expose] public section

namespace QuaternaryQuarticSos

/-- Embedding `ℝ[x, y, z] ↪ ℝ[u, x, y, z]` sending variables `(0, 1, 2)` to `(1, 2, 3)`,
leaving variable `0` for `u`. -/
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

/-- The Motzkin-type ternary sextic
`S₀(X, Y, Z) = (144/121) X² Z⁴ + (75/44) X⁴ Z² + Y⁶ - 3 X² Y² Z²`. -/
noncomputable def S₀ : MvPolynomial (Fin 3) ℝ :=
  (144 / 121 : ℝ) • (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 4) +
  (75 / 44 : ℝ) • (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 2 ^ 2) +
  MvPolynomial.X 1 ^ 6 - 3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2

/-- View a monomial exponent as a point of the real coordinate space. -/
noncomputable def exponentPoint {σ : Type} (d : σ →₀ ℕ) : σ → ℝ :=
  fun j => (d j : ℝ)

end QuaternaryQuarticSos
