/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuaternaryQuarticSos
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sanity Tests (`QuaternaryQuarticSos.Sanity`)

Affirmative and negative unit tests for all seven domain definitions in `Challenge.lean`
(`embed3`, `IsSumOfSquares`, `a₀`, `b₀`, `c₀`, `S₀`, `exponentPoint`), including the Choi–Lam quaternary quartic
sanity check from the source target and canonical hypothesis-satisfiability witnesses for every
binder-bearing compared theorem (`rank2_reduction`, `counterexample_S0_nonneg`,
`newton_support_of_squares`).
-/

@[expose] public section

namespace QuaternaryQuarticSos.Sanity

open QuaternaryQuarticSos MvPolynomial

/-! ### Choi–Lam quaternary quartic sanity check (`a · Q` is SOS as a sum of 3 squares) -/

theorem choi_lam_af_sos_sanity :
    let u : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0
    let x : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1
    let y : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
    let z : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3
    let a := y ^ 2 + z ^ 2
    let Q := a * u ^ 2 - 4 * x * y * z * u + x ^ 4 + y ^ 2 * z ^ 2
    IsSumOfSquares (a * Q) := by
  dsimp only
  let u : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0
  let x : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1
  let y : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
  let z : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3
  refine ⟨3, ![(y ^ 2 + z ^ 2) * u - 2 * x * y * z, y ^ 2 * z - x ^ 2 * z, x ^ 2 * y - y * z ^ 2], ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### `embed3` affirmative & negative tests -/

theorem embed3_eval_cons (P : MvPolynomial (Fin 3) ℝ) (u : ℝ) (q : Fin 3 → ℝ) :
    MvPolynomial.eval (Fin.cons u q : Fin 4 → ℝ) (embed3 P) = MvPolynomial.eval q P := by
  simp only [embed3, MvPolynomial.eval_rename]
  congr 1

theorem embed3_X0_ne_X0_four :
    embed3 (MvPolynomial.X 0) ≠ (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℝ) := by
  intro h
  have hev := congr_arg (MvPolynomial.eval ![1, 0, 0, 0]) h
  simp [embed3] at hev

/-! ### `IsSumOfSquares` affirmative & negative tests -/

theorem isSumOfSquares_zero : IsSumOfSquares (0 : MvPolynomial (Fin 3) ℝ) :=
  ⟨0, Fin.elim0, by simp⟩

theorem isSumOfSquares_sq_X0 : IsSumOfSquares ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2) :=
  ⟨1, fun _ => MvPolynomial.X 0, by simp⟩

theorem not_isSumOfSquares_neg_one : ¬ IsSumOfSquares (-1 : MvPolynomial (Fin 3) ℝ) := by
  rintro ⟨m, g, hg⟩
  have hev := congr_arg (MvPolynomial.eval (0 : Fin 3 → ℝ)) hg
  simp only [map_neg, map_one, map_sum, map_pow] at hev
  have hnn : 0 ≤ ∑ i : Fin m, (MvPolynomial.eval (0 : Fin 3 → ℝ) (g i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem not_isSumOfSquares_X0 : ¬ IsSumOfSquares (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) := by
  rintro ⟨m, g, hg⟩
  have hev := congr_arg (MvPolynomial.eval ![-1, 0, 0]) hg
  simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, map_sum, map_pow] at hev
  have hnn : 0 ≤ ∑ i : Fin m, (MvPolynomial.eval ![-1, 0, 0] (g i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-! ### `a₀`, `b₀`, `c₀` point-evaluation affirmative & negative checks -/

theorem a0_eval_unit_x : MvPolynomial.eval ![1, 0, 0] a₀ = 1 := by
  simp [a₀]

theorem a0_eval_z_axis_zero : MvPolynomial.eval ![0, 0, 1] a₀ = 0 := by
  simp [a₀]

theorem b0_eval_unit_x : MvPolynomial.eval ![1, 0, 0] b₀ = 121 := by
  simp [b₀]

theorem b0_eval_z_axis_zero : MvPolynomial.eval ![0, 0, 1] b₀ = 0 := by
  simp [b₀]

theorem c0_eval_z_axis_pos : MvPolynomial.eval ![0, 0, 1] c₀ = 9216 := by
  simp [c₀]

theorem c0_eval_unit_x : MvPolynomial.eval ![1, 0, 0] c₀ = 22385 := by
  simp [c₀]

theorem c0_eval_origin_zero : MvPolynomial.eval ![0, 0, 0] c₀ = 0 := by
  simp [c₀]

theorem f0_eval_projective_zero :
    MvPolynomial.eval ![-33, 1, -2, 0]
      (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
        2 * embed3 b₀ * MvPolynomial.X 0 + embed3 c₀) = 0 := by
  simp [embed3, a₀, b₀, c₀, map_ofNat]
  norm_num

theorem f0_eval_strictly_pos_point :
    MvPolynomial.eval ![0, 0, 0, 1]
      (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
        2 * embed3 b₀ * MvPolynomial.X 0 + embed3 c₀) = 9216 := by
  simp [embed3, a₀, b₀, c₀, map_ofNat]

/-! ### Negative definition checks for `a₀`, `b₀`, `c₀` -/

theorem a0_ne_zero : a₀ ≠ 0 := by
  intro h
  have hev := congr_arg (MvPolynomial.eval ![1, 0, 0]) h
  rw [a0_eval_unit_x, map_zero] at hev
  norm_num at hev

theorem b0_ne_zero : b₀ ≠ 0 := by
  intro h
  have hev := congr_arg (MvPolynomial.eval ![1, 0, 0]) h
  rw [b0_eval_unit_x, map_zero] at hev
  norm_num at hev

theorem c0_ne_zero : c₀ ≠ 0 := by
  intro h
  have hev := congr_arg (MvPolynomial.eval ![0, 0, 1]) h
  rw [c0_eval_z_axis_pos, map_zero] at hev
  norm_num at hev

/-! ### `S₀` point-evaluation affirmative & negative checks -/

theorem S0_eval_unit_y : MvPolynomial.eval ![0, 1, 0] S₀ = 1 := by
  simp [S₀, MvPolynomial.smul_eq_C_mul]

theorem S0_eval_unit_xz : MvPolynomial.eval ![1, 0, 1] S₀ = 1401 / 484 := by
  simp [S₀, MvPolynomial.smul_eq_C_mul]
  norm_num

theorem S0_eval_zero_locus : MvPolynomial.eval ![1, 0, 0] S₀ = 0 := by
  simp [S₀, MvPolynomial.smul_eq_C_mul]

theorem S0_ne_zero : S₀ ≠ 0 := by
  intro h
  have hev := congr_arg (MvPolynomial.eval ![0, 1, 0]) h
  rw [S0_eval_unit_y, map_zero] at hev
  norm_num at hev

/-! ### Hypothesis-satisfiability witnesses for binder-bearing compared theorems -/

theorem rank2_reduction_nonvacuous :
    ∃ (b : MvPolynomial (Fin 3) ℝ) (c : MvPolynomial (Fin 3) ℝ)
      (_ : QuaternaryQuarticSos.IsSumOfSquares
        (QuaternaryQuarticSos.embed3 QuaternaryQuarticSos.a₀ *
          (QuaternaryQuarticSos.embed3 QuaternaryQuarticSos.a₀ * MvPolynomial.X 0 ^ 2 +
            2 * QuaternaryQuarticSos.embed3 b * MvPolynomial.X 0 +
            QuaternaryQuarticSos.embed3 c))), True := by
  refine ⟨0, 0, ⟨1, fun _ => embed3 a₀ * MvPolynomial.X 0, ?_⟩, trivial⟩
  simp only [map_zero, mul_zero, zero_mul, add_zero, Fin.sum_univ_one]
  ring

theorem counterexample_S0_nonneg_nonvacuous :
    ∃ (_ : Fin 3 → ℝ), True :=
  ⟨0, trivial⟩

open Set

/-- With one variable and one summand, the exponent of X is in its support. -/
theorem newton_support_of_squares_nonvacuous :
    ∃ (σ ι : Type) (_ : Fintype σ) (_ : Fintype ι)
      (g : ι → MvPolynomial σ ℝ) (i : ι)
      (d : σ →₀ ℕ) (_ : d ∈ (g i).support), True := by
  refine ⟨Fin 1, Fin 1, inferInstance, inferInstance,
    fun _ => X 0, 0, Finsupp.single 0 1, ?_, trivial⟩
  rw [support_X]
  exact Finset.mem_singleton_self _

theorem exponentPoint_single :
    exponentPoint (Finsupp.single (0 : Fin 2) 3) 0 = 3 := by
  norm_num [exponentPoint]

theorem exponentPoint_off_diagonal :
    exponentPoint (Finsupp.single (0 : Fin 2) 3) 1 ≠ 3 := by
  norm_num [exponentPoint]

/-- Omitting the doubling fails even for one square. -/
theorem undoubled_exponent_fails :
    exponentPoint (Finsupp.single (0 : Fin 1) 1) ∉ convexHull ℝ
    (exponentPoint '' (↑((X 0 : MvPolynomial (Fin 1) ℝ)^2).support :
      Set (Fin 1 →₀ ℕ))) := by
  rw [support_X_pow, Finset.coe_singleton, Set.image_singleton, convexHull_singleton]
  intro h
  have bad := congrFun (Set.mem_singleton_iff.mp h) (0 : Fin 1)
  norm_num [exponentPoint] at bad

/-- Doubled exponents can disappear from the support, even when the
summands are real and each coefficient is integral. -/
theorem support_instead_of_hull_fails :
    exponentPoint (Finsupp.single (0 : Fin 1) 2) ∉ exponentPoint ''
      (↑((1 - (X 0 : MvPolynomial (Fin 1) ℝ)^2)^2 + X 0^2 + X 0^2).support :
        Set (Fin 1 →₀ ℕ)) := by
  rintro ⟨m, hm, heq⟩
  have hone : m = Finsupp.single 0 2 := by
    apply Finsupp.ext
    intro k
    have hc := congrFun heq k
    simpa only [exponentPoint, Nat.cast_inj] using hc
  subst m
  revert hm
  change Finsupp.single (0 : Fin 1) 2 ∉
    ((1 - (X 0 : MvPolynomial (Fin 1) ℝ)^2)^2 + X 0^2 + X 0^2).support
  have h : (1 - (X 0 : MvPolynomial (Fin 1) ℝ)^2)^2 + X 0^2 + X 0^2 =
      1 + X 0^4 := by ring
  have h0 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := by
    intro he
    have hx := DFunLike.congr_fun he 0
    norm_num at hx
  have h4 : (Finsupp.single (0 : Fin 1) 4 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := by
    intro he
    have hx := DFunLike.congr_fun he 0
    norm_num at hx
  have hadd (p q : MvPolynomial (Fin 1) ℝ) (m : Fin 1 →₀ ℕ) :
      (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [h, mem_support_iff, hadd, coeff_one, coeff_X_pow, ite_eq_right h0, ite_eq_right h4]
  simp

end QuaternaryQuarticSos.Sanity
