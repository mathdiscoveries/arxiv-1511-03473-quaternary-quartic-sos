/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuaternaryQuarticSos.Defs
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# A support bound for sums of real polynomial squares

Work with the doubled exponents of the summands. At a vertex of their
convex hull, the coefficient of the sum of squares is strictly positive.
-/

public section

namespace QuaternaryQuarticSos

open MvPolynomial Set

/-- Every monomial of a summand occurs in half the Newton polytope of
the sum of the squares, equivalently its doubled exponent is in that
Newton polytope. No homogeneity or nonzero assumption is needed. -/
theorem newton_support_of_squares {σ ι : Type} [Fintype σ] [Fintype ι]
    (g : ι → MvPolynomial σ ℝ) (i : ι)
    (d : σ →₀ ℕ) (hd : d ∈ (g i).support) :
    exponentPoint (d + d) ∈ convexHull ℝ
      (exponentPoint '' (↑(∑ j, (g j)^2).support : Set (σ →₀ ℕ))) := by
  classical
  let e : (σ →₀ ℕ) → σ → ℝ := fun v => exponentPoint (v + v)
  let A := ⋃ j, e '' (↑(g j).support : Set (σ →₀ ℕ))
  let P := ∑ j, (g j)^2
  let B := exponentPoint '' (↑P.support : Set (σ →₀ ℕ))
  have afin : A.Finite :=
    finite_iUnion fun j => ((g j).support.finite_toSet.image e)
  have bfin : B.Finite := P.support.finite_toSet.image exponentPoint
  have hin (j : ι) (v : σ →₀ ℕ) (hv : v ∈ (g j).support) :
      e v ∈ convexHull ℝ A :=
    subset_convexHull ℝ A (mem_iUnion.2 ⟨j, v, hv, rfl⟩)
  have einj : Function.Injective e := by
    intro u v heq
    ext k
    have hh := congrFun heq k
    simp only [e, exponentPoint, Finsupp.add_apply, Nat.cast_inj] at hh
    omega
  have verts : (convexHull ℝ A).extremePoints ℝ ⊆ B := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (show x ∈ A from
      extremePoints_convexHull_subset hx)
    obtain ⟨v, hv, rfl⟩ := hj
    have diag (k : ι) : ((g k)^2).coeff (v + v) = ((g k).coeff v)^2 := by
      rw [pow_two, coeff_mul, pow_two]
      refine Finset.sum_eq_single_of_mem (v, v)
        (Finset.mem_antidiagonal.mpr rfl) ?_
      rintro ⟨a, b⟩ hab hne
      change (g k).coeff a * (g k).coeff b = 0
      by_cases ha : (g k).coeff a = 0
      · exact mul_eq_zero_of_left ha _
      by_cases hb : (g k).coeff b = 0
      · exact mul_eq_zero_of_right _ hb
      have hadd : a + b = v + v := Finset.mem_antidiagonal.mp hab
      have hmid : e v ∈ openSegment ℝ (e a) (e b) := by
        refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext n
        have h : ((a + b) n : ℝ) = ((v + v) n : ℝ) := by rw [hadd]
        simp only [e, exponentPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.add_apply, Nat.cast_add] at h ⊢
        linarith
      obtain ⟨ha', hb'⟩ := (mem_extremePoints.mp hx).2 _ (hin k a
        (mem_support_iff.mpr ha)) _ (hin k b (mem_support_iff.mpr hb)) hmid
      exact (hne (Prod.ext (einj ha') (einj hb'))).elim
    refine ⟨v + v, ?_, rfl⟩
    change v + v ∈ P.support
    apply mem_support_iff.mpr
    change (∑ k, (g k)^2).coeff (v + v) ≠ 0
    rw [coeff_sum]
    simp_rw [diag]
    exact ne_of_gt (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (mem_support_iff.mp hv)⟩)
  have inclusion : convexHull ℝ A ⊆ convexHull ℝ B := by
    have h := closure_convexHull_extremePoints (afin.isCompact_convexHull ℝ)
      (convex_convexHull ℝ A)
    exact h ▸ closure_minimal (convexHull_mono verts) (bfin.isClosed_convexHull ℝ)
  exact inclusion (hin i d hd)

end QuaternaryQuarticSos
