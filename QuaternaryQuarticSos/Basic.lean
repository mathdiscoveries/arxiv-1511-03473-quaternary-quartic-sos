/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuaternaryQuarticSos.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-Kernel Disproof of Pasechnik's Conjecture (`arXiv:1511.03473v4`)

We construct an explicit integer counterexample `(a₀, b₀, c₀)` of degrees `(2, 3, 4)` in `ℝ[x, y, z]`:
- `a₀ = x² + y²`
- `b₀ = 121 x³ - 22 x² y + 96 y z²`
- `c₀ = 22385 x⁴ + 17908 x³ y + 7139 x² y² - 10032 x² z² + 1452 x y³ + 121 y⁴ + 9216 z⁴`

Proof structure (pure kernel, 0 `sorry`, 0 `native_decide`):
1. `f = a₀ u² + 2 b₀ u + c₀ ≥ 0` on `ℝ⁴`, via the exact identity
   `a₀ c₀ - b₀² = 7744 · S₀(x, x + y/2, z)` where
   `S₀(X, Y, Z) = (Z⁴ X² + Z² X⁴ + Y⁶ - 3 X² Y² Z²) + (23/121) X² Z⁴ + (31/44) X⁴ Z² ≥ 0`.
2. `S₀` (hence `Δ₀ = a₀ c₀ - b₀²`) is not SOS in `ℝ[x, y, z]`, certified by an explicit
   parity-even rational linear functional `evalL` with strictly positive-definite
   `1 + 3 + 3 + 3` block-diagonal moment matrix and `evalL S₀ = -3655/1936 < 0`.
3. Rank-2 Reduction Theorem: for `a₀ = x² + y²`, any SOS representation of `a₀ · f` in
   `ℝ[u, x, y, z]` forces `a₀ c₀ - b₀²` to be SOS in `ℝ[x, y, z]`.
-/

@[expose] public section

namespace QuaternaryQuarticSos

open MvPolynomial

section Helpers

private noncomputable def x3 : MvPolynomial (Fin 3) ℝ := X 0
private noncomputable def y3 : MvPolynomial (Fin 3) ℝ := X 1
private noncomputable def z3 : MvPolynomial (Fin 3) ℝ := X 2

/- ### 1. Zero-from-eval and homogeneity extraction -/

private lemma poly_eq_zero_of_eval_eq_zero (q : Polynomial ℝ)
    (hq : ∀ r : ℝ, q.eval r = 0) : q = 0 := by
  by_contra hne
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset q.roots.toFinset
  have hmem : r ∈ q.roots := (Polynomial.mem_roots hne).2 (hq r)
  exact hr (Multiset.mem_toFinset.2 hmem)

private lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ),
      (∀ p : Fin n → ℝ, MvPolynomial.eval p P = 0) → P = 0
  | 0, P, hP => by
    ext d
    have hd : d = 0 := Subsingleton.elim d 0
    subst hd
    have h0 := hP Fin.elim0
    rw [MvPolynomial.eval_eq'] at h0
    have hsupp : P.support ⊆ {0} := fun m _ => Finset.mem_singleton.2 (Subsingleton.elim m 0)
    rw [Finset.sum_subset hsupp (by simp)] at h0
    simpa using h0
  | n + 1, P, hP => by
    apply (MvPolynomial.finSuccEquiv ℝ n).injective
    rw [map_zero]
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply mvPoly_eq_zero_of_eval_eq_zero
    intro p
    let Q := MvPolynomial.finSuccEquiv ℝ n P
    have hmap : Q.map (MvPolynomial.eval p) = 0 := by
      apply poly_eq_zero_of_eval_eq_zero
      intro r
      have hev : (Q.map (MvPolynomial.eval p)).eval r = MvPolynomial.eval (Fin.cons r p) P := by
        simpa [Q] using (MvPolynomial.eval_eq_eval_mv_eval' p r P).symm
      rw [hev]
      exact hP (Fin.cons r p)
    have hk := congr_arg (fun q : Polynomial ℝ => q.coeff k) hmap
    simpa [Polynomial.coeff_map, Q] using hk

private lemma eq_zero_of_sum_sq_eq_zero {n m : ℕ} {h : Fin m → MvPolynomial (Fin n) ℝ}
    (H : ∑ i : Fin m, (h i) ^ 2 = 0) (i : Fin m) : h i = 0 := by
  apply mvPoly_eq_zero_of_eval_eq_zero
  intro p
  have hp : ∑ j : Fin m, (MvPolynomial.eval p (h j)) ^ 2 = 0 := by
    have := congr_arg (MvPolynomial.eval p) H
    simpa [map_sum, map_pow] using this
  have hsq : (MvPolynomial.eval p (h i)) ^ 2 = 0 := by
    have hle := Finset.single_le_sum (f := fun j => (MvPolynomial.eval p (h j)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith [sq_nonneg (MvPolynomial.eval p (h i))]
  exact sq_eq_zero_iff.1 hsq

private lemma poly_sq_coeff_of_hi {R : Type*} [CommRing R] (f : Polynomial R) (D : ℕ)
    (hD : ∀ k > D, f.coeff k = 0) : (f ^ 2).coeff (2 * D) = (f.coeff D) ^ 2 := by
  rw [sq, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (D, D)]
  · ring
  · intro ab hab hne
    have hsum : ab.1 + ab.2 = 2 * D := by simpa using hab
    rcases lt_or_gt_of_ne (show ab.1 ≠ D by intro heq; apply hne; ext <;> omega) with hlt | hgt
    · rw [hD ab.2 (by omega), mul_zero]
    · rw [hD ab.1 hgt, zero_mul]
  · intro hnot
    exfalso
    apply hnot
    simp [two_mul]

private lemma poly_sq_coeff_of_lo {R : Type*} [CommRing R] (f : Polynomial R) (k : ℕ)
    (hk : ∀ j < k, f.coeff j = 0) : (f ^ 2).coeff (2 * k) = (f.coeff k) ^ 2 := by
  rw [sq, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (k, k)]
  · ring
  · intro ab hab hne
    have hsum : ab.1 + ab.2 = 2 * k := by simpa using hab
    rcases lt_or_gt_of_ne (show ab.1 ≠ k by intro heq; apply hne; ext <;> omega) with hlt | hgt
    · rw [hk ab.1 hlt, zero_mul]
    · rw [hk ab.2 (by omega), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    simp [two_mul]

private lemma poly_real_sum_sq_coeff_zero {m d : ℕ} {q : Fin m → Polynomial ℝ} {r : ℝ}
    (H : ∑ i : Fin m, (q i) ^ 2 = Polynomial.C r * Polynomial.X ^ (2 * d)) :
    ∀ k ≠ d, ∀ i : Fin m, (q i).coeff k = 0 := by
  have habove : ∀ D : ℕ, (∀ i : Fin m, ∀ k > D, (q i).coeff k = 0) →
      ∀ k > d, ∀ i : Fin m, (q i).coeff k = 0 := by
    intro D
    induction D with
    | zero =>
      intro hD k hk i
      exact hD i k (by omega)
    | succ D ih =>
      intro hD
      by_cases hle : D + 1 ≤ d
      · intro k hk i
        exact hD i k (by omega)
      · have htop : ∀ i : Fin m, (q i).coeff (D + 1) = 0 := by
          have hcoeff := congr_arg (fun f : Polynomial ℝ => f.coeff (2 * (D + 1))) H
          rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
          have hne : 2 * (D + 1) ≠ 2 * d := by omega
          simp only [hne, ↓reduceIte] at hcoeff
          have hterm : ∀ i : Fin m, ((q i) ^ 2).coeff (2 * (D + 1)) = ((q i).coeff (D + 1)) ^ 2 :=
            fun i => poly_sq_coeff_of_hi (q i) (D + 1) (hD i)
          simp_rw [hterm] at hcoeff
          intro i
          have hsq : ((q i).coeff (D + 1)) ^ 2 = 0 := by
            have hle' := Finset.single_le_sum (f := fun j => ((q j).coeff (D + 1)) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)
            linarith [sq_nonneg ((q i).coeff (D + 1))]
          exact sq_eq_zero_iff.1 hsq
        apply ih
        intro i k hk
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt'
        · exact htop i
        · exact hD i k hgt'
  have hhi : ∀ k > d, ∀ i : Fin m, (q i).coeff k = 0 := by
    apply habove (Finset.univ.sup fun i => (q i).natDegree)
    intro i k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_univ i)) hk
  have hlo : ∀ k < d, ∀ i : Fin m, (q i).coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hcoeff := congr_arg (fun f : Polynomial ℝ => f.coeff (2 * k)) H
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
      have hne : 2 * k ≠ 2 * d := by omega
      simp only [hne, ↓reduceIte] at hcoeff
      have hterm : ∀ i : Fin m, ((q i) ^ 2).coeff (2 * k) = ((q i).coeff k) ^ 2 :=
        fun i => poly_sq_coeff_of_lo (q i) k (fun j hj => ih j hj (by omega) i)
      simp_rw [hterm] at hcoeff
      intro i
      have hsq : ((q i).coeff k) ^ 2 = 0 := by
        have hle' := Finset.single_le_sum (f := fun j => ((q j).coeff k) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        linarith [sq_nonneg ((q i).coeff k)]
      exact sq_eq_zero_iff.1 hsq
  intro k hne i
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlo k hlt i
  · exact hhi k hgt i

private noncomputable def scalePoly {n : ℕ} (p : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval (fun j => Polynomial.C (p j) * Polynomial.X)

private lemma scalePoly_coeff {n : ℕ} (p : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    (scalePoly p P).coeff k = MvPolynomial.eval p (MvPolynomial.homogeneousComponent k P) := by
  induction P using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, Polynomial.coeff_add, hf, hg]
  | monomial s r =>
    simp only [scalePoly, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    have hprod : (∏ i ∈ s.support, (Polynomial.C (p i) * Polynomial.X) ^ s i) =
        Polynomial.C (∏ i ∈ s.support, p i ^ s i) * Polynomial.X ^ (s.sum fun _ e => e) := by
      simp_rw [mul_pow, ← map_pow]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rfl
    have hhc : MvPolynomial.homogeneousComponent k (MvPolynomial.monomial s r) =
        if Finsupp.degree s = k then MvPolynomial.monomial s r else 0 := by
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hs : Finsupp.degree s = k
      · by_cases hd : Finsupp.degree d = k
        · simp [hs, hd]
        · have hne : s ≠ d := fun h => hd (h ▸ hs)
          simp [hs, hd, MvPolynomial.coeff_monomial, hne]
      · by_cases hd : Finsupp.degree d = k
        · have hne : s ≠ d := fun h => hs (h.symm ▸ hd)
          simp [hs, hd, MvPolynomial.coeff_monomial, hne]
        · simp [hs, hd]
    have hdeg : (s.sum fun _ e => e) = Finsupp.degree s := rfl
    rw [Finsupp.prod, hprod, hdeg, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, hhc]
    by_cases h : Finsupp.degree s = k
    · subst h
      simp only [↓reduceIte, MvPolynomial.eval_monomial, Finsupp.prod]
    · simp only [h, Ne.symm h, ↓reduceIte, map_zero]

private lemma homogeneous_of_sum_sq_eq {n d m : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous (2 * d)) {g : Fin m → MvPolynomial (Fin n) ℝ}
    (h : P = ∑ i : Fin m, (g i) ^ 2) :
    ∀ i : Fin m, (g i).IsHomogeneous d := by
  intro i
  have hcomp : ∀ k ≠ d, MvPolynomial.homogeneousComponent k (g i) = 0 := by
    intro k hk
    apply mvPoly_eq_zero_of_eval_eq_zero
    intro p
    rw [← scalePoly_coeff]
    have hscale : ∑ j : Fin m, (scalePoly p (g j)) ^ 2 =
        Polynomial.C (MvPolynomial.eval p P) * Polynomial.X ^ (2 * d) := by
      have h1 : ∑ j : Fin m, scalePoly p (g j) ^ 2 = scalePoly p P := by
        rw [h, map_sum]; simp [map_pow]
      rw [h1]
      ext t
      rw [scalePoly_coeff, Polynomial.coeff_C_mul_X_pow]
      split_ifs with ht
      · subst ht
        rw [MvPolynomial.homogeneousComponent_eq_self hP]
      · rw [MvPolynomial.homogeneousComponent_eq_zero' t P (fun s hs => by
          have hdeg : Finsupp.degree s = 2 * d := by
            rw [Finsupp.degree_eq_weight_one]
            exact hP (MvPolynomial.mem_support_iff.1 hs)
          omega), map_zero]
    exact poly_real_sum_sq_coeff_zero hscale k hk i
  have hsum := MvPolynomial.sum_homogeneousComponent (g i)
  have hgi : g i = MvPolynomial.homogeneousComponent d (g i) := by
    by_cases hd : d ∈ Finset.range ((g i).totalDegree + 1)
    · conv_lhs => rw [← hsum]
      rw [Finset.sum_eq_single d]
      · intro k _ hkne; exact hcomp k hkne
      · intro hnot; exact absurd hd hnot
    · have hzero : g i = 0 := by
        rw [← hsum]
        exact Finset.sum_eq_zero (fun k hk => hcomp k (fun heq => hd (heq ▸ hk)))
      rw [hzero, map_zero]
  rw [hgi]
  exact MvPolynomial.homogeneousComponent_isHomogeneous d (g i)

/- ### 2. Concrete counterexample witness and global nonnegativity -/


private lemma isHom_nat (k : ℕ) : (k : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 3) (k : ℝ)

private lemma ha₀ : a₀.IsHomogeneous 2 := by
  unfold a₀
  exact (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow 2 |>.add
    ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow 2)

private lemma hb₀ : b₀.IsHomogeneous 3 := by
  unfold b₀
  have hx := MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)
  have hy := MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)
  have hz := MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)
  have h1 : ((121 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 3).IsHomogeneous 3 := by
    simpa using (isHom_nat 121).mul (hx.pow 3)
  have h2 : ((22 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2 * X 1).IsHomogeneous 3 := by
    have h2a : ((22 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2).IsHomogeneous 2 := by
      simpa using (isHom_nat 22).mul (hx.pow 2)
    simpa using h2a.mul hy
  have h3 : ((96 : MvPolynomial (Fin 3) ℝ) * X 1 * X 2 ^ 2).IsHomogeneous 3 := by
    have h3a : ((96 : MvPolynomial (Fin 3) ℝ) * X 1).IsHomogeneous 1 := by
      simpa using (isHom_nat 96).mul hy
    simpa using h3a.mul (hz.pow 2)
  exact (h1.sub h2).add h3

private lemma hc₀ : c₀.IsHomogeneous 4 := by
  unfold c₀
  have hx := MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)
  have hy := MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)
  have hz := MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)
  have h1 : ((22385 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 4).IsHomogeneous 4 := by
    simpa using (isHom_nat 22385).mul (hx.pow 4)
  have h2 : ((17908 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 3 * X 1).IsHomogeneous 4 := by
    have h2a : ((17908 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 3).IsHomogeneous 3 := by
      simpa using (isHom_nat 17908).mul (hx.pow 3)
    simpa using h2a.mul hy
  have h3 : ((7139 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2 * X 1 ^ 2).IsHomogeneous 4 := by
    have h3a : ((7139 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2).IsHomogeneous 2 := by
      simpa using (isHom_nat 7139).mul (hx.pow 2)
    simpa using h3a.mul (hy.pow 2)
  have h4 : ((10032 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2 * X 2 ^ 2).IsHomogeneous 4 := by
    have h4a : ((10032 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2).IsHomogeneous 2 := by
      simpa using (isHom_nat 10032).mul (hx.pow 2)
    simpa using h4a.mul (hz.pow 2)
  have h5 : ((1452 : MvPolynomial (Fin 3) ℝ) * X 0 * X 1 ^ 3).IsHomogeneous 4 := by
    have h5a : ((1452 : MvPolynomial (Fin 3) ℝ) * X 0).IsHomogeneous 1 := by
      simpa using (isHom_nat 1452).mul hx
    simpa using h5a.mul (hy.pow 3)
  have h6 : ((121 : MvPolynomial (Fin 3) ℝ) * X 1 ^ 4).IsHomogeneous 4 := by
    simpa using (isHom_nat 121).mul (hy.pow 4)
  have h7 : ((9216 : MvPolynomial (Fin 3) ℝ) * X 2 ^ 4).IsHomogeneous 4 := by
    simpa using (isHom_nat 9216).mul (hz.pow 4)
  exact (((((h1.add h2).add h3).sub h4).add h5).add h6).add h7

private lemma hS₀_hom : S₀.IsHomogeneous 6 := by
  unfold S₀
  have hx := MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)
  have hy := MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)
  have hz := MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)
  have h1 : ((144 / 121 : ℝ) • (X 0 ^ 2 * X 2 ^ 4 : MvPolynomial (Fin 3) ℝ)).IsHomogeneous 6 := by
    rw [MvPolynomial.smul_eq_C_mul]
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (144 / 121 : ℝ)).mul ((hx.pow 2).mul (hz.pow 4))
  have h2 : ((75 / 44 : ℝ) • (X 0 ^ 4 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ)).IsHomogeneous 6 := by
    rw [MvPolynomial.smul_eq_C_mul]
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (75 / 44 : ℝ)).mul ((hx.pow 4).mul (hz.pow 2))
  have h3 : (X 1 ^ 6 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 6 := hy.pow 6
  have h4 : ((3 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2).IsHomogeneous 6 := by
    have h4a : ((3 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2).IsHomogeneous 2 := by
      simpa using (isHom_nat 3).mul (hx.pow 2)
    have h4b : ((3 : MvPolynomial (Fin 3) ℝ) * X 0 ^ 2 * X 1 ^ 2).IsHomogeneous 4 := by
      simpa using h4a.mul (hy.pow 2)
    simpa using h4b.mul (hz.pow 2)
  exact ((h1.add h2).add h3).sub h4

private lemma motzkin_nonneg (X Y Z : ℝ) :
    0 ≤ Z ^ 4 * X ^ 2 + Z ^ 2 * X ^ 4 + Y ^ 6 - 3 * X ^ 2 * Y ^ 2 * Z ^ 2 := by
  have hs : 0 ≤ |X * Z| := abs_nonneg _
  have h1 : X ^ 2 * Z ^ 2 = |X * Z| ^ 2 := by rw [sq_abs]; ring
  have h2 : 2 * |X * Z| ≤ X ^ 2 + Z ^ 2 := by
    rw [abs_mul]; nlinarith [sq_abs X, sq_abs Z, sq_nonneg (|X| - |Z|)]
  have h3 : 0 ≤ (|X * Z| - Y ^ 2) ^ 2 * (2 * |X * Z| + Y ^ 2) := by positivity
  have h4 : 0 ≤ |X * Z| ^ 2 * (X ^ 2 + Z ^ 2 - 2 * |X * Z|) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

private lemma hnonneg₀ :
    ∀ p : Fin 4 → ℝ,
      0 ≤ MvPolynomial.eval p
        (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
          2 * embed3 b₀ * MvPolynomial.X 0 + embed3 c₀) := by
  intro p
  set u := p 0
  set x := p 1
  set y := p 2
  set z := p 3
  have heval : MvPolynomial.eval p
      (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
        2 * embed3 b₀ * MvPolynomial.X 0 + embed3 c₀) =
      (x ^ 2 + y ^ 2) * u ^ 2 +
      2 * (121 * x ^ 3 - 22 * x ^ 2 * y + 96 * y * z ^ 2) * u +
      (22385 * x ^ 4 + 17908 * x ^ 3 * y + 7139 * x ^ 2 * y ^ 2 -
        10032 * x ^ 2 * z ^ 2 + 1452 * x * y ^ 3 + 121 * y ^ 4 + 9216 * z ^ 4) := by
    simp only [embed3, a₀, b₀, c₀, map_add, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_rename, MvPolynomial.eval_X]
    rfl
  rw [heval]
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨hx, hy⟩
    rw [hx, hy]
    have : (0 ^ 2 + 0 ^ 2) * u ^ 2 +
        2 * (121 * 0 ^ 3 - 22 * 0 ^ 2 * 0 + 96 * 0 * z ^ 2) * u +
        (22385 * 0 ^ 4 + 17908 * 0 ^ 3 * 0 + 7139 * 0 ^ 2 * 0 ^ 2 -
          10032 * 0 ^ 2 * z ^ 2 + 1452 * 0 * 0 ^ 3 + 121 * 0 ^ 4 + 9216 * z ^ 4) =
        9216 * z ^ 4 := by ring
    rw [this]
    positivity
  · have ha_pos : 0 < x ^ 2 + y ^ 2 := by
      rcases not_and_or.1 hxy with hx | hy
      · positivity
      · positivity
    have hid :
        (x ^ 2 + y ^ 2) *
          ((x ^ 2 + y ^ 2) * u ^ 2 +
            2 * (121 * x ^ 3 - 22 * x ^ 2 * y + 96 * y * z ^ 2) * u +
            (22385 * x ^ 4 + 17908 * x ^ 3 * y + 7139 * x ^ 2 * y ^ 2 -
              10032 * x ^ 2 * z ^ 2 + 1452 * x * y ^ 3 + 121 * y ^ 4 + 9216 * z ^ 4)) =
        ((x ^ 2 + y ^ 2) * u + (121 * x ^ 3 - 22 * x ^ 2 * y + 96 * y * z ^ 2)) ^ 2 +
        7744 * ((z ^ 4 * x ^ 2 + z ^ 2 * x ^ 4 + (x + y / 2) ^ 6 - 3 * x ^ 2 * (x + y / 2) ^ 2 * z ^ 2) +
          (23 / 121 : ℝ) * x ^ 2 * z ^ 4 + (31 / 44 : ℝ) * x ^ 4 * z ^ 2) := by
      ring
    have hM := motzkin_nonneg x (x + y / 2) z
    have hprod : 0 ≤ (x ^ 2 + y ^ 2) *
        ((x ^ 2 + y ^ 2) * u ^ 2 +
          2 * (121 * x ^ 3 - 22 * x ^ 2 * y + 96 * y * z ^ 2) * u +
          (22385 * x ^ 4 + 17908 * x ^ 3 * y + 7139 * x ^ 2 * y ^ 2 -
            10032 * x ^ 2 * z ^ 2 + 1452 * x * y ^ 3 + 121 * y ^ 4 + 9216 * z ^ 4)) := by
      rw [hid]
      have hsq1 : 0 ≤ ((x ^ 2 + y ^ 2) * u + (121 * x ^ 3 - 22 * x ^ 2 * y + 96 * y * z ^ 2)) ^ 2 := sq_nonneg _
      have he1 : 0 ≤ (23 / 121 : ℝ) * x ^ 2 * z ^ 4 := by positivity
      have he2 : 0 ≤ (31 / 44 : ℝ) * x ^ 4 * z ^ 2 := by positivity
      linarith
    nlinarith

/- ### 3. Exact rational dual moment certificate proving `¬ IsSumOfSquares (a₀ * c₀ - b₀ ^ 2)` -/

private noncomputable def idx3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private lemma idx3_apply_zero (a b c : ℕ) : idx3 a b c 0 = a := by simp [idx3]
private lemma idx3_apply_one (a b c : ℕ) : idx3 a b c 1 = b := by simp [idx3]
private lemma idx3_apply_two (a b c : ℕ) : idx3 a b c 2 = c := by simp [idx3]

private lemma idx3_eq_iff (a b c a' b' c' : ℕ) :
    idx3 a b c = idx3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [idx3_apply_zero] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) h
    · simpa [idx3_apply_one] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h
    · simpa [idx3_apply_two] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma finsupp_eq_idx3 (d : Fin 3 →₀ ℕ) : d = idx3 (d 0) (d 1) (d 2) := by
  ext t; fin_cases t <;> simp [idx3]

private lemma weight_one_fin3 (d : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) d = d 0 + d 1 + d 2 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]

private lemma monomial_eq_x3_y3_z3 (a b c : ℕ) (r : ℝ) :
    MvPolynomial.monomial (idx3 a b c) r = C r * x3 ^ a * y3 ^ b * z3 ^ c := by
  simp only [idx3, x3, y3, z3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private noncomputable def c3 (a b c : ℕ) : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ :=
  MvPolynomial.lcoeff ℝ (idx3 a b c)

private lemma c3_mon (i j k a b c : ℕ) (r : ℝ) :
    c3 i j k (C r * x3 ^ a * y3 ^ b * z3 ^ c) =
      if a = i ∧ b = j ∧ c = k then r else 0 := by
  rw [← monomial_eq_x3_y3_z3, c3, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  simp only [idx3_eq_iff]

private noncomputable def evalL : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ :=
  (1 : ℝ) • c3 2 2 2 +
  (1 / 100 : ℝ) • c3 4 0 2 +
  (1 / 2 : ℝ) • c3 2 0 4 +
  (1 / 2 : ℝ) • c3 0 6 0 +
  (3 : ℝ) • c3 2 4 0 +
  (20 : ℝ) • c3 4 2 0 +
  (450 : ℝ) • c3 6 0 0 +
  (200 : ℝ) • c3 0 4 2 +
  (1000000 : ℝ) • c3 0 2 4 +
  (1000000000000 : ℝ) • c3 0 0 6

private noncomputable def flipVar (s0 s1 s2 : ℝ) :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval ![C s0 * x3, C s1 * y3, C s2 * z3]

private lemma c3_flipVar (s0 s1 s2 : ℝ) (i j k : ℕ) (P : MvPolynomial (Fin 3) ℝ) :
    c3 i j k (flipVar s0 s1 s2 P) = s0 ^ i * s1 ^ j * s2 ^ k * c3 i j k P := by
  induction P using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]; ring
  | monomial d r =>
    rw [finsupp_eq_idx3 d, monomial_eq_x3_y3_z3]
    have hflip : flipVar s0 s1 s2 (C r * x3 ^ d 0 * y3 ^ d 1 * z3 ^ d 2) =
        C (r * s0 ^ d 0 * s1 ^ d 1 * s2 ^ d 2) * x3 ^ d 0 * y3 ^ d 1 * z3 ^ d 2 := by
      simp only [flipVar, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        x3, y3, z3, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hflip, c3_mon, c3_mon]
    split_ifs with h
    · rcases h with ⟨rfl, rfl, rfl⟩; ring
    · ring

private lemma evalL_flip_x (P : MvPolynomial (Fin 3) ℝ) :
    evalL (flipVar (-1) 1 1 P) = evalL P := by
  simp only [evalL, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, c3_flipVar]
  norm_num

private lemma evalL_flip_y (P : MvPolynomial (Fin 3) ℝ) :
    evalL (flipVar 1 (-1) 1 P) = evalL P := by
  simp only [evalL, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, c3_flipVar]
  norm_num

private lemma evalL_zero_of_odd {P : MvPolynomial (Fin 3) ℝ} {s0 s1 s2 : ℝ}
    (hs : evalL (flipVar s0 s1 s2 P) = evalL P)
    (hodd : flipVar s0 s1 s2 P = -P) : evalL P = 0 := by
  rw [hodd, map_neg] at hs
  linarith

private lemma hom3_decomp (g : MvPolynomial (Fin 3) ℝ) (hg : g.IsHomogeneous 3) :
    g =
      C (c3 1 1 1 g) * x3 * y3 * z3 +
      (C (c3 3 0 0 g) * x3 ^ 3 + C (c3 1 2 0 g) * x3 * y3 ^ 2 + C (c3 1 0 2 g) * x3 * z3 ^ 2) +
      (C (c3 0 3 0 g) * y3 ^ 3 + C (c3 2 1 0 g) * x3 ^ 2 * y3 + C (c3 0 1 2 g) * y3 * z3 ^ 2) +
      (C (c3 0 0 3 g) * z3 ^ 3 + C (c3 2 0 1 g) * x3 ^ 2 * z3 + C (c3 0 2 1 g) * y3 ^ 2 * z3) := by
  let S : Finset (Fin 3 →₀ ℕ) :=
    {idx3 1 1 1, idx3 3 0 0, idx3 1 2 0, idx3 1 0 2, idx3 0 3 0,
     idx3 2 1 0, idx3 0 1 2, idx3 0 0 3, idx3 2 0 1, idx3 0 2 1}
  have hsub : g.support ⊆ S := by
    intro d hd
    have hdeg : d 0 + d 1 + d 2 = 3 := by
      rw [← weight_one_fin3]
      exact hg (MvPolynomial.mem_support_iff.1 hd)
    rw [finsupp_eq_idx3 d]
    have hmem : ∀ x y z : ℕ, x + y + z = 3 → idx3 x y z ∈ S := by
      intro x y z hxyz
      rcases x with _ | _ | _ | _ | x
      · rcases y with _ | _ | _ | _ | y
        · have : z = 3 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · have : z = 2 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · have : z = 1 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, or_true]
        · have : z = 0 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · omega
      · rcases y with _ | _ | _ | y
        · have : z = 2 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · have : z = 1 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or]
        · have : z = 0 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · omega
      · rcases y with _ | _ | y
        · have : z = 1 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · have : z = 0 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · omega
      · rcases y with _ | y
        · have : z = 0 := by omega
          subst this; simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · omega
      · omega
    exact hmem (d 0) (d 1) (d 2) hdeg
  conv_lhs => rw [g.as_sum]
  rw [Finset.sum_subset hsub (fun d _ hd => by
    rw [MvPolynomial.notMem_support_iff.1 hd, map_zero])]
  dsimp only [S]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_singleton]
  simp only [monomial_eq_x3_y3_z3, c3, MvPolynomial.lcoeff_apply]
  ring

private lemma evalL_mon (a b c : ℕ) (r : ℝ) :
    evalL (C r * x3 ^ a * y3 ^ b * z3 ^ c) =
      (if a = 2 ∧ b = 2 ∧ c = 2 then 1 * r else 0) +
      (if a = 4 ∧ b = 0 ∧ c = 2 then (1 / 100 : ℝ) * r else 0) +
      (if a = 2 ∧ b = 0 ∧ c = 4 then (1 / 2 : ℝ) * r else 0) +
      (if a = 0 ∧ b = 6 ∧ c = 0 then (1 / 2 : ℝ) * r else 0) +
      (if a = 2 ∧ b = 4 ∧ c = 0 then 3 * r else 0) +
      (if a = 4 ∧ b = 2 ∧ c = 0 then 20 * r else 0) +
      (if a = 6 ∧ b = 0 ∧ c = 0 then 450 * r else 0) +
      (if a = 0 ∧ b = 4 ∧ c = 2 then 200 * r else 0) +
      (if a = 0 ∧ b = 2 ∧ c = 4 then 1000000 * r else 0) +
      (if a = 0 ∧ b = 0 ∧ c = 6 then 1000000000000 * r else 0) := by
  simp only [evalL, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, c3_mon, mul_ite, mul_zero]

private lemma evalL_sq_nonneg (g : MvPolynomial (Fin 3) ℝ) (hg : g.IsHomogeneous 3) :
    0 ≤ evalL (g ^ 2) := by
  set c111 := c3 1 1 1 g
  set c300 := c3 3 0 0 g
  set c120 := c3 1 2 0 g
  set c102 := c3 1 0 2 g
  set c030 := c3 0 3 0 g
  set c210 := c3 2 1 0 g
  set c012 := c3 0 1 2 g
  set c003 := c3 0 0 3 g
  set c201 := c3 2 0 1 g
  set c021 := c3 0 2 1 g
  set B0 : MvPolynomial (Fin 3) ℝ := C c111 * x3 * y3 * z3
  set B1 : MvPolynomial (Fin 3) ℝ := C c300 * x3 ^ 3 + C c120 * x3 * y3 ^ 2 + C c102 * x3 * z3 ^ 2
  set B2 : MvPolynomial (Fin 3) ℝ := C c030 * y3 ^ 3 + C c210 * x3 ^ 2 * y3 + C c012 * y3 * z3 ^ 2
  set B3 : MvPolynomial (Fin 3) ℝ := C c003 * z3 ^ 3 + C c201 * x3 ^ 2 * z3 + C c021 * y3 ^ 2 * z3
  have hg_eq : g = B0 + B1 + B2 + B3 := hom3_decomp g hg
  have fB0x : flipVar (-1) 1 1 B0 = -B0 := by
    simp only [B0, flipVar, x3, y3, z3, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one]; ring
  have fB0y : flipVar 1 (-1) 1 B0 = -B0 := by
    simp only [B0, flipVar, x3, y3, z3, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one]; ring
  have fB1x : flipVar (-1) 1 1 B1 = -B1 := by
    simp only [B1, flipVar, x3, y3, z3, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one]; ring
  have fB1y : flipVar 1 (-1) 1 B1 = B1 := by
    simp only [B1, flipVar, x3, y3, z3, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one]; ring
  have fB2x : flipVar (-1) 1 1 B2 = B2 := by
    simp only [B2, flipVar, x3, y3, z3, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one]; ring
  have fB2y : flipVar 1 (-1) 1 B2 = -B2 := by
    simp only [B2, flipVar, x3, y3, z3, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one]; ring
  have fB3x : flipVar (-1) 1 1 B3 = B3 := by
    simp only [B3, flipVar, x3, y3, z3, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one]; ring
  have fB3y : flipVar 1 (-1) 1 B3 = B3 := by
    simp only [B3, flipVar, x3, y3, z3, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_neg, map_one]; ring
  have h01 : evalL (B0 * B1) = 0 :=
    evalL_zero_of_odd (evalL_flip_y _) (by rw [map_mul, fB0y, fB1y]; ring)
  have h02 : evalL (B0 * B2) = 0 :=
    evalL_zero_of_odd (evalL_flip_x _) (by rw [map_mul, fB0x, fB2x]; ring)
  have h03 : evalL (B0 * B3) = 0 :=
    evalL_zero_of_odd (evalL_flip_x _) (by rw [map_mul, fB0x, fB3x]; ring)
  have h12 : evalL (B1 * B2) = 0 :=
    evalL_zero_of_odd (evalL_flip_x _) (by rw [map_mul, fB1x, fB2x]; ring)
  have h13 : evalL (B1 * B3) = 0 :=
    evalL_zero_of_odd (evalL_flip_x _) (by rw [map_mul, fB1x, fB3x]; ring)
  have h23 : evalL (B2 * B3) = 0 :=
    evalL_zero_of_odd (evalL_flip_y _) (by rw [map_mul, fB2y, fB3y]; ring)
  have hsplit : g ^ 2 = B0 ^ 2 + B1 ^ 2 + B2 ^ 2 + B3 ^ 2 +
      2 * (B0 * B1) + 2 * (B0 * B2) + 2 * (B0 * B3) +
      2 * (B1 * B2) + 2 * (B1 * B3) + 2 * (B2 * B3) := by
    rw [hg_eq]; ring
  have heval_sum : evalL (g ^ 2) = evalL (B0 ^ 2) + evalL (B1 ^ 2) + evalL (B2 ^ 2) + evalL (B3 ^ 2) := by
    rw [hsplit]
    have h2 : ∀ P : MvPolynomial (Fin 3) ℝ, evalL (2 * P) = 2 * evalL P := fun P => by
      have : (2 : MvPolynomial (Fin 3) ℝ) * P = (2 : ℝ) • P := by
        rw [MvPolynomial.smul_eq_C_mul, map_ofNat]
      rw [this, map_smul, smul_eq_mul]
    simp only [map_add, h2, h01, h02, h03, h12, h13, h23, mul_zero, add_zero]
  rw [heval_sum]
  have hB0 : evalL (B0 ^ 2) = c111 ^ 2 := by
    have : B0 ^ 2 = C (c111 ^ 2) * x3 ^ 2 * y3 ^ 2 * z3 ^ 2 := by
      simp only [B0, map_pow]; ring
    rw [this, evalL_mon]; norm_num
  have hB1 : evalL (B1 ^ 2) =
      450 * c300 ^ 2 + 40 * c300 * c120 + (1 / 50 : ℝ) * c300 * c102 +
      3 * c120 ^ 2 + 2 * c120 * c102 + (1 / 2 : ℝ) * c102 ^ 2 := by
    have : B1 ^ 2 =
        C (c300 ^ 2) * x3 ^ 6 * y3 ^ 0 * z3 ^ 0 +
        C (2 * c300 * c120) * x3 ^ 4 * y3 ^ 2 * z3 ^ 0 +
        C (2 * c300 * c102) * x3 ^ 4 * y3 ^ 0 * z3 ^ 2 +
        C (c120 ^ 2) * x3 ^ 2 * y3 ^ 4 * z3 ^ 0 +
        C (2 * c120 * c102) * x3 ^ 2 * y3 ^ 2 * z3 ^ 2 +
        C (c102 ^ 2) * x3 ^ 2 * y3 ^ 0 * z3 ^ 4 := by
      simp only [B1, map_mul, map_pow, map_ofNat]; ring
    rw [this]; simp only [map_add, evalL_mon]; norm_num; ring
  have hB2 : evalL (B2 ^ 2) =
      (1 / 2 : ℝ) * c030 ^ 2 + 6 * c030 * c210 + 400 * c030 * c012 +
      20 * c210 ^ 2 + 2 * c210 * c012 + 1000000 * c012 ^ 2 := by
    have : B2 ^ 2 =
        C (c030 ^ 2) * x3 ^ 0 * y3 ^ 6 * z3 ^ 0 +
        C (2 * c030 * c210) * x3 ^ 2 * y3 ^ 4 * z3 ^ 0 +
        C (2 * c030 * c012) * x3 ^ 0 * y3 ^ 4 * z3 ^ 2 +
        C (c210 ^ 2) * x3 ^ 4 * y3 ^ 2 * z3 ^ 0 +
        C (2 * c210 * c012) * x3 ^ 2 * y3 ^ 2 * z3 ^ 2 +
        C (c012 ^ 2) * x3 ^ 0 * y3 ^ 2 * z3 ^ 4 := by
      simp only [B2, map_mul, map_pow, map_ofNat]; ring
    rw [this]; simp only [map_add, evalL_mon]; norm_num; ring
  have hB3 : evalL (B3 ^ 2) =
      1000000000000 * c003 ^ 2 + c003 * c201 + 2000000 * c003 * c021 +
      (1 / 100 : ℝ) * c201 ^ 2 + 2 * c201 * c021 + 200 * c021 ^ 2 := by
    have : B3 ^ 2 =
        C (c003 ^ 2) * x3 ^ 0 * y3 ^ 0 * z3 ^ 6 +
        C (2 * c003 * c201) * x3 ^ 2 * y3 ^ 0 * z3 ^ 4 +
        C (2 * c003 * c021) * x3 ^ 0 * y3 ^ 2 * z3 ^ 4 +
        C (c201 ^ 2) * x3 ^ 4 * y3 ^ 0 * z3 ^ 2 +
        C (2 * c201 * c021) * x3 ^ 2 * y3 ^ 2 * z3 ^ 2 +
        C (c021 ^ 2) * x3 ^ 0 * y3 ^ 4 * z3 ^ 2 := by
      simp only [B3, map_mul, map_pow, map_ofNat]; ring
    rw [this]; simp only [map_add, evalL_mon]; norm_num; ring
  have hB0_nn : 0 ≤ evalL (B0 ^ 2) := by rw [hB0]; positivity
  have hB1_nn : 0 ≤ evalL (B1 ^ 2) := by
    rw [hB1]
    have hldlt :
        450 * c300 ^ 2 + 40 * c300 * c120 + (1 / 50 : ℝ) * c300 * c102 +
        3 * c120 ^ 2 + 2 * c120 * c102 + (1 / 2 : ℝ) * c102 ^ 2 =
        450 * (c300 + (2 / 45 : ℝ) * c120 + (1 / 45000 : ℝ) * c102) ^ 2 +
        (19 / 9 : ℝ) * (c120 + (2249 / 4750 : ℝ) * c102) ^ 2 +
        (253997 / 9500000 : ℝ) * c102 ^ 2 := by ring
    rw [hldlt]; positivity
  have hB2_nn : 0 ≤ evalL (B2 ^ 2) := by
    rw [hB2]
    have hldlt :
        (1 / 2 : ℝ) * c030 ^ 2 + 6 * c030 * c210 + 400 * c030 * c012 +
        20 * c210 ^ 2 + 2 * c210 * c012 + 1000000 * c012 ^ 2 =
        (1 / 2 : ℝ) * (c030 + 6 * c210 + 400 * c012) ^ 2 +
        2 * (c210 - (1199 / 2 : ℝ) * c012) ^ 2 +
        (402399 / 2 : ℝ) * c012 ^ 2 := by ring
    rw [hldlt]; positivity
  have hB3_nn : 0 ≤ evalL (B3 ^ 2) := by
    rw [hB3]
    have hldlt :
        1000000000000 * c003 ^ 2 + c003 * c201 + 2000000 * c003 * c021 +
        (1 / 100 : ℝ) * c201 ^ 2 + 2 * c201 * c021 + 200 * c021 ^ 2 =
        1000000000000 * (c003 + (1 / 2000000000000 : ℝ) * c201 + (1 / 1000000 : ℝ) * c021) ^ 2 +
        (39999999999 / 4000000000000 : ℝ) * (c201 + (3999998000000 / 39999999999 : ℝ) * c021) ^ 2 +
        (3960003999800 / 39999999999 : ℝ) * c021 ^ 2 := by ring
    rw [hldlt]; positivity
  linarith

private lemma evalL_S₀ : evalL S₀ = -(3655 / 1936 : ℝ) := by
  have hS : S₀ =
      C (144 / 121 : ℝ) * x3 ^ 2 * y3 ^ 0 * z3 ^ 4 +
      C (75 / 44 : ℝ) * x3 ^ 4 * y3 ^ 0 * z3 ^ 2 +
      C (1 : ℝ) * x3 ^ 0 * y3 ^ 6 * z3 ^ 0 +
      C (-3 : ℝ) * x3 ^ 2 * y3 ^ 2 * z3 ^ 2 := by
    simp only [S₀, x3, y3, z3, MvPolynomial.smul_eq_C_mul, map_neg, map_one, map_ofNat]
    ring
  rw [hS]
  simp only [map_add, evalL_mon]
  norm_num

private lemma not_sos_S₀ : ¬ IsSumOfSquares S₀ := by
  rintro ⟨m, g, hS⟩
  have hhom : ∀ i : Fin m, (g i).IsHomogeneous 3 :=
    homogeneous_of_sum_sq_eq (d := 3) hS₀_hom hS
  have hnn : 0 ≤ evalL S₀ := by
    rw [hS, map_sum]
    exact Finset.sum_nonneg (fun i _ => evalL_sq_nonneg (g i) (hhom i))
  rw [evalL_S₀] at hnn
  linarith

private lemma hφ_disc :
    MvPolynomial.aeval ![x3, 2 * (y3 - x3), z3] (a₀ * c₀ - b₀ ^ 2) = C (7744 : ℝ) * S₀ := by
  simp only [a₀, b₀, c₀, S₀, x3, y3, z3, map_add, map_sub, map_mul, map_pow, map_ofNat,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    MvPolynomial.smul_eq_C_mul]
  have h7744 : (C (7744 : ℝ) : MvPolynomial (Fin 3) ℝ) = 7744 := map_ofNat C 7744
  have hc1 : (C (7744 : ℝ) * C (144 / 121 : ℝ) : MvPolynomial (Fin 3) ℝ) = 9216 := by
    rw [← map_mul, show (7744 : ℝ) * (144 / 121) = 9216 by norm_num, map_ofNat]
  have hc2 : (C (7744 : ℝ) * C (75 / 44 : ℝ) : MvPolynomial (Fin 3) ℝ) = 13200 := by
    rw [← map_mul, show (7744 : ℝ) * (75 / 44) = 13200 by norm_num, map_ofNat]
  calc ((X 0 ^ 2 + (2 * (X 1 - X 0)) ^ 2) *
          (22385 * X 0 ^ 4 + 17908 * X 0 ^ 3 * (2 * (X 1 - X 0)) +
            7139 * X 0 ^ 2 * (2 * (X 1 - X 0)) ^ 2 -
            10032 * X 0 ^ 2 * X 2 ^ 2 + 1452 * X 0 * (2 * (X 1 - X 0)) ^ 3 +
            121 * (2 * (X 1 - X 0)) ^ 4 + 9216 * X 2 ^ 4) -
          (121 * X 0 ^ 3 - 22 * X 0 ^ 2 * (2 * (X 1 - X 0)) +
            96 * (2 * (X 1 - X 0)) * X 2 ^ 2) ^ 2 : MvPolynomial (Fin 3) ℝ)
      = 9216 * (X 0 ^ 2 * X 2 ^ 4) + 13200 * (X 0 ^ 4 * X 2 ^ 2) +
        7744 * (X 1 ^ 6 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2) := by ring
    _ = (C (7744 : ℝ) * C (144 / 121 : ℝ)) * (X 0 ^ 2 * X 2 ^ 4) +
        (C (7744 : ℝ) * C (75 / 44 : ℝ)) * (X 0 ^ 4 * X 2 ^ 2) +
        C (7744 : ℝ) * (X 1 ^ 6 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2) := by rw [hc1, hc2, h7744]
    _ = _ := by rw [h7744]; ring

private lemma not_sos_disc₀ : ¬ IsSumOfSquares (a₀ * c₀ - b₀ ^ 2) := by
  rintro ⟨m, g, hΔ⟩
  apply not_sos_S₀
  let φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.aeval ![x3, 2 * (y3 - x3), z3]
  have hφ : φ (a₀ * c₀ - b₀ ^ 2) = C (7744 : ℝ) * S₀ := hφ_disc
  refine ⟨m, fun i => C (1 / 88 : ℝ) * φ (g i), ?_⟩
  have hsum : ∑ i : Fin m, (C (1 / 88 : ℝ) * φ (g i)) ^ 2 =
      C (1 / 7744 : ℝ) * φ (a₀ * c₀ - b₀ ^ 2) := by
    rw [hΔ, map_sum]
    simp_rw [map_pow, mul_pow, ← Finset.mul_sum]
    congr 1
    rw [← map_pow]
    norm_num
  rw [hsum, hφ, ← mul_assoc, ← map_mul]
  norm_num

/- ### 4. Rank-2 Reduction Theorem (`a = x² + y²` forces `a·f` SOS → `a·c - b²` SOS) -/

private lemma finSuccEquiv_embed3 (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.finSuccEquiv ℝ 3 (embed3 P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have h1 : embed3 (C r) = C r := MvPolynomial.rename_C Fin.succ r
    rw [h1]
    simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using
      (MvPolynomial.finSuccEquiv ℝ 3).commutes r
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [embed3, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ]

private lemma hom2_decomp (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous 2) :
    p =
      C (c3 2 0 0 p) * x3 ^ 2 + C (c3 1 1 0 p) * x3 * y3 + C (c3 0 2 0 p) * y3 ^ 2 +
      C (c3 1 0 1 p) * x3 * z3 + C (c3 0 1 1 p) * y3 * z3 + C (c3 0 0 2 p) * z3 ^ 2 := by
  let S : Finset (Fin 3 →₀ ℕ) :=
    {idx3 2 0 0, idx3 1 1 0, idx3 0 2 0, idx3 1 0 1, idx3 0 1 1, idx3 0 0 2}
  have hsub : p.support ⊆ S := by
    intro d hd
    have hdeg : d 0 + d 1 + d 2 = 2 := by
      rw [← weight_one_fin3]
      exact hp (MvPolynomial.mem_support_iff.1 hd)
    have hcases :
        (d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 0) ∨
        (d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 0) ∨ (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 1) ∨
        (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 2) := by omega
    rw [finsupp_eq_idx3 d]
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [S, h0, h1, h2]
  conv_lhs => rw [p.as_sum]
  rw [Finset.sum_subset hsub (fun d _ hd => by
    rw [MvPolynomial.notMem_support_iff.1 hd, map_zero])]
  dsimp only [S]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_insert (by simp [idx3_eq_iff])]
  rw [Finset.sum_singleton]
  simp only [monomial_eq_x3_y3_z3, c3, MvPolynomial.lcoeff_apply]
  ring

private lemma dvd_of_sq_dvd_x2_add_y2 (Y : MvPolynomial (Fin 3) ℝ)
    (h : (x3 ^ 2 + y3 ^ 2) ∣ Y ^ 2) : (x3 ^ 2 + y3 ^ 2) ∣ Y := by
  let e := MvPolynomial.finSuccEquiv ℝ 2
  let M : Polynomial (MvPolynomial (Fin 2) ℝ) := Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 ^ 2)
  have hM_monic : M.Monic := by
    have hdeg : (Polynomial.C (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ)).degree <
        (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ)).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.2 (by omega))
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg
  have hMeq : e (x3 ^ 2 + y3 ^ 2) = M := by
    simp only [e, M, x3, y3, map_add, map_pow, MvPolynomial.finSuccEquiv_X_zero]
    have h1 : MvPolynomial.finSuccEquiv ℝ 2 (MvPolynomial.X (Fin.succ (0 : Fin 2))) =
        Polynomial.C (MvPolynomial.X (0 : Fin 2)) :=
      MvPolynomial.finSuccEquiv_X_succ
    change Polynomial.X ^ 2 + (MvPolynomial.finSuccEquiv ℝ 2 (MvPolynomial.X (Fin.succ (0 : Fin 2)))) ^ 2 = _
    rw [h1, ← map_pow]
  have hdvd : M ∣ (e Y) ^ 2 := by
    rcases h with ⟨Q, hQ⟩
    refine ⟨e Q, ?_⟩
    rw [← hMeq, ← map_mul, ← map_pow, hQ]
  let R := e Y %ₘ M
  let Q := e Y /ₘ M
  have hdiv : R + M * Q = e Y := Polynomial.modByMonic_add_div (e Y) M
  have hR_deg : R.degree < M.degree := Polynomial.degree_modByMonic_lt (e Y) hM_monic
  have hM_natdeg : M.natDegree = 2 := by
    have hdeg : (Polynomial.C (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ)).natDegree <
        (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℝ)).natDegree := by
      simp
    simpa [M] using Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg
  have hMd : M.degree = (2 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hM_monic.ne_zero, hM_natdeg]
  have hR_deg_lt2 : R.degree < (2 : ℕ) := by rwa [hMd] at hR_deg
  have hR_eq : R = Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · have hle2 : ((2 : ℕ) : WithBot ℕ) ≤ ((k + 2 : ℕ) : WithBot ℕ) :=
        WithBot.coe_le_coe.2 (Nat.le_add_left 2 k)
      have hk : R.degree < ((k + 2 : ℕ) : WithBot ℕ) := lt_of_lt_of_le hR_deg_lt2 hle2
      rw [Polynomial.coeff_eq_zero_of_degree_lt hk]
      simp
  set r0 := R.coeff 0
  set r1 := R.coeff 1
  have hR2_dvd : M ∣ R ^ 2 := by
    have hsub : R ^ 2 = (e Y) ^ 2 - M * (2 * R * Q + M * Q ^ 2) := by
      rw [← hdiv]; ring
    rw [hsub]
    exact dvd_sub hdvd (dvd_mul_right M _)
  let rem2 : Polynomial (MvPolynomial (Fin 2) ℝ) :=
    Polynomial.C (2 * r0 * r1) * Polynomial.X + Polynomial.C (r0 ^ 2 - MvPolynomial.X 0 ^ 2 * r1 ^ 2)
  have hrem2_dvd : M ∣ rem2 := by
    have hid : rem2 = R ^ 2 - Polynomial.C (r1 ^ 2) * M := by
      rw [hR_eq]
      simp only [rem2, M, map_mul, map_sub, map_pow, map_ofNat]
      ring
    rw [hid]
    exact dvd_sub hR2_dvd (dvd_mul_left M _)
  have hrem2_zero : rem2 = 0 := by
    by_contra hne
    have hle : M.degree ≤ rem2.degree := Polynomial.degree_le_of_dvd hrem2_dvd hne
    have hlt : rem2.degree < ((2 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have h1 : (Polynomial.C (2 * r0 * r1)).degree ≤ ((0 : ℕ) : WithBot ℕ) := Polynomial.degree_C_le
        have h2 : (Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℝ)).degree = ((1 : ℕ) : WithBot ℕ) :=
          Polynomial.degree_X
        rw [h2]
        have hlt12 : ((0 : ℕ) : WithBot ℕ) + ((1 : ℕ) : WithBot ℕ) < ((2 : ℕ) : WithBot ℕ) := by
          change ((0 + 1 : ℕ) : WithBot ℕ) < ((2 : ℕ) : WithBot ℕ)
          exact WithBot.coe_lt_coe.2 (by norm_num)
        exact lt_of_le_of_lt (add_le_add h1 le_rfl) hlt12
      · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.2 (by norm_num))
    rw [hMd] at hle
    exact not_lt_of_ge hle hlt
  have h1 : 2 * r0 * r1 = 0 := by
    have := congr_arg (fun f => f.coeff 1) hrem2_zero
    simp only [rem2, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Polynomial.coeff_zero] at this
    simpa using this
  have h0 : r0 ^ 2 - MvPolynomial.X 0 ^ 2 * r1 ^ 2 = 0 := by
    have := congr_arg (fun f => f.coeff 0) hrem2_zero
    simp only [rem2, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Polynomial.coeff_zero] at this
    simpa using this
  have hr0_r1 : r0 = 0 ∧ r1 = 0 := by
    have hmul : r0 * r1 = 0 := by
      have h2 : (2 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        intro h20
        have := congr_arg (MvPolynomial.eval (0 : Fin 2 → ℝ)) h20
        simp only [map_ofNat, map_zero] at this
        norm_num at this
      exact (mul_eq_zero.1 (by rwa [mul_assoc] at h1)).resolve_left h2
    rcases mul_eq_zero.1 hmul with hr0 | hr1
    · refine ⟨hr0, ?_⟩
      rw [hr0, zero_pow (by omega), zero_sub, neg_eq_zero] at h0
      have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ≠ 0 := MvPolynomial.X_ne_zero 0
      rcases mul_eq_zero.1 h0 with hxa | hrb
      · exact absurd (sq_eq_zero_iff.1 hxa) hx0
      · exact sq_eq_zero_iff.1 hrb
    · refine ⟨?_, hr1⟩
      rw [hr1, zero_pow (by omega), mul_zero, sub_zero] at h0
      exact sq_eq_zero_iff.1 h0
  have hR0 : R = 0 := by rw [hR_eq, hr0_r1.1, hr0_r1.2]; simp
  rw [hR0, zero_add] at hdiv
  refine ⟨e.symm Q, ?_⟩
  apply e.injective
  rw [map_mul, hMeq, AlgEquiv.apply_symm_apply, hdiv]

private lemma quad_coeff_2 {R : Type*} [CommRing R] (u v w : R) :
    (Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v * Polynomial.X + Polynomial.C w).coeff 2 = u := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  simp

private lemma quad_coeff_1 {R : Type*} [CommRing R] (u v w : R) :
    (Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v * Polynomial.X + Polynomial.C w).coeff 1 = v := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  simp

private lemma quad_coeff_0 {R : Type*} [CommRing R] (u v w : R) :
    (Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v * Polynomial.X + Polynomial.C w).coeff 0 = w := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  simp

private lemma rank2_algebra_comb {R : Type*} [CommRing R]
    (r1 r2 Q1 Q2 Q3 W Z b : R)
    (hr12 : r1 ^ 2 + r2 ^ 2 = 1)
    (hb : r1 * Q1 + r2 * W = b)
    (hQ23 : Q2 ^ 2 + Q3 ^ 2 = W ^ 2 + Z ^ 2) :
    Q1 ^ 2 + Q2 ^ 2 + Q3 ^ 2 - b ^ 2 = (r2 * Q1 - r1 * W) ^ 2 + Z ^ 2 := by
  rw [← hb, add_assoc, hQ23]
  linear_combination -(Q1 ^ 2 + W ^ 2) * hr12

/-- Rank-2 Reduction Theorem: for `a₀ = x² + y²` and any `b, c ∈ ℝ[x, y, z]`, if
`a₀ · (a₀ u² + 2 b u + c)` is a sum of squares in `ℝ[u, x, y, z]`, then the discriminant
`a₀ c - b²` is a sum of squares in `ℝ[x, y, z]`. -/
theorem rank2_reduction (b c : MvPolynomial (Fin 3) ℝ)
    (hsos : IsSumOfSquares
      (embed3 a₀ * (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
        2 * embed3 b * MvPolynomial.X 0 + embed3 c))) :
    IsSumOfSquares (a₀ * c - b ^ 2) := by
  rcases hsos with ⟨m, g, hg⟩
  let G : Fin m → Polynomial (MvPolynomial (Fin 3) ℝ) :=
    fun i => MvPolynomial.finSuccEquiv ℝ 3 (g i)
  have hG : Polynomial.C (a₀ ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * a₀ * b) * Polynomial.X + Polynomial.C (a₀ * c) =
      ∑ i : Fin m, (G i) ^ 2 := by
    have h1 := congr_arg (MvPolynomial.finSuccEquiv ℝ 3) hg
    simp only [map_add, map_mul, map_pow, map_ofNat, map_sum,
      finSuccEquiv_embed3, MvPolynomial.finSuccEquiv_X_zero] at h1
    convert h1 using 1
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have hdegG : ∀ D : ℕ, (∀ i : Fin m, ∀ k > D, (G i).coeff k = 0) →
      ∀ k ≥ 2, ∀ i : Fin m, (G i).coeff k = 0 := by
    intro D
    induction D with
    | zero => intro hD k hk i; exact hD i k (by omega)
    | succ D ih =>
      intro hD
      by_cases hle : D + 1 < 2
      · intro k hk i; exact hD i k (by omega)
      · have htop : ∀ i : Fin m, (G i).coeff (D + 1) = 0 := by
          have hcoeff := congr_arg (fun f => f.coeff (2 * (D + 1))) hG
          rw [Polynomial.finsetSum_coeff] at hcoeff
          have hLHS : (Polynomial.C (a₀ ^ 2) * Polynomial.X ^ 2 +
              Polynomial.C (2 * a₀ * b) * Polynomial.X + Polynomial.C (a₀ * c)).coeff (2 * (D + 1)) = 0 := by
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_C]
            have h1 : 2 * (D + 1) ≠ 2 := by omega
            have h2 : 2 * (D + 1) ≠ 1 := by omega
            have h3 : 2 * (D + 1) ≠ 0 := by omega
            simp [h1, h2, h3]
          rw [hLHS] at hcoeff
          have hterm : ∀ i : Fin m, ((G i) ^ 2).coeff (2 * (D + 1)) = ((G i).coeff (D + 1)) ^ 2 :=
            fun i => poly_sq_coeff_of_hi (G i) (D + 1) (hD i)
          simp_rw [hterm] at hcoeff
          exact eq_zero_of_sum_sq_eq_zero hcoeff.symm
        apply ih
        intro i k hk
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt'
        · exact htop i
        · exact hD i k hgt'
  have hG_hi : ∀ k ≥ 2, ∀ i : Fin m, (G i).coeff k = 0 := by
    apply hdegG (Finset.univ.sup fun i => (G i).natDegree)
    intro i k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (Finset.le_sup (f := fun j => (G j).natDegree) (Finset.mem_univ i)) hk
  let p : Fin m → MvPolynomial (Fin 3) ℝ := fun i => (G i).coeff 1
  let q : Fin m → MvPolynomial (Fin 3) ℝ := fun i => (G i).coeff 0
  have hG_lin : ∀ i : Fin m, G i = Polynomial.C (p i) * Polynomial.X + Polynomial.C (q i) := by
    intro i
    ext k
    rcases k with _ | _ | k
    · simp [q]
    · simp [p]
    · rw [hG_hi (k + 2) (by omega) i]; simp
  have hG_sq : ∀ i : Fin m, (G i) ^ 2 =
      Polynomial.C ((p i) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (p i * q i)) * Polynomial.X + Polynomial.C ((q i) ^ 2) := by
    intro i
    rw [hG_lin i]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have hp2 : ∑ i : Fin m, (p i) ^ 2 = a₀ ^ 2 := by
    have h := congr_arg (fun f => f.coeff 2) hG
    rw [quad_coeff_2, Polynomial.finsetSum_coeff] at h
    simp_rw [hG_sq, quad_coeff_2] at h
    exact h.symm
  have hpq : ∑ i : Fin m, p i * q i = a₀ * b := by
    have h := congr_arg (fun f => f.coeff 1) hG
    rw [quad_coeff_1, Polynomial.finsetSum_coeff] at h
    simp_rw [hG_sq, quad_coeff_1] at h
    have h2 : 2 * ∑ i : Fin m, p i * q i = 2 * (a₀ * b) := by
      rw [Finset.mul_sum, ← h]; ring
    have h2ne : (2 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
      intro h20
      have := congr_arg (MvPolynomial.eval (0 : Fin 3 → ℝ)) h20
      simp only [map_ofNat, map_zero] at this
      norm_num at this
    exact mul_left_cancel₀ h2ne h2
  have hq2 : ∑ i : Fin m, (q i) ^ 2 = a₀ * c := by
    have h := congr_arg (fun f => f.coeff 0) hG
    rw [quad_coeff_0, Polynomial.finsetSum_coeff] at h
    simp_rw [hG_sq, quad_coeff_0] at h
    exact h.symm
  have hp_hom : ∀ i : Fin m, (p i).IsHomogeneous 2 :=
    homogeneous_of_sum_sq_eq (d := 2) (ha₀.pow 2) hp2.symm
  let c200 : Fin m → ℝ := fun i => c3 2 0 0 (p i)
  let c110 : Fin m → ℝ := fun i => c3 1 1 0 (p i)
  let c020 : Fin m → ℝ := fun i => c3 0 2 0 (p i)
  let c101 : Fin m → ℝ := fun i => c3 1 0 1 (p i)
  let c011 : Fin m → ℝ := fun i => c3 0 1 1 (p i)
  let c002 : Fin m → ℝ := fun i => c3 0 0 2 (p i)
  have hc002 : ∀ i : Fin m, c002 i = 0 := by
    have hev := congr_arg (MvPolynomial.eval ![0, 0, 1]) hp2
    have hLHS : MvPolynomial.eval ![0, 0, 1] (∑ i : Fin m, (p i) ^ 2) = ∑ i : Fin m, (c002 i) ^ 2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_pow, hom2_decomp (p i) (hp_hom i)]
      simp [c002, x3, y3, z3]
    have hRHS : MvPolynomial.eval ![0, 0, 1] (a₀ ^ 2) = 0 := by simp [a₀]
    rw [hLHS, hRHS] at hev
    intro i
    have hle := Finset.single_le_sum (f := fun j => (c002 j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 (by linarith [sq_nonneg (c002 i)])
  have hc101 : ∀ i : Fin m, c101 i = 0 := by
    have hev1 := congr_arg (MvPolynomial.eval ![1, 0, 1]) hp2
    have hev2 := congr_arg (MvPolynomial.eval ![1, 0, -1]) hp2
    have hev0 := congr_arg (MvPolynomial.eval ![1, 0, 0]) hp2
    have h1 : ∑ i : Fin m, (c200 i + c101 i) ^ 2 = 1 := by
      have : MvPolynomial.eval ![1, 0, 1] (∑ i : Fin m, (p i) ^ 2) = ∑ i : Fin m, (c200 i + c101 i) ^ 2 := by
        rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_pow, hom2_decomp (p i) (hp_hom i)]
        have h02 : c3 0 0 2 (p i) = 0 := hc002 i
        simp [c200, c101, h02, x3, y3, z3]
      rw [this] at hev1; simpa [a₀, x3, y3] using hev1
    have h2 : ∑ i : Fin m, (c200 i - c101 i) ^ 2 = 1 := by
      have : MvPolynomial.eval ![1, 0, -1] (∑ i : Fin m, (p i) ^ 2) = ∑ i : Fin m, (c200 i - c101 i) ^ 2 := by
        rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_pow, hom2_decomp (p i) (hp_hom i)]
        have h02 : c3 0 0 2 (p i) = 0 := hc002 i
        simp [c200, c101, h02, x3, y3, z3]; ring
      rw [this] at hev2; simpa [a₀, x3, y3] using hev2
    have h0 : ∑ i : Fin m, (c200 i) ^ 2 = 1 := by
      have : MvPolynomial.eval ![1, 0, 0] (∑ i : Fin m, (p i) ^ 2) = ∑ i : Fin m, (c200 i) ^ 2 := by
        rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_pow, hom2_decomp (p i) (hp_hom i)]; simp [c200, x3, y3, z3]
      rw [this] at hev0; simpa [a₀, x3, y3] using hev0
    have hsum : ∑ i : Fin m, (c101 i) ^ 2 = 0 := by
      have hcomb : ∑ i : Fin m, ((c200 i + c101 i) ^ 2 + (c200 i - c101 i) ^ 2 - 2 * (c200 i) ^ 2) =
          2 * ∑ i : Fin m, (c101 i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h0] at hcomb
      linarith
    intro i
    have hle := Finset.single_le_sum (f := fun j => (c101 j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 (by linarith [sq_nonneg (c101 i)])
  have hc011 : ∀ i : Fin m, c011 i = 0 := by
    have hev1 := congr_arg (MvPolynomial.eval ![0, 1, 1]) hp2
    have hev2 := congr_arg (MvPolynomial.eval ![0, 1, -1]) hp2
    have hev0 := congr_arg (MvPolynomial.eval ![0, 1, 0]) hp2
    have h1 : ∑ i : Fin m, (c020 i + c011 i) ^ 2 = 1 := by
      have : MvPolynomial.eval ![0, 1, 1] (∑ i : Fin m, (p i) ^ 2) = ∑ i : Fin m, (c020 i + c011 i) ^ 2 := by
        rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_pow, hom2_decomp (p i) (hp_hom i)]
        have h02 : c3 0 0 2 (p i) = 0 := hc002 i
        simp [c020, c011, h02, x3, y3, z3]
      rw [this] at hev1; simpa [a₀, x3, y3] using hev1
    have h2 : ∑ i : Fin m, (c020 i - c011 i) ^ 2 = 1 := by
      have : MvPolynomial.eval ![0, 1, -1] (∑ i : Fin m, (p i) ^ 2) = ∑ i : Fin m, (c020 i - c011 i) ^ 2 := by
        rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_pow, hom2_decomp (p i) (hp_hom i)]
        have h02 : c3 0 0 2 (p i) = 0 := hc002 i
        simp [c020, c011, h02, x3, y3, z3]; ring
      rw [this] at hev2; simpa [a₀, x3, y3] using hev2
    have h0 : ∑ i : Fin m, (c020 i) ^ 2 = 1 := by
      have : MvPolynomial.eval ![0, 1, 0] (∑ i : Fin m, (p i) ^ 2) = ∑ i : Fin m, (c020 i) ^ 2 := by
        rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_pow, hom2_decomp (p i) (hp_hom i)]; simp [c020, x3, y3, z3]
      rw [this] at hev0; simpa [a₀, x3, y3] using hev0
    have hsum : ∑ i : Fin m, (c011 i) ^ 2 = 0 := by
      have hcomb : ∑ i : Fin m, ((c020 i + c011 i) ^ 2 + (c020 i - c011 i) ^ 2 - 2 * (c020 i) ^ 2) =
          2 * ∑ i : Fin m, (c011 i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h0] at hcomb
      linarith
    intro i
    have hle := Finset.single_le_sum (f := fun j => (c011 j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 (by linarith [sq_nonneg (c011 i)])
  let α : Fin m → ℝ := fun i => (c200 i + c020 i) / 2
  let β : Fin m → ℝ := fun i => (c200 i - c020 i) / 2
  let γ : Fin m → ℝ := fun i => c110 i / 2
  have hp_eq : ∀ i : Fin m,
      p i = C (α i) * (x3 ^ 2 + y3 ^ 2) + C (β i) * (x3 ^ 2 - y3 ^ 2) + C (γ i) * (2 * x3 * y3) := by
    intro i
    rw [hom2_decomp (p i) (hp_hom i)]
    have hz1 : c101 i = 0 := hc101 i
    have hz2 : c011 i = 0 := hc011 i
    have hz3 : c002 i = 0 := hc002 i
    change C (c200 i) * x3 ^ 2 + C (c110 i) * x3 * y3 + C (c020 i) * y3 ^ 2 +
      C (c101 i) * x3 * z3 + C (c011 i) * y3 * z3 + C (c002 i) * z3 ^ 2 = _
    rw [hz1, hz2, hz3, map_zero]
    have ha' : (C (α i) + C (β i) : MvPolynomial (Fin 3) ℝ) = C (c200 i) := by
      rw [← map_add]; congr 1; simp [α, β]; ring
    have hb' : (C (α i) - C (β i) : MvPolynomial (Fin 3) ℝ) = C (c020 i) := by
      rw [← map_sub]; congr 1; simp [α, β]; ring
    have hc' : (2 * C (γ i) : MvPolynomial (Fin 3) ℝ) = C (c110 i) := by
      rw [← map_ofNat C 2, ← map_mul]; congr 1; simp [γ]; ring
    linear_combination -ha' * x3 ^ 2 - hb' * y3 ^ 2 - hc' * (x3 * y3)
  have heval_pt : ∀ (u v : ℝ),
      ∑ i : Fin m, (α i * (u ^ 2 + v ^ 2) + β i * (u ^ 2 - v ^ 2) + γ i * (2 * u * v)) ^ 2 =
        (u ^ 2 + v ^ 2) ^ 2 := by
    intro u v
    have h := congr_arg (MvPolynomial.eval ![u, v, 0]) hp2
    have hL : MvPolynomial.eval ![u, v, 0] (∑ i : Fin m, (p i) ^ 2) =
        ∑ i : Fin m, (α i * (u ^ 2 + v ^ 2) + β i * (u ^ 2 - v ^ 2) + γ i * (2 * u * v)) ^ 2 := by
      rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_pow, hp_eq i]; simp [x3, y3]
    rw [hL] at h
    simpa [a₀, x3, y3] using h
  have e10 := heval_pt 1 0
  have e01 := heval_pt 0 1
  have e11 := heval_pt 1 1
  have e1m1 := heval_pt 1 (-1)
  have e21 := heval_pt 2 1
  have e2m1 := heval_pt 2 (-1)
  set sα := ∑ i : Fin m, (α i) ^ 2
  set sβ := ∑ i : Fin m, (β i) ^ 2
  set sγ := ∑ i : Fin m, (γ i) ^ 2
  set sαβ := ∑ i : Fin m, α i * β i
  set sαγ := ∑ i : Fin m, α i * γ i
  set sβγ := ∑ i : Fin m, β i * γ i
  have h10 : sα + sβ + 2 * sαβ = 1 := by
    have : ∑ i : Fin m, (α i * (1 ^ 2 + 0 ^ 2) + β i * (1 ^ 2 - 0 ^ 2) + γ i * (2 * 1 * 0)) ^ 2 =
        sα + sβ + 2 * sαβ := by
      simp only [sα, sβ, sαβ, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have h01 : sα + sβ - 2 * sαβ = 1 := by
    have : ∑ i : Fin m, (α i * (0 ^ 2 + 1 ^ 2) + β i * (0 ^ 2 - 1 ^ 2) + γ i * (2 * 0 * 1)) ^ 2 =
        sα + sβ - 2 * sαβ := by
      simp only [sα, sβ, sαβ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have h11 : 4 * sα + 4 * sγ + 8 * sαγ = 4 := by
    have : ∑ i : Fin m, (α i * (1 ^ 2 + 1 ^ 2) + β i * (1 ^ 2 - 1 ^ 2) + γ i * (2 * 1 * 1)) ^ 2 =
        4 * sα + 4 * sγ + 8 * sαγ := by
      simp only [sα, sγ, sαγ, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have h1m1 : 4 * sα + 4 * sγ - 8 * sαγ = 4 := by
    have : ∑ i : Fin m, (α i * (1 ^ 2 + (-1) ^ 2) + β i * (1 ^ 2 - (-1) ^ 2) + γ i * (2 * 1 * (-1))) ^ 2 =
        4 * sα + 4 * sγ - 8 * sαγ := by
      simp only [sα, sγ, sαγ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have h21 : 25 * sα + 9 * sβ + 16 * sγ + 30 * sαβ + 40 * sαγ + 24 * sβγ = 25 := by
    have : ∑ i : Fin m, (α i * (2 ^ 2 + 1 ^ 2) + β i * (2 ^ 2 - 1 ^ 2) + γ i * (2 * 2 * 1)) ^ 2 =
        25 * sα + 9 * sβ + 16 * sγ + 30 * sαβ + 40 * sαγ + 24 * sβγ := by
      simp only [sα, sβ, sγ, sαβ, sαγ, sβγ, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have h2m1 : 25 * sα + 9 * sβ + 16 * sγ + 30 * sαβ - 40 * sαγ - 24 * sβγ = 25 := by
    have : ∑ i : Fin m, (α i * (2 ^ 2 + (-1) ^ 2) + β i * (2 ^ 2 - (-1) ^ 2) + γ i * (2 * 2 * (-1))) ^ 2 =
        25 * sα + 9 * sβ + 16 * sγ + 30 * sαβ - 40 * sαγ - 24 * sβγ := by
      simp only [sα, sβ, sγ, sαβ, sαγ, sβγ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hsαβ : sαβ = 0 := by linarith
  have hsαγ : sαγ = 0 := by linarith
  have hsβγ : sβγ = 0 := by linarith
  have hsαβ_sum : sα + sβ = 1 := by linarith
  have hsβγ_eq : sβ = sγ := by linarith
  have ha0_ne : a₀ ≠ 0 := by
    intro h0; have := congr_arg (MvPolynomial.eval ![1, 0, 0]) h0; simp [a₀] at this
  by_cases hsβ0 : sβ = 0
  · have hβ0 : ∀ i : Fin m, β i = 0 := fun i => by
      have hle := Finset.single_le_sum (f := fun j => (β j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 (by linarith [sq_nonneg (β i)])
    have hγ0 : ∀ i : Fin m, γ i = 0 := fun i => by
      have hle := Finset.single_le_sum (f := fun j => (γ j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 (by linarith [sq_nonneg (γ i)])
    have hsα1 : sα = 1 := by linarith
    have hαq : ∑ i : Fin m, C (α i) * q i = b := by
      apply mul_left_cancel₀ ha0_ne
      rw [← hpq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hp_eq i, hβ0 i, hγ0 i]; simp [a₀, x3, y3]; ring
    refine ⟨m, fun i => q i - C (α i) * b, ?_⟩
    have hexp : ∑ i : Fin m, (q i - C (α i) * b) ^ 2 =
        (∑ i : Fin m, (q i) ^ 2) - 2 * b * (∑ i : Fin m, C (α i) * q i) +
        C sα * b ^ 2 := by
      have h1 : (C sα : MvPolynomial (Fin 3) ℝ) = ∑ i : Fin m, (C (α i)) ^ 2 := by
        simp [sα, map_sum, map_pow]
      rw [h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hexp, hq2, hαq, hsα1, map_one]; ring
  · have hsβ_pos : 0 < sβ := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hsβ0)
    have hsα_nn : 0 ≤ sα := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set r2 := Real.sqrt sβ
    set r1 := Real.sqrt sα
    have hr2_pos : 0 < r2 := Real.sqrt_pos.2 hsβ_pos
    have hr2_ne : r2 ≠ 0 := ne_of_gt hr2_pos
    have hr2_sq : r2 ^ 2 = sβ := Real.sq_sqrt (le_of_lt hsβ_pos)
    have hr1_sq : r1 ^ 2 = sα := Real.sq_sqrt hsα_nn
    have hr12 : r1 ^ 2 + r2 ^ 2 = 1 := by linarith
    let αh : Fin m → ℝ := fun i => if sα = 0 then 0 else α i / r1
    let βh : Fin m → ℝ := fun i => β i / r2
    let γh : Fin m → ℝ := fun i => γ i / r2
    have hα_rec : ∀ i : Fin m, α i = r1 * αh i := by
      intro i
      by_cases h0 : sα = 0
      · have hle := Finset.single_le_sum (f := fun j => (α j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hαi : α i = 0 := sq_eq_zero_iff.1 (by linarith [sq_nonneg (α i)])
        simp [αh, h0, hαi]
      · have hr1_ne : r1 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne hsα_nn (Ne.symm h0)))
        simp [αh, h0, mul_div_cancel₀ _ hr1_ne]
    have hβ_rec : ∀ i : Fin m, β i = r2 * βh i := fun i => (mul_div_cancel₀ _ hr2_ne).symm
    have hγ_rec : ∀ i : Fin m, γ i = r2 * γh i := fun i => (mul_div_cancel₀ _ hr2_ne).symm
    have hβh_norm : ∑ i : Fin m, (βh i) ^ 2 = 1 := by
      simp_rw [βh, div_pow, ← Finset.sum_div, hr2_sq]
      exact div_self (ne_of_gt hsβ_pos)
    have hγh_norm : ∑ i : Fin m, (γh i) ^ 2 = 1 := by
      simp_rw [γh, div_pow, ← Finset.sum_div, hr2_sq]
      change sγ / sβ = 1
      rw [← hsβγ_eq]
      exact div_self (ne_of_gt hsβ_pos)
    have hαhβh : ∑ i : Fin m, αh i * βh i = 0 := by
      by_cases h0 : sα = 0
      · simp [αh, h0]
      · simp only [αh, h0, ↓reduceIte, βh, div_mul_div_comm, ← Finset.sum_div]
        change sαβ / (r1 * r2) = 0
        rw [hsαβ, zero_div]
    have hαhγh : ∑ i : Fin m, αh i * γh i = 0 := by
      by_cases h0 : sα = 0
      · simp [αh, h0]
      · simp only [αh, h0, ↓reduceIte, γh, div_mul_div_comm, ← Finset.sum_div]
        change sαγ / (r1 * r2) = 0
        rw [hsαγ, zero_div]
    have hβhγh : ∑ i : Fin m, βh i * γh i = 0 := by
      simp only [βh, γh, div_mul_div_comm, ← Finset.sum_div]
      change sβγ / (r2 * r2) = 0
      rw [hsβγ, zero_div]
    let Q1 : MvPolynomial (Fin 3) ℝ := ∑ i : Fin m, C (αh i) * q i
    let Q2 : MvPolynomial (Fin 3) ℝ := ∑ i : Fin m, C (βh i) * q i
    let Q3 : MvPolynomial (Fin 3) ℝ := ∑ i : Fin m, C (γh i) * q i
    have hαh_Q1 : (∑ i : Fin m, (C (αh i)) ^ 2) * Q1 ^ 2 = Q1 ^ 2 := by
      by_cases h0 : sα = 0
      · have hQ1 : Q1 = 0 := by simp [Q1, αh, h0]
        rw [hQ1]; simp
      · have hnorm : ∑ i : Fin m, (αh i) ^ 2 = 1 := by
          simp only [αh, h0, ↓reduceIte, div_pow, ← Finset.sum_div, hr1_sq]
          exact div_self h0
        have hC : ∑ i : Fin m, (C (αh i) : MvPolynomial (Fin 3) ℝ) ^ 2 = 1 := by
          rw [← map_one C, ← hnorm, map_sum]; simp [map_pow]
        rw [hC, one_mul]
    have hproj : ∑ i : Fin m, (q i - C (αh i) * Q1 - C (βh i) * Q2 - C (γh i) * Q3) ^ 2 =
        a₀ * c - (Q1 ^ 2 + Q2 ^ 2 + Q3 ^ 2) := by
      have hβC : ∑ i : Fin m, (C (βh i) : MvPolynomial (Fin 3) ℝ) ^ 2 = 1 := by
        rw [← map_one C, ← hβh_norm, map_sum]; simp [map_pow]
      have hγC : ∑ i : Fin m, (C (γh i) : MvPolynomial (Fin 3) ℝ) ^ 2 = 1 := by
        rw [← map_one C, ← hγh_norm, map_sum]; simp [map_pow]
      have hαβC : ∑ i : Fin m, (C (αh i) * C (βh i) : MvPolynomial (Fin 3) ℝ) = 0 := by
        rw [← map_zero C, ← hαhβh, map_sum]; simp [map_mul]
      have hαγC : ∑ i : Fin m, (C (αh i) * C (γh i) : MvPolynomial (Fin 3) ℝ) = 0 := by
        rw [← map_zero C, ← hαhγh, map_sum]; simp [map_mul]
      have hβγC : ∑ i : Fin m, (C (βh i) * C (γh i) : MvPolynomial (Fin 3) ℝ) = 0 := by
        rw [← map_zero C, ← hβhγh, map_sum]; simp [map_mul]
      have hexp : ∑ i : Fin m, (q i - C (αh i) * Q1 - C (βh i) * Q2 - C (γh i) * Q3) ^ 2 =
          (∑ i : Fin m, (q i) ^ 2)
          - 2 * Q1 * (∑ i : Fin m, C (αh i) * q i)
          - 2 * Q2 * (∑ i : Fin m, C (βh i) * q i)
          - 2 * Q3 * (∑ i : Fin m, C (γh i) * q i)
          + (∑ i : Fin m, (C (αh i)) ^ 2) * Q1 ^ 2
          + (∑ i : Fin m, (C (βh i)) ^ 2) * Q2 ^ 2
          + (∑ i : Fin m, (C (γh i)) ^ 2) * Q3 ^ 2
          + 2 * Q1 * Q2 * (∑ i : Fin m, C (αh i) * C (βh i))
          + 2 * Q1 * Q3 * (∑ i : Fin m, C (αh i) * C (γh i))
          + 2 * Q2 * Q3 * (∑ i : Fin m, C (βh i) * C (γh i)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hexp, hq2, hαh_Q1, hβC, hγC, hαβC, hαγC, hβγC]
      change a₀ * c - 2 * Q1 * Q1 - 2 * Q2 * Q2 - 2 * Q3 * Q3 + Q1 ^ 2 + 1 * Q2 ^ 2 + 1 * Q3 ^ 2 +
        2 * Q1 * Q2 * 0 + 2 * Q1 * Q3 * 0 + 2 * Q2 * Q3 * 0 = _
      ring
    set X_poly := (x3 ^ 2 - y3 ^ 2) * Q2 + 2 * x3 * y3 * Q3
    set Y_poly := (x3 ^ 2 - y3 ^ 2) * Q3 - 2 * x3 * y3 * Q2
    have hpq_Q : C r1 * a₀ * Q1 + C r2 * X_poly = a₀ * b := by
      rw [← hpq]
      have h1 : ∑ i : Fin m, p i * q i =
          C r1 * a₀ * Q1 +
          C r2 * (x3 ^ 2 - y3 ^ 2) * Q2 +
          C r2 * (2 * x3 * y3) * Q3 := by
        simp only [Q1, Q2, Q3, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hp_eq i, hα_rec i, hβ_rec i, hγ_rec i]
        simp only [a₀, x3, y3, map_mul]
        ring
      rw [h1]
      simp only [X_poly]
      ring
    set W : MvPolynomial (Fin 3) ℝ := C (1 / r2) * (b - C r1 * Q1)
    have hX_eq : X_poly = a₀ * W := by
      have hr2C : C r2 * C (1 / r2) = (1 : MvPolynomial (Fin 3) ℝ) := by
        rw [← map_mul, mul_one_div_cancel hr2_ne, map_one]
      have h1 : C r2 * X_poly = C r2 * (a₀ * W) := by
        have hW : C r2 * W = b - C r1 * Q1 := by
          simp only [W, ← mul_assoc, hr2C, one_mul]
        calc C r2 * X_poly = a₀ * b - C r1 * a₀ * Q1 := by linear_combination hpq_Q
          _ = a₀ * (b - C r1 * Q1) := by ring
          _ = a₀ * (C r2 * W) := by rw [hW]
          _ = C r2 * (a₀ * W) := by ring
      have hr2C_ne : (C r2 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
        intro h0
        have := congr_arg (MvPolynomial.eval (0 : Fin 3 → ℝ)) h0
        simp at this
        exact hr2_ne this
      exact mul_left_cancel₀ hr2C_ne h1
    have hb_eq : C r1 * Q1 + C r2 * W = b := by
      have hr2C : C r2 * C (1 / r2) = (1 : MvPolynomial (Fin 3) ℝ) := by
        rw [← map_mul, mul_one_div_cancel hr2_ne, map_one]
      simp only [W, ← mul_assoc, hr2C, one_mul]; ring
    have hXY : X_poly ^ 2 + Y_poly ^ 2 = a₀ ^ 2 * (Q2 ^ 2 + Q3 ^ 2) := by
      simp only [X_poly, Y_poly, a₀, x3, y3]; ring
    have hY2_dvd : (x3 ^ 2 + y3 ^ 2) ∣ Y_poly ^ 2 := by
      refine ⟨a₀ * (Q2 ^ 2 + Q3 ^ 2 - W ^ 2), ?_⟩
      change Y_poly ^ 2 = a₀ * (a₀ * (Q2 ^ 2 + Q3 ^ 2 - W ^ 2))
      rw [hX_eq] at hXY
      linear_combination hXY
    obtain ⟨Z, hZ⟩ := dvd_of_sq_dvd_x2_add_y2 Y_poly hY2_dvd
    have hQ23 : Q2 ^ 2 + Q3 ^ 2 = W ^ 2 + Z ^ 2 := by
      have ha2_ne : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha0_ne
      apply mul_left_cancel₀ ha2_ne
      have hZ' : Y_poly = a₀ * Z := hZ
      rw [hX_eq, hZ'] at hXY
      linear_combination -hXY
    have hr12C : (C r1 : MvPolynomial (Fin 3) ℝ) ^ 2 + (C r2) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hr12, map_one]
    have hcomb : Q1 ^ 2 + Q2 ^ 2 + Q3 ^ 2 - b ^ 2 = (C r2 * Q1 - C r1 * W) ^ 2 + Z ^ 2 :=
      rank2_algebra_comb (C r1) (C r2) Q1 Q2 Q3 W Z b hr12C hb_eq hQ23
    have hΔ_eq : a₀ * c - b ^ 2 =
        (∑ i : Fin m, (q i - C (αh i) * Q1 - C (βh i) * Q2 - C (γh i) * Q3) ^ 2) +
        (C r2 * Q1 - C r1 * W) ^ 2 + Z ^ 2 := by
      rw [hproj, add_assoc _ _ (Z ^ 2), ← hcomb]; ring
    rw [hΔ_eq]
    have h1 : IsSumOfSquares (∑ i : Fin m, (q i - C (αh i) * Q1 - C (βh i) * Q2 - C (γh i) * Q3) ^ 2) :=
      ⟨m, fun i => q i - C (αh i) * Q1 - C (βh i) * Q2 - C (γh i) * Q3, rfl⟩
    have h2 : IsSumOfSquares ((C r2 * Q1 - C r1 * W) ^ 2) := ⟨1, fun _ => C r2 * Q1 - C r1 * W, by simp⟩
    have h3 : IsSumOfSquares (Z ^ 2) := ⟨1, fun _ => Z, by simp⟩
    have hadd : ∀ {P Q : MvPolynomial (Fin 3) ℝ}, IsSumOfSquares P → IsSumOfSquares Q →
        IsSumOfSquares (P + Q) := by
      rintro P Q ⟨k1, f1, rfl⟩ ⟨k2, f2, rfl⟩
      refine ⟨k1 + k2, Fin.append f1 f2, ?_⟩
      rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
    exact hadd (hadd h1 h2) h3

/-- The explicit integer forms `(a₀, b₀, c₀)` are homogeneous of degrees `2, 3, 4`, and
`f₀ = a₀ u² + 2 b₀ u + c₀` is globally nonnegative on `ℝ⁴`. -/
theorem counterexample_homogeneous_and_nonneg :
    a₀.IsHomogeneous 2 ∧ b₀.IsHomogeneous 3 ∧ c₀.IsHomogeneous 4 ∧
    (∀ p : Fin 4 → ℝ,
      0 ≤ MvPolynomial.eval p
        (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
          2 * embed3 b₀ * MvPolynomial.X 0 + embed3 c₀)) :=
  ⟨ha₀, hb₀, hc₀, hnonneg₀⟩

/-- The ternary sextic discriminant `Δ₀ = a₀ c₀ - b₀²` is not a sum of squares in `ℝ[x, y, z]`. -/
theorem counterexample_disc_not_sos :
    ¬ IsSumOfSquares (a₀ * c₀ - b₀ ^ 2) :=
  not_sos_disc₀

/-- For `(a₀, b₀, c₀)`, the sextic `a₀ · f₀` is not a sum of squares in `ℝ[u, x, y, z]`. -/
theorem counterexample_af_not_sos :
    ¬ IsSumOfSquares
      (embed3 a₀ *
        (embed3 a₀ * MvPolynomial.X 0 ^ 2 +
          2 * embed3 b₀ * MvPolynomial.X 0 + embed3 c₀)) :=
  fun hsos => counterexample_disc_not_sos (rank2_reduction b₀ c₀ hsos)

/-- The Motzkin-type ternary sextic `S₀` is not a sum of squares in `ℝ[X, Y, Z]`. -/
theorem counterexample_S0_not_sos :
    ¬ IsSumOfSquares S₀ :=
  not_sos_S₀

/-- Change-of-variables identity between the discriminant `Δ₀ = a₀ c₀ - b₀²` and `S₀`:
`Δ₀(x, y, z) = 7744 · S₀(x, x + y / 2, z)` and equivalently
`7744 · S₀(X, Y, Z) = Δ₀(X, 2(Y - X), Z)` in `ℝ[x, y, z]`. -/
theorem counterexample_disc_change_of_vars :
    a₀ * c₀ - b₀ ^ 2 =
      7744 * MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 0 + (1 / 2 : ℝ) • MvPolynomial.X 1,
          MvPolynomial.X 2] S₀ ∧
    7744 * S₀ =
      MvPolynomial.aeval
        ![MvPolynomial.X 0, 2 * (MvPolynomial.X 1 - MvPolynomial.X 0),
          MvPolynomial.X 2] (a₀ * c₀ - b₀ ^ 2) := by
  let φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0, 2 * (MvPolynomial.X 1 - MvPolynomial.X 0), MvPolynomial.X 2]
  let ψ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 0 + (1 / 2 : ℝ) • MvPolynomial.X 1, MvPolynomial.X 2]
  have h2 : 7744 * S₀ = φ (a₀ * c₀ - b₀ ^ 2) := by
    have h : φ (a₀ * c₀ - b₀ ^ 2) = C (7744 : ℝ) * S₀ := hφ_disc
    rw [h, map_ofNat]
  have hψφ : ψ.comp φ = AlgHom.id ℝ (MvPolynomial (Fin 3) ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change (ψ.comp φ) (X 0) = X 0
      simp [ψ, φ]
    · change (ψ.comp φ) (X 1) = X 1
      simp [ψ, φ, MvPolynomial.smul_eq_C_mul]
      have h21 : (2 : MvPolynomial (Fin 3) ℝ) * C (2⁻¹ : ℝ) = 1 := by
        rw [← map_ofNat C 2, ← map_mul]
        norm_num
      linear_combination X 1 * h21
    · change (ψ.comp φ) (X 2) = X 2
      simp [ψ, φ]
  have h1 : a₀ * c₀ - b₀ ^ 2 = 7744 * ψ S₀ := by
    have hcomp := congr_arg (fun f => f (a₀ * c₀ - b₀ ^ 2)) hψφ
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hcomp
    rw [← hcomp, ← h2, map_mul, map_ofNat]
  exact ⟨h1, h2⟩

/-- Nonnegativity and exact zero locus of `S₀`: for every `p : Fin 3 → ℝ`,
`0 ≤ MvPolynomial.eval p S₀`, with equality if and only if `p 1 = 0 ∧ p 0 * p 2 = 0`. -/
theorem counterexample_S0_nonneg (p : Fin 3 → ℝ) :
    0 ≤ MvPolynomial.eval p S₀ ∧
      (MvPolynomial.eval p S₀ = 0 ↔ p 1 = 0 ∧ p 0 * p 2 = 0) := by
  set X := p 0
  set Y := p 1
  set Z := p 2
  have hev : MvPolynomial.eval p S₀ =
      (Z ^ 4 * X ^ 2 + Z ^ 2 * X ^ 4 + Y ^ 6 - 3 * X ^ 2 * Y ^ 2 * Z ^ 2) +
      (23 / 121 : ℝ) * (X ^ 2 * Z ^ 4) + (31 / 44 : ℝ) * (X ^ 4 * Z ^ 2) := by
    simp only [S₀, MvPolynomial.smul_eq_C_mul, map_add, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hM : 0 ≤ Z ^ 4 * X ^ 2 + Z ^ 2 * X ^ 4 + Y ^ 6 - 3 * X ^ 2 * Y ^ 2 * Z ^ 2 :=
    motzkin_nonneg X Y Z
  have he1 : 0 ≤ (23 / 121 : ℝ) * (X ^ 2 * Z ^ 4) := by positivity
  have he2 : 0 ≤ (31 / 44 : ℝ) * (X ^ 4 * Z ^ 2) := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h0
    have h1z : X ^ 2 * Z ^ 4 = 0 := by linarith
    have hxz : X * Z = 0 := by
      rcases mul_eq_zero.mp h1z with hx2 | hz4
      · rw [sq_eq_zero_iff.mp hx2, zero_mul]
      · have hz2 : Z ^ 2 = 0 := sq_eq_zero_iff.mp (show (Z ^ 2) ^ 2 = 0 by linear_combination hz4)
        rw [sq_eq_zero_iff.mp hz2, mul_zero]
    have hY6 : Y ^ 6 = 0 := by
      have hfactor :
          (Z ^ 4 * X ^ 2 + Z ^ 2 * X ^ 4 + Y ^ 6 - 3 * X ^ 2 * Y ^ 2 * Z ^ 2) +
          (23 / 121 : ℝ) * (X ^ 2 * Z ^ 4) + (31 / 44 : ℝ) * (X ^ 4 * Z ^ 2) =
          Y ^ 6 + ((144 / 121 : ℝ) * Z ^ 2 + (75 / 44 : ℝ) * X ^ 2 - 3 * Y ^ 2) * (X * Z) ^ 2 := by
        ring
      rw [hev, hfactor, hxz] at h0
      linarith
    have hY3 : Y ^ 3 = 0 := sq_eq_zero_iff.mp (show (Y ^ 3) ^ 2 = 0 by linear_combination hY6)
    have hY : Y = 0 := by
      rcases mul_eq_zero.mp (show Y * Y ^ 2 = 0 by linear_combination hY3) with hY | hY2
      · exact hY
      · exact sq_eq_zero_iff.mp hY2
    exact ⟨hY, hxz⟩
  · rintro ⟨hY, hxz⟩
    rw [hev, hY]
    have hfactor :
        (Z ^ 4 * X ^ 2 + Z ^ 2 * X ^ 4 + (0 : ℝ) ^ 6 - 3 * X ^ 2 * 0 ^ 2 * Z ^ 2) +
        (23 / 121 : ℝ) * (X ^ 2 * Z ^ 4) + (31 / 44 : ℝ) * (X ^ 4 * Z ^ 2) =
        ((144 / 121 : ℝ) * Z ^ 2 + (75 / 44 : ℝ) * X ^ 2) * (X * Z) ^ 2 := by
      ring
    rw [hfactor, hxz]
    ring

end Helpers

/-- Pasechnik's `q = a` conjecture (arXiv:1511.03473v4, Abstract and Section 1) is false:
there exist homogeneous real ternary forms `a, b, c` of degrees `2, 3, 4` such that
`f(u, x, y, z) = a u² + 2 b u + c` is globally nonnegative on `ℝ⁴`, yet `a · f` is not
a sum of squares in `ℝ[u, x, y, z]`. -/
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
  intro hconj
  exact counterexample_af_not_sos (hconj a₀ b₀ c₀ ha₀ hb₀ hc₀ hnonneg₀)

end QuaternaryQuarticSos
