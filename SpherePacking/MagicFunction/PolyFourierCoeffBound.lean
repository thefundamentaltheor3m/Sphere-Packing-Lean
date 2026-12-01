/-
Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
module

public import SpherePacking.MagicFunction.a.Phi

import Mathlib.Topology.Algebra.InfiniteSum.Field
import SpherePacking.ForMathlib.SpecificLimits
import SpherePacking.ForMathlib.tprod
import SpherePacking.ModularForms.Delta
import SpherePacking.ModularForms.E2

/-!
# Bounding a Fourier Expansion Divided by the Discriminant

This file bounds the quotient by the discriminant of a function whose exponentially weighted
Fourier coefficients are summable. Polynomial growth of the coefficients suffices for
summability, yielding Lemma 7.4 of the blueprint.
-/

@[expose] public section

open Filter Complex Real Asymptotics ArithmeticFunction
open scoped UpperHalfPlane ArithmeticFunction.sigma

namespace MagicFunction.PolyFourierCoeffBound

/-- The `i`-th term `coeff i * exp (π * I * i * x)` of a Fourier expansion in `exp (π * I * x)`. -/
noncomputable def fouterm (coeff : ℤ → ℂ) (x : ℂ) (i : ℤ) : ℂ :=
  coeff i * cexp (π * I * i * x)

variable (z : ℍ) (hz : 1 / 2 < z.im)
variable (c : ℤ → ℂ) (n₀ : ℤ) (hcn₀ : c n₀ ≠ 0)
variable (hcsum : Summable fun i : ℕ ↦ fouterm c z (i + n₀))
variable (hsum : Summable fun n : ℕ ↦ ‖c (n + n₀)‖ * rexp (-π * n / 2))
variable (k : ℕ) (hpoly : c =O[atTop] fun n ↦ (n ^ k : ℝ))
variable (f : ℍ → ℂ) (hf : ∀ x : ℍ, f x = ∑' n : ℕ, fouterm c x (n + n₀))
variable (hfz : HasSum (fun n : ℕ ↦ fouterm c z (n + n₀)) (f z))

/-- The constant in the bound `DivDiscBoundOfSummableFourierCoeff` on `‖f z / Δ z‖`. -/
noncomputable def DivDiscBound : ℝ :=
  (∑' n : ℕ, ‖c (n + n₀)‖ * rexp (-π * n / 2)) / ∏' n : ℕ+, (1 - rexp (-π * n)) ^ 24

include hpoly in
/-- Polynomial growth of `c` is preserved under shifting the index by `n₀`. -/
theorem hpoly' : (fun n : ℕ ↦ c (n + n₀)) =O[atTop] fun n : ℕ ↦ (n ^ k : ℝ) := by
  have h₁ : Tendsto (fun n : ℕ ↦ (n : ℤ) + n₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h₂ : (fun n : ℕ ↦ ((n + n₀ : ℤ) : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
    simpa using (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).add
      ((isLittleO_const_id_atTop (n₀ : ℝ)).isBigO.comp_tendsto tendsto_natCast_atTop_atTop)
  exact (hpoly.comp_tendsto h₁).trans (h₂.pow k)

section aux

private lemma one_sub_exp_le_norm (x : ℂ) : 1 - rexp x.re ≤ ‖1 - cexp x‖ := by
  simpa [Complex.norm_exp] using norm_sub_norm_le 1 (cexp x)

private lemma one_sub_exp_pos {r : ℝ} (hr : 0 < r) (n : ℕ+) : 0 < 1 - rexp (-r * n) := by
  simp [hr]

private lemma summable_log_one_sub_exp {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℕ+ ↦ Real.log (1 - rexp (-r * n)) := by
  have h : Summable fun n : ℕ+ ↦ rexp (-r * n) := Summable.subtype (f := fun n : ℕ ↦ rexp (-r * n))
    (by simpa [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hr)) _
  simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable h.neg

private lemma multipliable_one_sub_exp_pow {r : ℝ} (hr : 0 < r) :
    Multipliable fun n : ℕ+ ↦ (1 - rexp (-r * n)) ^ 24 :=
  (Real.multipliable_of_summable_log (one_sub_exp_pos hr) (summable_log_one_sub_exp hr)).pow 24

private lemma tprod_one_sub_exp_pow_pos {r : ℝ} (hr : 0 < r) :
    0 < ∏' n : ℕ+, (1 - rexp (-r * n)) ^ 24 := by
  rw [← Real.rexp_tsum_eq_tprod (fun n ↦ pow_pos (one_sub_exp_pos hr n) 24)]
  · exact exp_pos _
  · simpa using (summable_log_one_sub_exp hr).mul_left 24

include hpoly in
private lemma summable_norm_mul_exp : Summable fun n : ℕ ↦ ‖c (n + n₀)‖ * rexp (-π * n / 2) := by
  have hr : ‖(rexp (-π / 2) : ℂ)‖ < 1 := by simpa [Complex.norm_exp, neg_div] using pi_pos
  refine (summable_real_norm_mul_geometric_of_norm_lt_one hr
    (u := fun n : ℕ ↦ c (n + n₀)) (mod_cast hpoly' c n₀ k hpoly)).congr fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
    ← Real.exp_natCast_mul]
  ring_nf

include hz hsum hfz in
private lemma norm_le_fourier_bound : ‖f z‖ ≤
    rexp (-π * n₀ * z.im) * ∑' n : ℕ, ‖c (n + n₀)‖ * rexp (-π * n / 2) := by
  rw [← tsum_mul_left]
  refine hfz.norm_le_of_bounded (hsum.mul_left _).hasSum fun n ↦ ?_
  have h : (π * I * ((n + n₀ : ℤ) : ℂ) * z).re = -π * n₀ * z.im + -π * n * z.im := by
    simp
    ring
  rw [fouterm, norm_mul, Complex.norm_exp, h, Real.exp_add, mul_left_comm]
  gcongr
  linarith [mul_nonneg (mul_nonneg pi_pos.le n.cast_nonneg) (sub_nonneg.2 hz.le)]

include hz in
private lemma le_norm_Δ :
    rexp (-2 * π * z.im) * ∏' n : ℕ+, (1 - rexp (-π * n)) ^ 24 ≤ ‖Δ z‖ := by
  have hm := (MultipliableEtaProductExpansion_pnat z).pow 24
  rw [DiscriminantProductFormula, norm_mul, Complex.norm_exp, hm.norm_tprod]
  gcongr
  · exact (tprod_one_sub_exp_pow_pos pi_pos).le
  · simp
  · refine tprod_le_of_nonneg_of_multipliable (fun n ↦ by positivity) (fun n ↦ ?_)
      (multipliable_one_sub_exp_pow pi_pos) hm.norm
    rw [norm_pow]
    refine pow_le_pow_left₀ (one_sub_exp_pos pi_pos n).le
      (le_trans ?_ (one_sub_exp_le_norm _)) 24
    have h : (2 * π * I * n * z).re = -2 * π * n * z.im := by simp
    rw [h]
    refine sub_le_sub_left (Real.exp_le_exp.2 ?_) 1
    linarith [mul_nonneg (mul_nonneg pi_pos.le (n : ℕ).cast_nonneg) (sub_nonneg.2 hz.le)]

end aux

include hz hsum hfz in
/-- If the Fourier expansion of `f` at `z` has coefficients starting at `n₀` that are
absolutely summable with weights `exp (-π * n / 2)`, then `‖f z / Δ z‖` is bounded by
a constant multiple of `exp (-π * (n₀ - 2) * z.im)`. -/
theorem DivDiscBoundOfSummableFourierCoeff :
    ‖f z / Δ z‖ ≤ DivDiscBound c n₀ * rexp (-π * (n₀ - 2) * z.im) := by
  have hP := tprod_one_sub_exp_pow_pos pi_pos
  have hE : rexp (-π * n₀ * z.im) = rexp (-π * (n₀ - 2) * z.im) * rexp (-2 * π * z.im) := by
    rw [← Real.exp_add]
    ring_nf
  calc ‖f z / Δ z‖
    _ ≤ rexp (-π * n₀ * z.im) * (∑' n : ℕ, ‖c (n + n₀)‖ * rexp (-π * n / 2)) /
        (rexp (-2 * π * z.im) * ∏' n : ℕ+, (1 - rexp (-π * n)) ^ 24) := by
      rw [norm_div]
      gcongr
      · exact norm_le_fourier_bound z hz c n₀ hsum f hfz
      · exact le_norm_Δ z hz
    _ = DivDiscBound c n₀ * rexp (-π * (n₀ - 2) * z.im) := by
      rw [DivDiscBound, hE]
      field_simp

include hz hcsum hpoly hf in
/-- **Lemma 7.4** of the blueprint: polynomial growth implies the weighted summability
needed for `DivDiscBoundOfSummableFourierCoeff`. -/
theorem DivDiscBoundOfPolyFourierCoeff :
    ‖f z / Δ z‖ ≤ DivDiscBound c n₀ * rexp (-π * (n₀ - 2) * z.im) :=
  DivDiscBoundOfSummableFourierCoeff z hz c n₀ (summable_norm_mul_exp c n₀ k hpoly) f
    (by simpa only [hf z] using hcsum.hasSum)

include hcn₀ hsum in
/-- The bound is positive if the weighted coefficients are summable and the leading
coefficient is nonzero. -/
theorem DivDiscBound_pos_of_summable : 0 < DivDiscBound c n₀ :=
  div_pos (hsum.tsum_pos (fun _ ↦ by positivity) 0 (by simpa using hcn₀))
    (tprod_one_sub_exp_pow_pos pi_pos)

include hpoly hcn₀ in
theorem DivDiscBound_pos : 0 < DivDiscBound c n₀ :=
  DivDiscBound_pos_of_summable c n₀ hcn₀ (summable_norm_mul_exp c n₀ k hpoly)

section sigma

/-- `σₖ(n) = O(n ^ (k + 1))`. -/
theorem ArithmeticFunction.sigma_asymptotic (k : ℕ) :
    (fun n ↦ (σ k n : ℝ)) =O[atTop] fun n ↦ (n ^ (k + 1) : ℝ) :=
  .of_norm_le fun n ↦ by simpa using (Nat.cast_le (α := ℝ)).2 (sigma_le_pow_succ k n)

/-- `σₖ(n) = O(n ^ (k + 1))`, with values in `ℂ`. -/
theorem ArithmeticFunction.sigma_asymptotic' (k : ℕ) :
    (fun n ↦ (σ k n : ℂ)) =O[atTop] fun n ↦ (n ^ (k + 1) : ℂ) :=
  isBigO_norm_norm.1 <| by simpa using isBigO_norm_norm.2 (ArithmeticFunction.sigma_asymptotic k)

end sigma

section Corollaries

theorem norm_φ₀_le : ∃ C₀ > 0, ∀ z : ℍ, 1 / 2 < z.im →
    norm (φ₀ z) ≤ C₀ * rexp (-2 * π * z.im) := by
  let c : ℤ → ℂ := fun n ↦ n * (σ 3 n.toNat)
  have hcpoly : c =O[atTop] (fun n ↦ (n ^ 5 : ℝ)) := by
    refine .of_bound 1 ((eventually_ge_atTop 0).mono fun n hn ↦ ?_)
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    calc ‖c m‖ = m * σ 3 m := by simp [c]
      _ ≤ m * (m ^ 4 : ℕ) := by gcongr; exact sigma_le_pow_succ 3 m
      _ = 1 * ‖((m : ℤ) : ℝ) ^ 5‖ := by simp; ring
  have hc4 : c 4 ≠ 0 := by simp [c]
  refine ⟨DivDiscBound c 4, DivDiscBound_pos c 4 hc4 5 hcpoly, fun z hz ↦ ?_⟩
  simp only [φ₀]
  calc _ ≤ _ := DivDiscBoundOfPolyFourierCoeff z hz c 4 ?_ 5 hcpoly
        (fun z ↦ ((E₂ z) * (E₄ z) - (E₆ z)) ^ 2) ?_
    _ = _ := by congr 2; ring
  · sorry
  · sorry

end Corollaries

end PolyFourierCoeffBound

end MagicFunction
