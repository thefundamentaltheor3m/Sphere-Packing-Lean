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
# Bounding Functions with Polynomially-Growing Fourier Coefficients

This file proves Lemma 7.4 of the blueprint: an upper bound on the ratio between a function whose
Fourier coefficients grow polynomially and its discriminant. As a corollary, we obtain the bound
`norm_φ₀_le` on `φ₀`.
-/

@[expose] public section

open Filter Complex Real Asymptotics ArithmeticFunction
open scoped UpperHalfPlane ArithmeticFunction.sigma

namespace MagicFunction.PolyFourierCoeffBound

/-- The `i`-th term `coeff i * exp (π * I * i * x)` of a Fourier expansion in `exp (π * I * x)`. -/
noncomputable def fouterm (coeff : ℕ → ℂ) (x : ℂ) (i : ℕ) : ℂ :=
  coeff i * cexp (π * I * i * x)

variable (z : ℍ) (hz : 1 / 2 < z.im)
variable (c : ℕ → ℂ) (n₀ : ℕ) (hcn₀ : c n₀ ≠ 0)
variable (hcsum : Summable fun i : ℕ ↦ fouterm c z (i + n₀))
variable (k : ℕ) (hpoly : c =O[atTop] fun n ↦ (n ^ k : ℝ))
variable (f : ℍ → ℂ) (hf : ∀ x : ℍ, f x = ∑' n : ℕ, fouterm c x (n + n₀))

/-- The constant in the bound `DivDiscBoundOfPolyFourierCoeff` on `‖f z / Δ z‖`. -/
noncomputable def DivDiscBound : ℝ :=
  (∑' n : ℕ, ‖c (n + n₀)‖ * rexp (-π * n / 2)) / ∏' n : ℕ+, (1 - rexp (-π * n)) ^ 24

include hpoly in
/-- Polynomial growth of `c` is preserved under shifting the index by `n₀`. -/
theorem hpoly' : (fun n : ℕ ↦ c (n + n₀)) =O[atTop] fun n : ℕ ↦ (n ^ k : ℝ) := by
  have h : (fun n : ℕ ↦ (n + n₀ : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
    simpa using (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).add
      ((isLittleO_const_id_atTop (n₀ : ℝ)).isBigO.comp_tendsto tendsto_natCast_atTop_atTop)
  refine (hpoly.comp_tendsto (tendsto_add_atTop_nat n₀)).trans ?_
  simpa [Function.comp_def] using h.pow k

include hpoly in
/-- A Fourier series with polynomially growing coefficients converges on `ℍ`. -/
theorem summable_fouterm_of_isBigO : Summable fun i : ℕ ↦ fouterm c z (i + n₀) := by
  have hr : ‖cexp (π * I * z)‖ < 1 := by
    simpa [Complex.norm_exp] using mul_pos pi_pos z.im_pos
  refine ((summable_real_norm_mul_geometric_of_norm_lt_one hr (u := fun n : ℕ ↦ c (n + n₀))
    (mod_cast hpoly' c n₀ k hpoly)).of_norm.mul_left (cexp (π * I * n₀ * z))).congr fun n ↦ ?_
  rw [fouterm, ← Complex.exp_natCast_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

section aux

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

include hz hcsum hpoly in
private lemma norm_tsum_fouterm_le : ‖∑' n : ℕ, fouterm c z (n + n₀)‖ ≤
    rexp (-π * n₀ * z.im) * ∑' n : ℕ, ‖c (n + n₀)‖ * rexp (-π * n / 2) := by
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hcsum.norm).trans <| Summable.tsum_le_tsum (fun n ↦ ?_)
    hcsum.norm ((summable_norm_mul_exp c n₀ k hpoly).mul_left _)
  have h : (π * I * (n + n₀ : ℂ) * z).re = -π * n₀ * z.im + -π * n * z.im := by
    simp
    ring
  rw [fouterm, Nat.cast_add, norm_mul, Complex.norm_exp, h, Real.exp_add, mul_left_comm]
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
      (le_trans ?_ (Complex.one_sub_rexp_re_le _)) 24
    have h : (2 * π * I * n * z).re = -2 * π * n * z.im := by simp
    rw [h]
    refine sub_le_sub_left (Real.exp_le_exp.2 ?_) 1
    linarith [mul_nonneg (mul_nonneg pi_pos.le (n : ℕ).cast_nonneg) (sub_nonneg.2 hz.le)]

end aux

include hz hcsum hpoly hf in
/-- **Lemma 7.4** of the blueprint: if the Fourier coefficients of `f` grow polynomially, then
`‖f z / Δ z‖` is bounded by a constant multiple of `exp (-π * (n₀ - 2) * z.im)`. -/
theorem DivDiscBoundOfPolyFourierCoeff :
    ‖f z / Δ z‖ ≤ DivDiscBound c n₀ * rexp (-π * (n₀ - 2) * z.im) := by
  have hP := tprod_one_sub_exp_pow_pos pi_pos
  have hE : rexp (-π * n₀ * z.im) = rexp (-π * (n₀ - 2) * z.im) * rexp (-2 * π * z.im) := by
    rw [← Real.exp_add]
    ring_nf
  calc ‖f z / Δ z‖
    _ ≤ rexp (-π * n₀ * z.im) * (∑' n : ℕ, ‖c (n + n₀)‖ * rexp (-π * n / 2)) /
        (rexp (-2 * π * z.im) * ∏' n : ℕ+, (1 - rexp (-π * n)) ^ 24) := by
      rw [norm_div, hf]
      gcongr
      · exact norm_tsum_fouterm_le z hz c n₀ hcsum k hpoly
      · exact le_norm_Δ z hz
    _ = DivDiscBound c n₀ * rexp (-π * (n₀ - 2) * z.im) := by
      rw [DivDiscBound, hE]
      field_simp

theorem DivDiscBound_nonneg : 0 ≤ DivDiscBound c n₀ :=
  div_nonneg (by positivity) (tprod_one_sub_exp_pow_pos pi_pos).le

include hpoly hcn₀ in
theorem DivDiscBound_pos : 0 < DivDiscBound c n₀ :=
  div_pos ((summable_norm_mul_exp c n₀ k hpoly).tsum_pos (fun _ ↦ by positivity) 0
    (by simpa using hcn₀)) (tprod_one_sub_exp_pow_pos pi_pos)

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

/-- The coefficients of `E₂E₄ - E₆ = 720 ∑ n σ₃(n) e^{2πinz}` as a Fourier series in `e^{πiz}`:
the `m`-th coefficient is `720 (m/2) σ₃(m/2)` for even `m`, and vanishes for odd `m`. -/
private noncomputable def coeffE₂E₄E₆ (m : ℕ) : ℂ :=
  if Even m then 720 * (m / 2 : ℕ) * σ 3 (m / 2) else 0

private lemma coeffE₂E₄E₆_isBigO : coeffE₂E₄E₆ =O[atTop] fun n ↦ (n ^ 5 : ℝ) := by
  refine .of_bound 720 (.of_forall fun m ↦ ?_)
  have h : m / 2 * σ 3 (m / 2) ≤ m ^ 5 :=
    (Nat.mul_le_mul_left _ (sigma_le_pow_succ 3 _)).trans <| by
      rw [← pow_succ']
      exact Nat.pow_le_pow_left (Nat.div_le_self m 2) 5
  rw [coeffE₂E₄E₆]
  split_ifs
  · rw [mul_assoc, ← Nat.cast_mul, norm_mul, Complex.norm_natCast]
    simpa using mod_cast h
  · simp

private lemma E₂_mul_E₄_sub_E₆_eq_tsum_fouterm (x : ℍ) :
    E₂ x * E₄ x - E₆ x = ∑' n : ℕ, fouterm coeffE₂E₄E₆ x (n + 2) := by
  rw [E₂_mul_E₄_sub_E₆_qexp, ← tsum_mul_left, tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ ↦ (720 * (n * σ 3 n * cexp (2 * π * I * n * x)) : ℂ)),
    ← (mul_right_injective₀ two_ne_zero).tsum_eq (f := fun n ↦ fouterm coeffE₂E₄E₆ x (n + 2))]
  · refine tsum_congr fun k ↦ ?_
    have h : (2 * k + 2) / 2 = k + 1 := by lia
    simp [fouterm, coeffE₂E₄E₆, h, parity_simps]
    ring_nf
  · intro n hn
    obtain ⟨k, rfl⟩ | hodd := n.even_or_odd
    · exact ⟨k, two_mul k⟩
    · simp [fouterm, coeffE₂E₄E₆, parity_simps, hodd] at hn

/-- `φ₀(z) = O(e^{-2π Im z})` on `Im z > 1/2` (the blueprint's `cor:phi0-bound`). -/
theorem norm_φ₀_le : ∃ C₀ > 0, ∀ z : ℍ, 1 / 2 < z.im →
    norm (φ₀ z) ≤ C₀ * rexp (-2 * π * z.im) := by
  -- Write `φ₀ = A * (A / Δ)` with `A = E₂E₄ - E₆ = O(e^{2πiz})`: the first factor decays like
  -- `e^{-2π Im z}` and the second is bounded by Lemma 7.4.
  have hpoly := coeffE₂E₄E₆_isBigO
  have hc2 : coeffE₂E₄E₆ 2 ≠ 0 := by simp [coeffE₂E₄E₆]
  refine ⟨(∑' n : ℕ, ‖coeffE₂E₄E₆ (n + 2)‖ * rexp (-π * n / 2)) * DivDiscBound coeffE₂E₄E₆ 2,
    mul_pos ((summable_norm_mul_exp _ 2 5 hpoly).tsum_pos (fun _ ↦ by positivity) 0
      (by simpa using hc2)) (DivDiscBound_pos _ 2 hc2 5 hpoly), fun z hz ↦ ?_⟩
  have hsum := summable_fouterm_of_isBigO z coeffE₂E₄E₆ 2 5 hpoly
  have h₁ := norm_tsum_fouterm_le z hz _ 2 hsum 5 hpoly
  have h₂ := DivDiscBoundOfPolyFourierCoeff z hz _ 2 hsum 5 hpoly _
    E₂_mul_E₄_sub_E₆_eq_tsum_fouterm
  rw [← E₂_mul_E₄_sub_E₆_eq_tsum_fouterm] at h₁
  calc ‖φ₀ z‖ = ‖E₂ z * E₄ z - E₆ z‖ * ‖(E₂ z * E₄ z - E₆ z) / Δ z‖ := by
        rw [φ₀, ← norm_mul, sq, mul_div_assoc]
    _ ≤ _ := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_comm, mul_left_comm]

end Corollaries

end PolyFourierCoeffBound

end MagicFunction
