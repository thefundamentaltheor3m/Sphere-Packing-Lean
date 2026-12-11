/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
module

public import SpherePacking.MagicFunction.a.Schwartz
public import SpherePacking.MagicFunction.b.Schwartz

import SpherePacking.MagicFunction.a.Eigenfunction
import SpherePacking.MagicFunction.a.SpecialValues
import SpherePacking.MagicFunction.b.Eigenfunction
import SpherePacking.MagicFunction.b.SpecialValues

/-! # Viazovska's Magic Function

In this file, we define Viazovska's magic funtction `g`.
-/

@[expose] public section
local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

open SchwartzMap Complex Real MagicFunction.FourierEigenfunctions MagicFunction.a.Fourier
  MagicFunction.b.Fourier MagicFunction.a.SpecialValues MagicFunction.b.SpecialValues
open scoped FourierTransform

/-- The Magic Function, `g`. -/
noncomputable def g : 𝓢(ℝ⁸, ℂ) := ((π * I) / 8640) • a + (I / (240 * π)) • b

-- Note that in the proof, we need `g` to be Real-valued. We need to decide how we want to state
-- this: either `g ∘ Complex.im = 0` or we actually construct an element of `𝓢(ℝ⁸, ℝ)`...

section Zero

theorem g_zero : g 0 = 1 := by
  simp only [g, add_apply, smul_apply, a_zero, neg_mul, smul_eq_mul, b_zero, mul_zero, add_zero]
  ring_nf
  simp only [I_sq, mul_neg, mul_one, neg_mul, neg_neg]
  apply Complex.mul_inv_cancel
  norm_cast
  exact pi_ne_zero

theorem fourier_g_zero : 𝓕 g 0 = 1 := by
  simp only [g, FourierAdd.fourier_add, FourierSMul.fourier_smul, eig_a, eig_b, add_apply,
    smul_apply, a_zero, smul_eq_mul]
  have : (-b) 0 = -(b 0) := rfl
  ring_nf
  simp only [I_sq, mul_neg, mul_one, neg_mul, neg_neg, this, b_zero, neg_zero, mul_zero, one_div,
    zero_mul, add_zero]
  apply Complex.mul_inv_cancel
  norm_cast
  exact pi_ne_zero

theorem g_zero_eq_fourier_g_zero : g 0 = 𝓕 g 0 := by
  rw [g_zero, fourier_g_zero]

end Zero

noncomputable def A (t : ℝ) :=
  - t ^ 2 * φ₀'' (I / t) - 36 * π ^ (-2 : ℤ) * ψI' (Complex.I * t)

noncomputable def B (t : ℝ) :=
  - t ^ 2 * φ₀'' (I / t) + 36 * π ^ (-2 : ℤ) * ψI' (Complex.I * t)

lemma A_eq {t : ℝ} (ht : 0 < t) :
    A t =
      - t ^ 2 * φ₀ ⟨I / t, by simp [ht]⟩
        - 36 * π ^ (-2 : ℤ) * ψI ⟨I * t, by simp [ht]⟩ := by rw [A, φ₀''_def, ψI'_def]

lemma B_eq {t : ℝ} (ht : 0 < t) :
    B t =
      - t ^ 2 * φ₀ ⟨I / t, by simp [ht]⟩
        + 36 * π ^ (-2 : ℤ) * ψI ⟨I * t, by simp [ht]⟩ := by rw [B, φ₀''_def, ψI'_def]

/-- Integral representation of `g` in terms of `A`. -/
theorem g_eq_integral_A {x : ℝ⁸} (hx : √2 < ‖x‖) :
    g x =
      π / 2160 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2
        * ∫ (t : ℝ) in Set.Ioi 0, A t * rexp (- π * ‖x‖ ^ 2 * t) := by
  sorry

/-- Integral representation of Fourier transform of `g` in terms of `B`. -/
theorem g_Fourier_eq_integral_B {x : ℝ⁸} (hx : 0 < ‖x‖) :
    𝓕 g x =
      π / 2160 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2
        * ∫ (t : ℝ) in Set.Ioi 0, B t * rexp (- π * ‖x‖ ^ 2 * t) := by
  sorry

/-- `A` is negative on `(0, ∞)`. -/
theorem A_neg {t : ℝ} (ht : 0 < t) : (A t).re < 0 := by sorry

/-- `B` is positive on `(0, ∞)`. -/
theorem B_pos {t : ℝ} (ht : 0 < t) : 0 < (B t).re := by sorry

/-- The real part of `∫_{(0, ∞)} f` is nonpositive if the real part of `f` is nonpositive on
`(0, ∞)`. No integrability assumption is needed: otherwise the integral is `0`. -/
private lemma re_setIntegral_Ioi_nonpos {f : ℝ → ℂ} (hf : ∀ t ∈ Set.Ioi (0 : ℝ), (f t).re ≤ 0) :
    (∫ t in Set.Ioi (0 : ℝ), f t).re ≤ 0 := by
  by_cases hint : MeasureTheory.IntegrableOn f (Set.Ioi 0)
  · have h := integral_re hint
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    exact MeasureTheory.setIntegral_nonpos measurableSet_Ioi hf
  · simp [MeasureTheory.integral_undef hint]

/-- If `r` is a nonnegative real number and `re f ≤ 0` on `(0, ∞)`, then
`re (r * ∫_{(0, ∞)} f t e^{ut} dt) ≤ 0`. This is the common step in the proofs of `g_nonpos` and
`g_Fourier_nonneg`. -/
private lemma re_mul_integral_nonpos {r : ℝ} (hr : 0 ≤ r) {u : ℝ}
    {f : ℝ → ℂ} (hf : ∀ t, 0 < t → (f t).re ≤ 0) :
    ((r : ℂ) * ∫ t in Set.Ioi (0 : ℝ), f t * rexp (u * t)).re ≤ 0 := by
  rw [re_ofReal_mul]
  refine mul_nonpos_of_nonneg_of_nonpos hr (re_setIntegral_Ioi_nonpos fun t ht => ?_)
  rw [re_mul_ofReal]
  exact mul_nonpos_of_nonpos_of_nonneg (hf t ht) (Real.exp_pos _).le

/-- `g` is nonpositive outside of the ball of radius `√2`. -/
theorem g_nonpos {x : ℝ⁸} (hx : √2 ≤ ‖x‖) : (g x).re ≤ 0 := by
  -- For `‖y‖ > √2` this follows from `g_eq_integral_A` and `A_neg`.
  have hlt : (Metric.closedBall (0 : ℝ⁸) √2)ᶜ ⊆ {y | (g y).re ≤ 0} := by
    intro y hy
    have hy : √2 < ‖y‖ := by simpa using hy
    change (g y).re ≤ 0
    rw [g_eq_integral_A hy]
    have h := re_mul_integral_nonpos (r := π / 2160 * Real.sin (π * ‖y‖ ^ 2 / 2) ^ 2)
      (by positivity) (u := -π * ‖y‖ ^ 2) fun t ht => (A_neg ht).le
    simpa only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat] using h
  -- The case `‖x‖ = √2` follows by continuity.
  have hclosed : IsClosed {y : ℝ⁸ | (g y).re ≤ 0} :=
    isClosed_le (Complex.continuous_re.comp g.continuous) continuous_const
  refine hclosed.closure_subset_iff.2 hlt ?_
  rw [closure_compl, interior_closedBall _ (by positivity)]
  simpa using hx

/-- Fourier transform of `g` is nonnegative everywhere. -/
theorem g_Fourier_nonneg (x : ℝ⁸) : 0 ≤ (𝓕 g x).re := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [fourier_g_zero]
  -- For `x ≠ 0` this follows from `g_Fourier_eq_integral_B` and `B_pos`.
  have h := re_mul_integral_nonpos (r := π / 2160 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2)
    (by positivity) (u := -π * ‖x‖ ^ 2) (f := fun t => -B t)
    fun t ht => by simpa using (B_pos ht).le
  rw [g_Fourier_eq_integral_B (norm_pos_iff.2 hx), ← neg_nonpos, ← neg_re, ← mul_neg,
    ← MeasureTheory.integral_neg]
  simpa only [neg_mul, ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat] using h
