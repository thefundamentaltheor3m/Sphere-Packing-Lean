/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import SpherePacking.MagicFunction.a.Defs

import SpherePacking.MagicFunction.AnalyticContinuation
import SpherePacking.MagicFunction.PolyFourierCoeffBound
import SpherePacking.MagicFunction.a.Basic
import SpherePacking.MagicFunction.a.Integrability.ComplexIntegrands

/-!
# Holomorphy of the integrals `Iⱼ`

We show that the contour integrals `Iⱼ` defining `a` are holomorphic in `s`, by differentiation
under the integral sign using the bound `norm_φ₀_le`. This gives `analyticOnNhd_a'Complex`.

## Main results

* `differentiable_I₁'Complex`, …, `differentiable_I₅'Complex`: `Iⱼ'Complex` is entire.
* `differentiableOn_I₆'Complex`: `I₆'Complex` is holomorphic on `Re s > -2`.
-/

@[expose] public section

open Set MeasureTheory Real Complex MagicFunction.DoubleZeroes MagicFunction.Parametrisations
  Filter Asymptotics

namespace MagicFunction

open a.ComplexIntegrands a.RealIntegrands a.ComplexIntegrals PolyFourierCoeffBound

private theorem exists_norm_φ₀''_le :
    ∃ C₀ > 0, ∀ z : ℂ, 1 / 2 < z.im → ‖φ₀'' z‖ ≤ C₀ * rexp (-2 * π * z.im) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_φ₀_le
  exact ⟨C₀, hC₀_pos, fun z hz ↦ by rw [φ₀''_def (one_half_pos.trans hz)]; exact hC₀ _ hz⟩

private theorem exists_norm_φ₀''_neg_inv_I_mul_mul_sq_le :
    ∃ C, ∀ t ∈ Ioc (0 : ℝ) 1, ‖φ₀'' (-1 / (I * t)) * (I * t) ^ 2‖ ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_φ₀''_le
  refine ⟨C₀, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hinv : -1 / (I * t) = I / t := by simp [div_eq_mul_inv, Complex.inv_I, mul_comm]
  have him : 1 / 2 < (I / t : ℂ).im := by
    simpa using one_half_lt_one.trans_le ((one_le_inv₀ ht0).2 ht1)
  have hφ : ‖φ₀'' (I / t)‖ ≤ C₀ := (hC₀ _ him).trans
    (mul_le_of_le_one_right hC₀_pos.le (Real.exp_le_one_iff.2 (by nlinarith [pi_pos])))
  have hsq : ‖(I * t) ^ 2‖ ≤ 1 := by simpa [abs_of_pos ht0] using ht1
  rw [hinv, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hsq).trans hφ

theorem differentiable_I₁'Complex : Differentiable ℂ I₁'Complex := by
  obtain ⟨C, hC⟩ := exists_norm_φ₀''_neg_inv_I_mul_mul_sq_le
  have h : I₁'Complex = fun s ↦ ∫ t in (0 : ℝ)..1,
      I * (φ₀'' (-1 / (z₁' t + 1)) * (z₁' t + 1) ^ 2) * cexp (π * I * s * z₁' t) := by
    ext s
    simp [I₁'Complex, mul_assoc]
  rw [h]
  refine differentiable_intervalIntegral_mul_cexp (IntervalIntegrable.const_mul ?_ I)
    continuous_z₁'.continuousOn
  refine intervalIntegrable_of_continuousOn_Ioc (C := C)
    (((φ₀''_neg_inv_add_holo (c := 1) (by simp)).continuousOn.comp continuous_z₁'.continuousOn
      z₁'_mapsto).mul (by fun_prop)) fun t ht ↦ ?_
  rw [show z₁' t + 1 = I * t by rw [z₁'_eq_of_mem (Ioc_subset_Icc_self ht)]; ring]
  exact hC t ht

theorem differentiable_I₂'Complex : Differentiable ℂ I₂'Complex := by
  have h : I₂'Complex = fun s ↦ ∫ t in (0 : ℝ)..1,
      φ₀'' (-1 / (z₂' t + 1)) * (z₂' t + 1) ^ 2 * cexp (π * I * s * z₂' t) := by
    ext s
    simp [I₂'Complex]
  rw [h]
  exact differentiable_intervalIntegral_mul_cexp (ContinuousOn.intervalIntegrable_of_Icc
    zero_le_one (((φ₀''_neg_inv_add_holo (c := 1) (by simp)).continuousOn.comp
      continuous_z₂'.continuousOn z₂'_mapsto).mul (by fun_prop))) continuous_z₂'.continuousOn

theorem differentiable_I₃'Complex : Differentiable ℂ I₃'Complex := by
  obtain ⟨C, hC⟩ := exists_norm_φ₀''_neg_inv_I_mul_mul_sq_le
  have hcont : ContinuousOn (fun z ↦ φ₀'' (-1 / (z - 1))) UpperHalfPlane.upperHalfPlaneSet := by
    simpa only [sub_eq_add_neg] using (φ₀''_neg_inv_add_holo (c := -1) (by simp)).continuousOn
  have h : I₃'Complex = fun s ↦ ∫ t in (0 : ℝ)..1,
      I * (φ₀'' (-1 / (z₃' t - 1)) * (z₃' t - 1) ^ 2) * cexp (π * I * s * z₃' t) := by
    ext s
    simp [I₃'Complex, mul_assoc]
  rw [h]
  refine differentiable_intervalIntegral_mul_cexp (IntervalIntegrable.const_mul ?_ I)
    continuous_z₃'.continuousOn
  refine intervalIntegrable_of_continuousOn_Ioc (C := C)
    ((hcont.comp continuous_z₃'.continuousOn z₃'_mapsto).mul (by fun_prop)) fun t ht ↦ ?_
  rw [show z₃' t - 1 = I * t by rw [z₃'_eq_of_mem (Ioc_subset_Icc_self ht)]; ring]
  exact hC t ht

theorem differentiable_I₄'Complex : Differentiable ℂ I₄'Complex := by
  have hcont : ContinuousOn (fun z ↦ φ₀'' (-1 / (z - 1))) UpperHalfPlane.upperHalfPlaneSet := by
    simpa only [sub_eq_add_neg] using (φ₀''_neg_inv_add_holo (c := -1) (by simp)).continuousOn
  have h : I₄'Complex = fun s ↦ ∫ t in (0 : ℝ)..1,
      -1 * (φ₀'' (-1 / (z₄' t - 1)) * (z₄' t - 1) ^ 2) * cexp (π * I * s * z₄' t) := by
    ext s
    simp [I₄'Complex, mul_assoc]
  rw [h]
  exact differentiable_intervalIntegral_mul_cexp ((ContinuousOn.intervalIntegrable_of_Icc
    zero_le_one ((hcont.comp continuous_z₄'.continuousOn z₄'_mapsto).mul
      (by fun_prop))).const_mul (-1)) continuous_z₄'.continuousOn

theorem differentiable_I₅'Complex : Differentiable ℂ I₅'Complex := by
  obtain ⟨C, hC⟩ := exists_norm_φ₀''_neg_inv_I_mul_mul_sq_le
  have hcont : ContinuousOn (fun z ↦ φ₀'' (-1 / z)) UpperHalfPlane.upperHalfPlaneSet := by
    simpa only [add_zero] using (φ₀''_neg_inv_add_holo (c := 0) (by simp)).continuousOn
  have hint : IntervalIntegrable (fun t ↦ φ₀'' (-1 / z₅' t) * z₅' t ^ 2) volume 0 1 := by
    refine intervalIntegrable_of_continuousOn_Ioc (C := C)
      ((hcont.comp continuous_z₅'.continuousOn z₅'_mapsto).mul (by fun_prop)) fun t ht ↦ ?_
    rw [z₅'_eq_of_mem (Ioc_subset_Icc_self ht)]
    exact hC t ht
  have h : I₅'Complex = fun s ↦ -2 * ∫ t in (0 : ℝ)..1,
      I * (φ₀'' (-1 / z₅' t) * z₅' t ^ 2) * cexp (π * I * s * z₅' t) := by
    ext s
    simp [I₅'Complex, mul_assoc]
  rw [h]
  exact (differentiable_intervalIntegral_mul_cexp (hint.const_mul I)
    continuous_z₅'.continuousOn).const_mul _

theorem differentiableOn_I₆'Complex : DifferentiableOn ℂ I₆'Complex {s | -2 < s.re} := by
  obtain ⟨C₀, -, hC₀⟩ := exists_norm_φ₀''_le
  have hcont : ContinuousOn (fun t ↦ I * φ₀'' (z₆' t)) (Ici 1) :=
    continuousOn_const.mul (φ₀''_holo.continuousOn.comp continuous_z₆'.continuousOn z₆'_mapsto)
  have hO : (fun t ↦ I * φ₀'' (z₆' t)) =O[atTop] fun t ↦ rexp (-2 * π * t) := by
    refine .of_bound C₀ ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    simpa [z₆'_eq_of_mem (mem_Ici.2 ht), abs_of_pos (Real.exp_pos _)] using
      hC₀ (I * t) (by simpa using one_half_lt_one.trans_le ht)
  have h : I₆'Complex = fun s ↦ 2 * ∫ t in Ioi 1, I * φ₀'' (z₆' t) * cexp (-(π * s) * t) := by
    ext s
    rw [I₆'Complex, integral_Ici_eq_integral_Ioi]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [Φ₆_apply, Φ₆'_apply, z₆'_eq_of_mem (Ioi_subset_Ici_self ht), mul_assoc]
    congr 3
    linear_combination (π * s * t) * I_sq
  have hπ : AnalyticOnNhd ℂ (fun s : ℂ ↦ (π : ℂ) * s) {s | -2 < s.re} := fun _ _ ↦ by fun_prop
  rw [h]
  exact ((analyticOnNhd_integral_mul_cexp_neg_mul zero_le_one
    (hcont.locallyIntegrableOn measurableSet_Ici) hO).comp hπ fun s (hs : -2 < s.re) ↦
      show -2 * π < ((π : ℂ) * s).re by rw [re_ofReal_mul]; nlinarith [pi_pos])
    |>.differentiableOn.const_mul _

end MagicFunction
