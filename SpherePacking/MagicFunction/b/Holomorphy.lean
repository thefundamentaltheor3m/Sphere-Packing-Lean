/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import SpherePacking.MagicFunction.b.Defs

import SpherePacking.MagicFunction.AnalyticContinuation
import SpherePacking.MagicFunction.b.Basic
import SpherePacking.MagicFunction.b.PsiBounds

/-!
# Holomorphy of the integrals `Jⱼ`

We show that the contour integrals `Jⱼ` defining `b` are holomorphic in `s`, by differentiation
under the integral sign using the bounds of `lemma:psi-bound`. This gives `analyticOnNhd_b'Complex`.

## Main results

* `differentiable_J₁'Complex`, …, `differentiable_J₅'Complex`: `Jⱼ'Complex` is entire.
* `differentiableOn_J₆'Complex`: `J₆'Complex` is holomorphic on `Re s > -1`.
-/

@[expose] public section

open Set MeasureTheory Real Complex MagicFunction.DoubleZeroes MagicFunction.Parametrisations
  Filter Asymptotics

namespace MagicFunction

open b.ComplexIntegrands b.RealIntegrands b.ComplexIntegrals PsiBounds

private theorem norm_ψS'_neg_inv_I_mul_mul_sq_le {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ‖ψS' (-1 / (I * t)) * (I * t) ^ 2‖ ≤ ψSBound := by
  obtain ⟨ht0, ht1⟩ := ht
  have hinv : -1 / (I * t) = I / t := by simp [div_eq_mul_inv, Complex.inv_I, mul_comm]
  have him : 1 / 2 < (I / t : ℂ).im := by
    simpa using one_half_lt_one.trans_le ((one_le_inv₀ ht0).2 ht1)
  have hψ : ‖ψS' (I / t)‖ ≤ ψSBound := (norm_ψS'_le him).trans
    (mul_le_of_le_one_right ψSBound_nonneg (Real.exp_le_one_iff.2 (by nlinarith [pi_pos])))
  have hsq : ‖(I * t) ^ 2‖ ≤ 1 := by simpa [abs_of_pos ht0] using ht1
  rw [hinv, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hsq).trans hψ

private theorem intervalIntegrable_of_continuousOn_Ioc {f : ℝ → ℂ} {C : ℝ}
    (hf : ContinuousOn f (Ioc 0 1)) (hC : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f t‖ ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact .of_bound measure_Ioc_lt_top (hf.aestronglyMeasurable measurableSet_Ioc) C
    (ae_restrict_of_forall_mem measurableSet_Ioc hC)

theorem differentiable_J₁'Complex : Differentiable ℂ J₁'Complex := by
  have h : J₁'Complex = fun s ↦ ∫ t in (0 : ℝ)..1, I * ψT' (z₁' t) * cexp (π * I * s * z₁' t) := by
    ext s
    simp [J₁'Complex, mul_assoc]
  rw [h]
  refine differentiable_intervalIntegral_mul_cexp (IntervalIntegrable.const_mul ?_ I)
    continuous_z₁'.continuousOn
  refine intervalIntegrable_of_continuousOn_Ioc (C := ψSBound) (continuousOn_ψT'.comp
    continuous_z₁'.continuousOn z₁'_mapsto) fun t ht ↦ ?_
  rw [ψS_slash_ST_explicit₁ ht,
    show z₁' t + 1 = I * t by rw [z₁'_eq_of_mem (Ioc_subset_Icc_self ht)]; ring]
  exact norm_ψS'_neg_inv_I_mul_mul_sq_le ht

theorem differentiable_J₂'Complex : Differentiable ℂ J₂'Complex := by
  have h : J₂'Complex = fun s ↦ ∫ t in (0 : ℝ)..1, ψT' (z₂' t) * cexp (π * I * s * z₂' t) := by
    ext s
    simp [J₂'Complex]
  rw [h]
  exact differentiable_intervalIntegral_mul_cexp (ContinuousOn.intervalIntegrable_of_Icc
    zero_le_one (continuousOn_ψT'.comp continuous_z₂'.continuousOn z₂'_mapsto))
    continuous_z₂'.continuousOn

theorem differentiable_J₃'Complex : Differentiable ℂ J₃'Complex := by
  have {t} (ht : t ∈ Ioc 0 1): z₃' t - 1 = I * t := by
    rw [z₃'_eq_of_mem (mem_Icc_of_Ioc ht)]
    ring
  have h : J₃'Complex = fun s ↦ ∫ t in (0 : ℝ)..1, I * ψT' (z₃' t) * cexp (π * I * s * z₃' t) := by
    ext s
    simp [J₃'Complex, mul_assoc]
  rw [h]
  refine differentiable_intervalIntegral_mul_cexp (IntervalIntegrable.const_mul ?_ I)
    continuous_z₃'.continuousOn
  refine intervalIntegrable_of_continuousOn_Ioc (C := ψSBound) (continuousOn_ψT'.comp
    continuous_z₃'.continuousOn z₃'_mapsto) fun t ht ↦ ?_
  rw [ψS_slash_TSTS_explicit (im_z₃'_pos ht), this ht]
  exact norm_ψS'_neg_inv_I_mul_mul_sq_le ht

theorem differentiable_J₄'Complex : Differentiable ℂ J₄'Complex := by
  have h : J₄'Complex = fun s ↦
      ∫ t in (0 : ℝ)..1, -1 * ψT' (z₄' t) * cexp (π * I * s * z₄' t) := by
    ext s
    simp [J₄'Complex, mul_assoc]
  rw [h]
  exact differentiable_intervalIntegral_mul_cexp ((ContinuousOn.intervalIntegrable_of_Icc
    zero_le_one (continuousOn_ψT'.comp continuous_z₄'.continuousOn z₄'_mapsto)).const_mul (-1))
    continuous_z₄'.continuousOn

theorem differentiable_J₅'Complex : Differentiable ℂ J₅'Complex := by
  have hint : IntervalIntegrable (fun t ↦ ψI' (z₅' t)) volume 0 1 := by
    refine intervalIntegrable_of_continuousOn_Ioc (C := ψSBound) (continuousOn_ψI'.comp
      continuous_z₅'.continuousOn z₅'_mapsto) fun t ht ↦ ?_
    rw [ψS_slash_S_explicit₅ ht, z₅'_eq_of_mem (Ioc_subset_Icc_self ht)]
    exact norm_ψS'_neg_inv_I_mul_mul_sq_le ht
  have h : J₅'Complex = fun s ↦
      -2 * ∫ t in (0 : ℝ)..1, I * ψI' (z₅' t) * cexp (π * I * s * z₅' t) := by
    ext s
    simp [J₅'Complex, mul_assoc]
  rw [h]
  exact (differentiable_intervalIntegral_mul_cexp (hint.const_mul I)
    continuous_z₅'.continuousOn).const_mul _

theorem differentiableOn_J₆'Complex : DifferentiableOn ℂ J₆'Complex {s | -1 < s.re} := by
  have hcont : ContinuousOn (fun t ↦ I * ψS' (z₆' t)) (Ici 1) :=
    continuousOn_const.mul (continuousOn_ψS'.comp continuous_z₆'.continuousOn z₆'_mapsto)
  have hO : (fun t ↦ I * ψS' (z₆' t)) =O[atTop] fun t ↦ rexp (-π * t) := by
    refine .of_bound ψSBound ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    simpa [z₆'_eq_of_mem (mem_Ici.2 ht), abs_of_pos (Real.exp_pos _)] using
      norm_ψS'_le (z := I * t) (by simpa using one_half_lt_one.trans_le ht)
  have h : J₆'Complex = fun s ↦ -2 * ∫ t in Ioi 1, I * ψS' (z₆' t) * cexp (-(π * s) * t) := by
    ext s
    rw [J₆'Complex, integral_Ici_eq_integral_Ioi]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [Ψ₆_apply, Ψ₆'_apply, z₆'_eq_of_mem (Ioi_subset_Ici_self ht), mul_assoc]
    congr 3
    linear_combination (π * s * t) * I_sq
  have hπ : AnalyticOnNhd ℂ (fun s : ℂ ↦ (π : ℂ) * s) {s | -1 < s.re} := fun _ _ ↦ by fun_prop
  rw [h]
  exact ((analyticOnNhd_integral_mul_cexp_neg_mul zero_le_one
    (hcont.locallyIntegrableOn measurableSet_Ici) hO).comp hπ fun s (hs : -1 < s.re) ↦
      show -π < ((π : ℂ) * s).re by rw [re_ofReal_mul]; nlinarith [pi_pos])
    |>.differentiableOn.const_mul _

end MagicFunction
