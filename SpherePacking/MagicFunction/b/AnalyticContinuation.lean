/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import SpherePacking.MagicFunction.AnalyticContinuation
public import SpherePacking.MagicFunction.b.Schwartz

import SpherePacking.MagicFunction.b.Holomorphy
import SpherePacking.MagicFunction.b.PsiBounds

/-!
# Double zeroes of `b`

For `s > 2`, `b(s) = -4i sin(π s / 2)² ∫₀^∞ ψ_I(it) e^{-π s t} dt`, where `s` is the squared
radius `‖x‖²`. We also state the behaviour of `ψ_I(it)` as `t → 0` and `t → ∞`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Real Complex MagicFunction.DoubleZeroes Finset

namespace MagicFunction

open UpperHalfPlane hiding I

/-- `ψ_I(it) = O(t² e^{-π/t})` as `t → 0`. -/
theorem ψI'_I_mul_isBigO_nhdsGT_zero :
    (fun t : ℝ ↦ ψI' (I * t)) =O[𝓝[>] 0] fun t ↦ t ^ 2 * rexp (-π / t) := by
  refine Asymptotics.IsBigO.of_bound PsiBounds.ψSBound ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with t ⟨ht, ht2⟩
  have hinv : -1 / (I * t) = I * ((t⁻¹ : ℝ) : ℂ) := by
    simp [ofReal_inv, div_eq_mul_inv, Complex.inv_I, mul_comm]
  rw [ψS_slash_S_explicit (by simpa), hinv, norm_mul]
  grw [PsiBounds.norm_ψS'_le]
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, div_eq_mul_inv, I_mul_im,
      ofReal_re, mul_comm ‖t ^ 2‖, mul_assoc]
    simp
  · simpa [← one_div] using one_div_lt_one_div_of_lt ht ht2

/-- `ψ_I(it) = O(e^{2πt})` as `t → ∞`. -/
theorem ψI'_I_mul_isBigO_atTop :
    (fun t : ℝ ↦ ψI' (I * t)) =O[atTop] fun t ↦ rexp (2 * π * t) := by
  refine Asymptotics.IsBigO.of_bound PsiBounds.ψIBound ?_
  filter_upwards [eventually_gt_atTop (1 / 2)] with t ht
  grw [Real.norm_of_nonneg (Real.exp_pos _).le, PsiBounds.norm_ψI'_le (z := I * t)]
  · simp
  · simpa using ht

/-- `t ↦ ψ_I(it)` is locally integrable on `[0, ∞)`. -/
theorem locallyIntegrableOn_ψI'_I_mul :
    LocallyIntegrableOn (fun t : ℝ ↦ ψI' (I * t)) (Ici 0) := by
  sorry

theorem integrableOn_ψI'_mul_cexp {s : ℝ} (hr : 2 < s) :
    IntegrableOn (fun t : ℝ ↦ ψI' (I * t) * cexp (-π * s * t)) (Ioi 0) := by
  sorry

theorem b'_eq_neg_four_mul_I_mul_sin_sq_mul_integral {s : ℝ} (hr : 2 < s) :
    b.RealIntegrals.b' s = -4 * I * (Real.sin (π * s / 2) : ℂ) ^ 2 *
      ∫ t in Ioi (0 : ℝ), ψI' (I * t) * cexp (-π * s * t) := by
  sorry

theorem b_eq_neg_four_mul_I_mul_sin_sq_mul_integral {x : EuclideanSpace ℝ (Fin 8)} (hx : √2 < ‖x‖) :
    FourierEigenfunctions.b x = -4 * I * (Real.sin (π * ‖x‖ ^ 2 / 2) : ℂ) ^ 2 *
      ∫ t in Ioi (0 : ℝ), ψI' (I * t) * cexp (-π * ‖x‖ ^ 2 * t) := by
  rw [FourierEigenfunctions.b_apply,
    b'_eq_neg_four_mul_I_mul_sin_sq_mul_integral (lt_sq_of_sqrt_lt hx)]
  norm_num

/-- `ψ_I(it) = e^{2πt} + 144 + O(e^{-πt})` as `t → ∞`. -/
theorem ψI'_I_mul_sub_isBigO_atTop :
    (fun t : ℝ ↦ ψI' (I * t) - (cexp (2 * π * t) + 144)) =O[atTop] fun t ↦ rexp (-π * t) := by
  sorry

theorem expPoly_ψI' (t : ℝ) :
    expPoly 1 (fun k ↦ if k = 0 then 144 else 1) 0 t = cexp (2 * π * t) + 144 := by
  simp [sum_range_succ, add_comm]

theorem ψI'_I_mul_sub_expPoly_isBigO_atTop :
    (fun t : ℝ ↦ ψI' (I * t) - expPoly 1 (fun k ↦ if k = 0 then 144 else 1) 0 t) =O[atTop]
      fun t ↦ rexp (-π * t) :=
  ψI'_I_mul_sub_isBigO_atTop.congr_left fun t ↦ by rw [expPoly_ψI']

open b.ComplexIntegrals in
/-- `b'Complex` is holomorphic on `Re s > -1`. -/
theorem analyticOnNhd_b'Complex :
    AnalyticOnNhd ℂ b'Complex {s | -1 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  apply DifferentiableOn.add _ differentiableOn_J₆'Complex
  apply DifferentiableOn.add _ differentiable_J₅'Complex.differentiableOn
  apply DifferentiableOn.add _ differentiable_J₄'Complex.differentiableOn
  apply DifferentiableOn.add _ differentiable_J₃'Complex.differentiableOn
  exact DifferentiableOn.add differentiable_J₁'Complex.differentiableOn
    differentiable_J₂'Complex.differentiableOn

end MagicFunction
