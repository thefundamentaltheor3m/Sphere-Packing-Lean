/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import SpherePacking.MagicFunction.PolyFourierCoeffBound
public import SpherePacking.MagicFunction.b.Psi
public import SpherePacking.ModularForms.JacobiTheta.MDifferentiable

import Mathlib.NumberTheory.ModularForms.Bounds
import SpherePacking.ModularForms.Delta
import SpherePacking.ModularForms.SlashActionAuxil

/-!
# Bounds for the `ψ` functions

We prove Lemma 7.33 of the blueprint: for `Im z > 1/2`,
`|ψS(z)| ≤ C e^{-π Im z}` and `|ψI(z)|, |ψT(z)| ≤ C e^{2π Im z}`.

Since `ψS = -G_MF / (2Δ)` and `ψI = ψI_num_MF / (2Δ)` with `G_MF`, `ψI_num_MF` modular forms of
level `Γ(2)`, this follows from Lemma 7.6 (`DivDiscBoundOfPolyFourierCoeff`) applied to their
`q`-expansions. The bound for `ψT` then follows from `ψT(z) = ψI(z + 1)`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Filter Asymptotics CongruenceSubgroup ModularForm PowerSeries
open scoped MatrixGroups ModularForm

namespace MagicFunction.PsiBounds

open PolyFourierCoeffBound

/-! ### Lemma 7.6 for modular forms of level `Γ(2)` -/

lemma two_mem_strictPeriods_Gamma_two :
    (2 : ℝ) ∈ ((Γ(2) : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

/-- The `q`-expansion of `f` (with `q = e^{πiz}`), written with the `fouterm`s of Lemma 7.6. -/
lemma hasSum_fouterm {k : ℤ} (f : ModularForm Γ(2) k) {n₀ : ℕ}
    (hf₀ : ∀ m < n₀, (qExpansion 2 f).coeff m = 0) (z : ℍ) :
    HasSum (fun n : ℕ ↦ fouterm ((qExpansion 2 f).coeff ·) z (n + n₀)) (f z) := by
  have h := (hasSum_nat_add_iff' n₀).2
    (ModularForm.hasSum_qExpansion f two_pos two_mem_strictPeriods_Gamma_two z)
  rw [Finset.sum_eq_zero fun i hi ↦ by simp [hf₀ i (Finset.mem_range.mp hi)], sub_zero] at h
  convert h using 2 with n
  rw [fouterm, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- Lemma 7.6 for a modular form of level `Γ(2)` whose `q`-expansion starts at `q ^ n₀`. -/
theorem norm_div_Δ_le {k : ℤ} (hk : 0 ≤ k) (f : ModularForm Γ(2) k) {n₀ : ℕ}
    (hf₀ : ∀ m < n₀, (qExpansion 2 f).coeff m = 0) {z : ℍ} (hz : 1 / 2 < z.im) :
    ‖f z / Δ z‖ ≤
      DivDiscBound (fun n ↦ (qExpansion 2 f).coeff n) n₀ * rexp (-π * (n₀ - 2) * z.im) := by
  lift k to ℕ using hk
  have hpoly := ModularFormClass.qExpansion_isBigO (Int.natCast_nonneg k) f
  simp only [strictWidthInfty_Gamma, Nat.cast_ofNat, zpow_natCast] at hpoly
  exact DivDiscBoundOfPolyFourierCoeff z hz _ n₀ (hasSum_fouterm f hf₀ z).summable k hpoly f
    fun x ↦ (hasSum_fouterm f hf₀ x).tsum_eq.symm

/-! ### The `q`-expansions of the numerators -/

/-- `H₂ = O(q)`: the constant term of the `q`-expansion of `H₂` vanishes. -/
lemma constantCoeff_qExpansion_H₂_MF : (qExpansion 2 H₂_MF).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, qExpansion_coeff_zero two_pos
    (ModularFormClass.analyticAt_cuspFunction_zero H₂_MF two_pos two_mem_strictPeriods_Gamma_two)
    (SlashInvariantFormClass.periodic_comp_ofComplex H₂_MF two_mem_strictPeriods_Gamma_two)]
  exact IsZeroAtImInfty.valueAtInfty_eq_zero H₂_tendsto_atImInfty

/-- `G = O(q³)`, since `G` is divisible by `H₂³`. -/
lemma qExpansion_G_MF_coeff {m : ℕ} (hm : m < 3) : (qExpansion 2 G_MF).coeff m = 0 := by
  have hX : X ∣ qExpansion 2 H₂_MF := X_dvd_iff.mpr constantCoeff_qExpansion_H₂_MF
  refine X_pow_dvd_iff.mp ?_ m hm
  rw [G_MF, ModularForm.qExpansion_mul two_pos two_mem_strictPeriods_Gamma_two,
    ModularForm.qExpansion_pow two_pos two_mem_strictPeriods_Gamma_two]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX 3) _

/-! ### Lemma 7.33 -/

/-- The constant `C` in the bound `|ψS(z)| ≤ C e^{-π Im z}` of Lemma 7.33. -/
noncomputable def ψSBound : ℝ := DivDiscBound ((qExpansion 2 G_MF).coeff ·) 3 / 2

lemma ψSBound_nonneg : 0 ≤ ψSBound := div_nonneg (DivDiscBound_nonneg _ _) zero_le_two

/-- `|ψS(z)| ≤ C e^{-π Im z}` for `Im z > 1/2` (Lemma 7.33). -/
theorem norm_ψS_le {z : ℍ} (hz : 1 / 2 < z.im) : ‖ψS z‖ ≤ ψSBound * rexp (-π * z.im) := by
  have h := norm_div_Δ_le (by norm_num) G_MF (n₀ := 3) (fun _ ↦ qExpansion_G_MF_coeff) hz
  have : ψS z = -1 / 2 * (G_MF z / Δ z) := by
    simp [ψS_eq_neg_one_half_smul_G_div_disc, mul_div_assoc]
  rw [this, norm_mul, ψSBound]
  norm_num at h ⊢
  linarith

/-- The constant `C` in the bound `|ψI(z)| ≤ C e^{2π Im z}` of Lemma 7.33. -/
noncomputable def ψIBound : ℝ := DivDiscBound ((qExpansion 2 ψI_num_MF).coeff ·) 0 / 2

lemma ψIBound_nonneg : 0 ≤ ψIBound := div_nonneg (DivDiscBound_nonneg _ _) zero_le_two

/-- `|ψI(z)| ≤ C e^{2π Im z}` for `Im z > 1/2` (Lemma 7.33). -/
theorem norm_ψI_le {z : ℍ} (hz : 1 / 2 < z.im) : ‖ψI z‖ ≤ ψIBound * rexp (2 * π * z.im) := by
  have h := norm_div_Δ_le (by norm_num) ψI_num_MF (n₀ := 0) (by simp) hz
  rw [ψI_eq_half_mul_div_disc, norm_mul, ψIBound, mul_comm 2 π]
  norm_num at h ⊢
  linarith

/-- `|ψT(z)| ≤ C e^{2π Im z}` for `Im z > 1/2` (Lemma 7.33), with the constant of `ψI`, since
`ψT(z) = ψI(z + 1)`. -/
theorem norm_ψT_le {z : ℍ} (hz : 1 / 2 < z.im) : ‖ψT z‖ ≤ ψIBound * rexp (2 * π * z.im) := by
  have h := norm_ψI_le (z := (1 : ℝ) +ᵥ z) (by rwa [vadd_im])
  rw [vadd_im] at h
  rwa [ψT, modular_slash_T_apply]

theorem norm_ψS'_le {z : ℂ} (hz : 1 / 2 < z.im) : ‖ψS' z‖ ≤ ψSBound * rexp (-π * z.im) := by
  rw [ψS'_def (one_half_pos.trans hz)]
  exact norm_ψS_le hz

theorem norm_ψI'_le {z : ℂ} (hz : 1 / 2 < z.im) : ‖ψI' z‖ ≤ ψIBound * rexp (2 * π * z.im) := by
  rw [ψI'_def (one_half_pos.trans hz)]
  exact norm_ψI_le hz

theorem norm_ψT'_le {z : ℂ} (hz : 1 / 2 < z.im) : ‖ψT' z‖ ≤ ψIBound * rexp (2 * π * z.im) := by
  rw [ψT'_def (one_half_pos.trans hz)]
  exact norm_ψT_le hz

end MagicFunction.PsiBounds
