/-
Copyright (c) 2026 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan, Raphael Appenzeller, Seewoo Lee
-/
module

public import SpherePacking.MagicFunction.IntegralParametrisations
public import SpherePacking.ModularForms.FG

import SpherePacking.ForMathlib.SlashActions
import SpherePacking.ModularForms.Delta
import SpherePacking.ModularForms.JacobiTheta.Basic
import SpherePacking.ModularForms.JacobiTheta.JacobiIdentity

/-!
# The ψ Functions

In this file, we define the functions `ψI`, `ψT` and `ψS` that are defined using the
Jacobi theta functions and are used in the definition of the -1-eigenfunction `b`. We also
write `ψS` and `ψI` as quotients of modular forms of level `Γ(2)` by the discriminant `Δ`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Matrix ModularGroup ModularForm SlashAction MatrixGroups

noncomputable section defs

/-- The auxiliary function `h = 128 (H₃ + H₄) / H₂ ^ 2`, from which the `ψ` functions are obtained
via slash actions. -/
def h : ℍ → ℂ := 128 • (H₃ + H₄) / (H₂ ^ 2)

/-- `ψI = h - h ∣[-2] (S * T)`. -/
def ψI : ℍ → ℂ := h - h ∣[-2] (S * T)

/-- `ψT = ψI ∣[-2] T`. -/
def ψT : ℍ → ℂ := ψI ∣[-2] T

/-- `ψS = ψI ∣[-2] S`. -/
def ψS : ℍ → ℂ := ψI ∣[-2] S

/-- `ψI`, extended by zero to a function on `ℂ`. -/
def ψI' (z : ℂ) : ℂ := if hz : 0 < z.im then ψI ⟨z, hz⟩ else 0

/-- `ψS`, extended by zero to a function on `ℂ`. -/
def ψS' (z : ℂ) : ℂ := if hz : 0 < z.im then ψS ⟨z, hz⟩ else 0

/-- `ψT`, extended by zero to a function on `ℂ`. -/
def ψT' (z : ℂ) : ℂ := if hz : 0 < z.im then ψT ⟨z, hz⟩ else 0

lemma ψI'_def {z : ℂ} (hz : 0 < z.im) : ψI' z = ψI ⟨z, hz⟩ := by simp [ψI', hz]
lemma ψS'_def {z : ℂ} (hz : 0 < z.im) : ψS' z = ψS ⟨z, hz⟩ := by simp [ψS', hz]
lemma ψT'_def {z : ℂ} (hz : 0 < z.im) : ψT' z = ψT ⟨z, hz⟩ := by simp [ψT', hz]

end defs

section eq

/- We express `ψI`, `ψT`, `ψS` in terms of the `H`-functions directly (Lemma 7.16 in the blueprint).
The proofs distribute the slash action over `•`, `+`, `-`, `/` and `^ 2` at the level of functions,
so that only the `S`- and `T`-actions on `H₂`, `H₃`, `H₄` remain; the resulting identity of
functions is then checked pointwise by `ring`. `nsmul_eq_mul` is excluded from `simp` so that
`128 • F` is not turned into a product (whose slash action has no determined weight split) before
`SL_smul_slash` pulls the scalar out. -/

/-- The weight `-2` slash action of a quotient `F / G ^ 2` of two weight `2` functions, with the
weight in the form `simp` can match. `grind` matches the two splitting lemmas on their right-hand
sides, so the compound weight `2 - 2 * 2` never has to be matched syntactically against `-2`. -/
private lemma div_sq_slash (γ : SL(2, ℤ)) (F G : ℍ → ℂ) :
    (F / G ^ 2) ∣[(-2 : ℤ)] γ = F ∣[(2 : ℤ)] γ / (G ∣[(2 : ℤ)] γ) ^ 2 := by
  grind [=_ div_slash_SL2, =_ pow_slash_SL2]

lemma ψI_eq : ψI = 128 • ((H₃ + H₄) / (H₂ ^ 2) + (H₄ - H₂) / H₃ ^ 2) := by
  ext z
  simp [-nsmul_eq_mul, ψI, h, slash_mul, div_sq_slash, H₂_S_action, H₃_S_action, H₄_S_action,
    H₂_T_action, H₃_T_action, H₄_T_action]
  ring

lemma ψT_eq : ψT = 128 * ((H₃ + H₄) / (H₂ ^ 2) + (H₂ + H₃) / H₄ ^ 2) := by
  ext z
  simp [-nsmul_eq_mul, ψT, ψI_eq, div_sq_slash, H₂_T_action, H₃_T_action, H₄_T_action]
  ring

lemma ψS_eq : ψS = 128 * ((H₄ - H₂) / (H₃ ^ 2) - (H₂ + H₃) / H₄ ^ 2) := by
  ext z
  simp [-nsmul_eq_mul, ψS, ψI_eq, div_sq_slash, H₂_S_action, H₃_S_action, H₄_S_action]
  ring

/-- `ψS` in terms of the weight-10 form `G` and the discriminant: `ψS = -G / (2Δ)`.
This follows from `ψS_eq`, the Jacobi identity `H₂ + H₄ = H₃`, and `Δ = (H₂H₃H₄)² / 256`. -/
theorem ψS_eq_neg_one_half_smul_G_div_disc : ψS = (-1 / 2 : ℂ) • G / Δ := by
  ext z
  have hΔ := Δ_eq_H₂_H₃_H₄ z
  obtain ⟨⟨h₂, h₃⟩, h₄⟩ : (H₂ z ≠ 0 ∧ H₃ z ≠ 0) ∧ H₄ z ≠ 0 := by
    simpa [hΔ, not_or] using ModularForm.discriminant_ne_zero z
  have hJ : H₃ z = H₂ z + H₄ z := (congrFun jacobi_identity z).symm
  rw [hJ] at h₃ hΔ
  rw [ψS_eq, G_eq]
  simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hJ, hΔ]
  field

end eq

section ModularForm

/-! The numerator of `ψS = -G / (2Δ)` is the modular form `G_MF` (see `FG.lean`). Here we write
the numerator of `ψI = G' / (2Δ)` as a modular form of weight `10` and level `Γ(2)`
(Lemma 7.30 in the blueprint). -/

open scoped CongruenceSubgroup

/-- `G' = H₄³ (5H₂² + 5H₂H₄ + 2H₄²)`, the numerator of `ψI = G' / (2Δ)`, as a modular form of
weight `10` and level `Γ(2)`. -/
noncomputable def ψI_num_MF : ModularForm Γ(2) 10 :=
  (H₄_MF.pow 3).mul
    ((5 : ℂ) • H₂_MF.mul H₂_MF + (5 : ℂ) • H₂_MF.mul H₄_MF + (2 : ℂ) • H₄_MF.mul H₄_MF)

@[simp] lemma ψI_num_MF_apply (z : ℍ) : ψI_num_MF z =
    H₄ z ^ 3 * (5 * H₂ z ^ 2 + 5 * (H₂ z * H₄ z) + 2 * H₄ z ^ 2) := by
  rw [ψI_num_MF, coe_mul]
  simp only [coe_mul, coe_pow, FunLike.coe_add, FunLike.coe_smul, H₂_MF_coe, H₄_MF_coe,
    Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-- `ψI = G' / (2Δ)` (Lemma 7.30). -/
lemma ψI_eq_half_mul_div_disc (z : ℍ) : ψI z = 1 / 2 * (ψI_num_MF z / Δ z) := by
  have hΔ := Δ_eq_H₂_H₃_H₄ z
  obtain ⟨⟨h₂, h₃⟩, h₄⟩ : (H₂ z ≠ 0 ∧ H₃ z ≠ 0) ∧ H₄ z ≠ 0 := by
    simpa [hΔ, not_or] using ModularForm.discriminant_ne_zero z
  have hJ : H₃ z = H₂ z + H₄ z := (congrFun jacobi_identity z).symm
  have hψ : ψI z = 128 * ((H₃ z + H₄ z) / H₂ z ^ 2 + (H₄ z - H₂ z) / H₃ z ^ 2) := by
    rw [ψI_eq]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.div_apply, Pi.sub_apply, Pi.pow_apply,
      nsmul_eq_mul]
    norm_num
  rw [hJ] at h₃ hΔ hψ
  rw [hψ, ψI_num_MF_apply, hΔ]
  field_simp
  ring

end ModularForm

section rels

lemma ψS_slash_S : ψS ∣[-2] S = ψI := by
  rw [ψS, ← slash_mul, S_mul_S_eq, slash_neg' _ _ (by decide), slash_one]

lemma ψS_slash_ST : ψS ∣[-2] (S * T) = ψT := by
  rw [slash_mul, ψS_slash_S, ψT]

lemma ψT_slash_T : ψT ∣[-2] T = ψI := by
  simp [-nsmul_eq_mul, ψT, ψI_eq, ← sub_eq_add_neg, div_sq_slash, H₂_T_action, H₃_T_action,
    H₄_T_action]

-- In my thesis, the - sign before ψS is missing. Makes no difference because we bound integrals in
-- absolute value, but point is that this way the Js look even more similar to the Is!
lemma ψS_slash_T : ψS ∣[-2] T = -ψS := by
  ext z
  simp [-nsmul_eq_mul, ψS, ψI_eq, div_sq_slash, H₂_S_action, H₃_S_action, H₄_S_action, H₂_T_action,
    H₃_T_action, H₄_T_action]
  ring

lemma ψT_slash_S : ψT ∣[-2] S = -ψT := by
  ext z
  simp [-nsmul_eq_mul, ψT, ψI_eq, div_sq_slash, H₂_S_action, H₃_S_action, H₄_S_action, H₂_T_action,
    H₃_T_action, H₄_T_action]
  ring

lemma ψI_slash_TS : ψI ∣[-2] (T * S) = -ψT := by
  rw [slash_mul, ← ψT, ψT_slash_S]

lemma ψS_slash_STS : ψS ∣[-2] (S * T * S) = -ψT := by
  rw [slash_mul, ψS_slash_ST, ψT_slash_S]

lemma ψS_slash_TSTS : ψS ∣[-2] (T * S * T * S) = ψT := by
  rw [slash_mul, slash_mul, slash_mul, ψS_slash_T, neg_slash, ψS_slash_S, neg_slash, ← ψT,
    neg_slash, ψT_slash_S, neg_neg]

end rels

open MagicFunction.Parametrisations Set

section eq_of_mem

lemma ψI'_eq_ψI_of_mem {z : ℂ} (hz : 0 < z.im) : ψI' z = ψI ⟨z, hz⟩ := by simp [ψI', hz]

lemma ψS'_eq_ψS_of_mem {z : ℂ} (hz : 0 < z.im) : ψS' z = ψS ⟨z, hz⟩ := by simp [ψS', hz]

lemma ψT'_eq_ψT_of_mem {z : ℂ} (hz : 0 < z.im) : ψT' z = ψT ⟨z, hz⟩ := by simp [ψT', hz]

end eq_of_mem

section slash_explicit

lemma ψS_slash_ST_apply (z : ℍ) : (ψS ∣[-2] (S * T)) z = ψS' (-1 / (z + 1)) * (z + 1) ^ 2 := by
  rw [SL_slash_apply ψS (S * T) z, ← neg_inv_one_add_eq_ST z, ← ψS'_eq_ψS_of_mem]
  congr 1
  rw [denom]
  simp [SpecialLinearGroup.map_apply_coe, Matrix.mul_apply, Fin.sum_univ_two]

lemma ψS_slash_S_apply (z : ℍ) : (ψS ∣[-2] S) z = ψS' (-1 / z) * z ^ 2 := by
  rw [SL_slash_apply ψS S z, ← neg_inv_eq_S z, ← ψS'_eq_ψS_of_mem]
  congr 1
  rw [denom]
  simp [SpecialLinearGroup.map_apply_coe]

/-- `ψT` in terms of `ψS`, on `ℂ`: `ψT z = ψS (-1 / (z + 1)) (z + 1) ^ 2` for `z ∈ ℍ`. -/
lemma ψS_slash_ST_explicit {z : ℂ} (hz : 0 < z.im) :
    ψT' z = ψS' (-1 / (z + 1)) * (z + 1) ^ 2 := by
  rw [ψT'_eq_ψT_of_mem hz, ← ψS_slash_ST, ψS_slash_ST_apply]

/-- `ψI` in terms of `ψS`, on `ℂ`: `ψI z = ψS (-1 / z) z ^ 2` for `z ∈ ℍ`. -/
lemma ψS_slash_S_explicit {z : ℂ} (hz : 0 < z.im) : ψI' z = ψS' (-1 / z) * z ^ 2 := by
  rw [ψI'_eq_ψI_of_mem hz, ← ψS_slash_S, ψS_slash_S_apply]

lemma ψI'_sub_one {z : ℂ} (hz : 0 < z.im) : ψI' (z - 1) = ψT' z := by
  rw [ψT'_def hz, ψI'_def (by simpa using hz), ← ψT_slash_T, modular_slash_T_apply]
  congr 1
  ext
  simp

lemma ψS_slash_TSTS_explicit {z : ℂ} (hz : 0 < z.im) :
    ψT' z = ψS' (-1 / (z - 1)) * (z - 1) ^ 2 := by
  rw [← ψI'_sub_one hz, ψS_slash_S_explicit (by simpa using hz)]

end slash_explicit

section continuity

open UpperHalfPlane

local notation "ℍ₀" => upperHalfPlaneSet

theorem differentiableOn_ψS' : DifferentiableOn ℂ ψS' ℍ₀ := by
  have hG := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo G_MF)
  have hΔ := UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  refine ((hG.div hΔ fun z hz ↦ ?_).const_mul (-1 / 2 : ℂ)).congr fun z hz ↦ ?_
  · simp [Function.comp_apply, ofComplex_apply_of_im_pos hz, ModularForm.discriminant_ne_zero]
  · simp [ψS'_def hz, ψS_eq_neg_one_half_smul_G_div_disc, ofComplex_apply_of_im_pos hz,
      mul_div_assoc]

theorem differentiableOn_ψI' : DifferentiableOn ℂ ψI' ℍ₀ := by
  have hne : ∀ z ∈ ℍ₀, z ≠ 0 := fun z hz ↦ ne_zero ⟨z, hz⟩
  have hS : DifferentiableOn ℂ (fun z ↦ ψS' (-1 / z)) ℍ₀ :=
    differentiableOn_ψS'.comp ((differentiableOn_const _).div differentiableOn_id hne)
      neg_inv_mapsto
  exact (hS.mul (differentiableOn_id.pow 2)).congr fun z hz ↦ ψS_slash_S_explicit hz

theorem differentiableOn_ψT' : DifferentiableOn ℂ ψT' ℍ₀ := by
  have hne : ∀ z ∈ ℍ₀, z + 1 ≠ 0 := fun z hz ↦ ne_zero ⟨z + 1, by simpa using hz⟩
  have hadd : DifferentiableOn ℂ (fun z : ℂ ↦ z + 1) ℍ₀ := by fun_prop
  have hS : DifferentiableOn ℂ (fun z ↦ ψS' (-1 / (z + 1))) ℍ₀ :=
    differentiableOn_ψS'.comp ((differentiableOn_const _).div hadd hne)
      (neg_inv_add_mapsto (by simp))
  exact (hS.mul (hadd.pow 2)).congr fun z hz ↦ ψS_slash_ST_explicit hz

theorem continuousOn_ψS' : ContinuousOn ψS' ℍ₀ := differentiableOn_ψS'.continuousOn

theorem continuousOn_ψI' : ContinuousOn ψI' ℍ₀ := differentiableOn_ψI'.continuousOn

theorem continuousOn_ψT' : ContinuousOn ψT' ℍ₀ := differentiableOn_ψT'.continuousOn

end continuity

section rels_explicit

/- The instances of the two previous lemmas along the contours `zᵢ'` used to define `b`. -/

lemma ψS_slash_ST_explicit₁ {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ψT' (z₁' t) = ψS' (-1 / (z₁' t + 1)) * (z₁' t + 1) ^ 2 :=
  ψS_slash_ST_explicit (im_z₁'_pos ht)

lemma ψS_slash_ST_explicit₂ {t : ℝ} (ht : t ∈ Icc 0 1) :
    ψT' (z₂' t) = ψS' (-1 / (z₂' t + 1)) * (z₂' t + 1) ^ 2 :=
  ψS_slash_ST_explicit (im_z₂'_pos ht)

lemma ψS_slash_ST_explicit₃ {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ψT' (z₃' t) = ψS' (-1 / (z₃' t + 1)) * (z₃' t + 1) ^ 2 :=
  ψS_slash_ST_explicit (im_z₃'_pos ht)

lemma ψS_slash_ST_explicit₄ {t : ℝ} (ht : t ∈ Icc 0 1) :
    ψT' (z₄' t) = ψS' (-1 / (z₄' t + 1)) * (z₄' t + 1) ^ 2 :=
  ψS_slash_ST_explicit (im_z₄'_pos ht)

lemma ψS_slash_S_explicit₅ {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ψI' (z₅' t) = ψS' (-1 / z₅' t) * (z₅' t) ^ 2 :=
  ψS_slash_S_explicit (im_z₅'_pos ht)

end rels_explicit
