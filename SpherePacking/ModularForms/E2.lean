/-
Copyright (c) 2024 The Sphere Packing Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing Contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

/-!
# The Eisenstein Series `E₂`

The quasi-modular Eisenstein series `E₂` is Mathlib's `EisensteinSeries.E2`; this file introduces
the notation `E₂` for it and records the pointwise transformation law under `S` used by the
project. Periodicity is Mathlib's `EisensteinSeries.E2_T_smul`, the `q`-expansion is
`EisensteinSeries.E2_eq_tsum_cexp` and the general transformation law is
`EisensteinSeries.E2_slash_action`.
-/

@[expose] public section

open UpperHalfPlane ModularForm
open scoped Real MatrixGroups

/-- Notation for Mathlib's normalised weight `2` Eisenstein series `EisensteinSeries.E2`. -/
notation "E₂" => EisensteinSeries.E2

/-- `E₂` transforms under `S` as `E₂ (-1 / z) = z ^ 2 * (E₂ z + 6 / (π * I * z))`. -/
lemma E₂_S_transform (z : ℍ) :
    E₂ (ModularGroup.S • z) = z ^ 2 * (E₂ z + 6 / (π * Complex.I * z)) := by
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) z
  simp only [SL_slash_apply, ModularGroup.denom_S, Pi.sub_apply, Pi.smul_apply,
    EisensteinSeries.D2_S, riemannZeta_two, smul_eq_mul, zpow_neg] at h
  have hz := ne_zero z
  have hπ : (π : ℂ) ≠ 0 := by simp
  field_simp at h ⊢
  linear_combination Complex.I * h - 6 * z * Complex.I_sq
