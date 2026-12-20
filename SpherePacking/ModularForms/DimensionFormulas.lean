module

public import Mathlib.NumberTheory.ModularForms.QExpansion

import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import SpherePacking.ForMathlib.Cusps

/-!
# Dimension formulas for level-one modular forms

Mathlib (≥ v4.30.0) proves the level-one dimension formulas in
`Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula`
(`ModularForm.dimension_level_one`, the rank lemmas for small weights, and
`CuspForm.discriminantEquiv`) and the identity `Δ = (E₄³ - E₆²) / 1728` in
`Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing`. Those results are stated for the
subgroup `𝒮ℒ`; this file transports the vanishing of low-weight cusp forms to the `Γ(1)`-indexed
spaces used here (`CongruenceSubgroup.Gamma_one_coe_eq_SL`), and provides the constructor
`cuspFormOfSIFTendstoZero` for the cusp forms it is applied to.

The submodule of cusp forms and the predicate `ModularForm.IsCuspForm` are Mathlib's
(`Mathlib.NumberTheory.ModularForms.CuspFormSubmodule`).
-/

@[expose] public section

open ModularForm hiding E₄ E₆
open EisensteinSeries UpperHalfPlane TopologicalSpace Set MeasureTheory intervalIntegral
  Metric Filter Function Complex MatrixGroups SlashInvariantFormClass ModularFormClass

open scoped Interval Real NNReal ENNReal Topology BigOperators Nat
  Real MatrixGroups CongruenceSubgroup Manifold

noncomputable section

/-- `Module.rank` of a `CuspForm` space is invariant under equality of the underlying subgroup.
Bridges the project's `Γ(1)`-indexed spaces to mathlib's `𝒮ℒ`-indexed level-one dimension lemmas
(`𝒮ℒ = (mapGL ℝ).range = ↑Γ(1)`, via `CongruenceSubgroup.Gamma_one_coe_eq_SL`). -/
private lemma rank_cuspForm_congr {k : ℤ} {G₁ G₂ : Subgroup (GL (Fin 2) ℝ)}
    [G₁.HasDetOne] [G₂.HasDetOne] (h : G₁ = G₂) :
    Module.rank ℂ (CuspForm G₁ k) = Module.rank ℂ (CuspForm G₂ k) := by
  subst h; rfl

lemma cuspform_weight_lt_12_zero (k : ℤ) (hk : k < 12) : Module.rank ℂ (CuspForm Γ(1) k) = 0 :=
  (rank_cuspForm_congr CongruenceSubgroup.Gamma_one_coe_eq_SL).trans
    (CuspForm.rank_eq_zero_of_weight_lt_twelve hk)

/-- Build a `CuspForm` from a `SlashInvariantForm` that is holomorphic and tends to 0. -/
def cuspFormOfSIFTendstoZero {k : ℤ} (f_SIF : SlashInvariantForm Γ(1) k)
    (h_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f_SIF.toFun)
    (h_zero : Tendsto f_SIF.toFun atImInfty (𝓝 0)) : CuspForm Γ(1) k where
  toSlashInvariantForm := f_SIF
  holo' := h_mdiff
  zero_at_cusps' hc := by
    apply zero_at_cusps_of_zero_at_infty hc
    intro A ⟨A', hA'⟩
    rw [f_SIF.slash_action_eq' A ⟨A', CongruenceSubgroup.mem_Gamma_one A', hA'⟩]
    exact h_zero

lemma dim_gen_cong_levels (k : ℤ) (Γ : Subgroup SL(2, ℤ)) (hΓ : Subgroup.index Γ ≠ 0) :
    FiniteDimensional ℂ (ModularForm Γ k) := by sorry
--use the norm to turn it into a level one question.
