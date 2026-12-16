/-
Copyright (c) 2024 The Sphere Packing Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing Contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import SpherePacking.ModularForms.Eisenstein

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import SpherePacking.ForMathlib.AtImInfty
import SpherePacking.ModularForms.E2

/-!
# Asymptotic Behavior of Eisenstein Series

This file establishes the asymptotic behavior of Eisenstein series and of Serre derivatives as
`z → i∞`. (`E₂ → 1` is Mathlib's `EisensteinSeries.tendsto_E2_atImInfty`.)

## Main results

* `E₂_sub_one_isBigO_exp` : `E₂ - 1 = O(exp(-2π im z))` at `i∞`
* `E₄_tendsto_one_atImInfty`, `E₆_tendsto_one_atImInfty` : `E₄, E₆ → 1` at `i∞`
* `serreDerivative_tendsto_of_tendsto` : the limit of `∂ₖ f` at `i∞` from that of `f`
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm hiding E₄ E₆
open Real Complex CongruenceSubgroup Filter SlashInvariantFormClass ModularFormClass

open scoped Manifold MatrixGroups
open Derivative

noncomputable section

/-! ## Limits of Eisenstein series at infinity -/

/-- E₂ - 1 = O(exp(-2π·Im z)) at infinity. -/
lemma E₂_sub_one_isBigO_exp : (fun z : ℍ => E₂ z - 1) =O[atImInfty]
    fun z => Real.exp (-(2 * π) * z.im) := by
  have h := exp_decay_sub_atImInfty one_pos EisensteinSeries.E2_periodic
    E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2
  simpa [neg_mul, show valueAtInfty E₂ = 1 from
    EisensteinSeries.tendsto_E2_atImInfty.limUnder_eq] using h

/-- E₄ → 1 at i∞. -/
lemma E₄_tendsto_one_atImInfty : Filter.Tendsto E₄.toFun atImInfty (nhds 1) :=
  EisensteinSeries.tendsto_E_atImInfty

/-- E₆ → 1 at i∞. -/
lemma E₆_tendsto_one_atImInfty : Filter.Tendsto E₆.toFun atImInfty (nhds 1) :=
  EisensteinSeries.tendsto_E_atImInfty

/-! ## Boundedness lemmas -/

/-- E₄ is bounded at infinity (as a modular form). -/
lemma E₄_isBoundedAtImInfty : IsBoundedAtImInfty E₄.toFun :=
  ModularFormClass.bdd_at_infty E₄

/-- E₆ is bounded at infinity (as a modular form). -/
lemma E₆_isBoundedAtImInfty : IsBoundedAtImInfty E₆.toFun :=
  ModularFormClass.bdd_at_infty E₆

/-! ## Limit of the Serre derivative at infinity -/

/-- General limit: if `f → c` at i∞ and f is holomorphic and bounded, then `∂ₖ f → -k*c/12`.

This is the continuous mapping theorem applied to `∂ₖ f = D f - (k/12) * E₂ * f`:
- D f → 0 (Cauchy estimate from boundedness)
- E₂ → 1
- f → c
Therefore `∂ₖ f → 0 - (k/12) * 1 * c = -k*c/12`. -/
lemma serreDerivative_tendsto_of_tendsto (k : ℤ) (f : ℍ → ℂ) (c : ℂ)
    (hf_holo : MDiff f) (hf_bdd : IsBoundedAtImInfty f)
    (hf_lim : Filter.Tendsto f atImInfty (nhds c)) :
    Filter.Tendsto (serreDerivative k f) atImInfty (nhds (-(k : ℂ) * c / 12)) := by
  rw [show serreDerivative k f = fun z => D f z - (k : ℂ) * 12⁻¹ * E₂ z * f z from
    serreDerivative_eq k f, show -(k : ℂ) * c / 12 = 0 - (k : ℂ) * 12⁻¹ * 1 * c by ring]
  exact Filter.Tendsto.sub (isZeroAtImInfty_normalizedDerivOfComplex hf_holo hf_bdd)
    ((tendsto_const_nhds.mul EisensteinSeries.tendsto_E2_atImInfty).mul hf_lim)

/-- Special case: if `f → 1` at i∞, then `∂ₖ f → -k/12`. -/
lemma serreDerivative_tendsto_neg_k_div_12 (k : ℤ) (f : ℍ → ℂ)
    (hf_holo : MDiff f) (hf_bdd : IsBoundedAtImInfty f)
    (hf_lim : Filter.Tendsto f atImInfty (nhds 1)) :
    Filter.Tendsto (serreDerivative k f) atImInfty (nhds (-(k : ℂ) / 12)) := by
  simpa using serreDerivative_tendsto_of_tendsto k f 1 hf_holo hf_bdd hf_lim

/-- Special case: if `f → 0` at i∞, then `∂ₖ f → 0`. -/
lemma serreDerivative_tendsto_zero_of_tendsto_zero (k : ℤ) (f : ℍ → ℂ)
    (hf_holo : MDiff f) (hf_bdd : IsBoundedAtImInfty f)
    (hf_lim : Filter.Tendsto f atImInfty (nhds 0)) :
    Filter.Tendsto (serreDerivative k f) atImInfty (nhds 0) := by
  simpa using serreDerivative_tendsto_of_tendsto k f 0 hf_holo hf_bdd hf_lim
