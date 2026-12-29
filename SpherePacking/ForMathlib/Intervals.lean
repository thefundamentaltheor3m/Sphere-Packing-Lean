/-
Copyright (c) 2026 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
module

public import Mathlib.Algebra.BigOperators.Intervals

import Mathlib.Data.Fintype.BigOperators

/-! # Telescoping Products/Sums

Meant for Mathlib.Algebra.BigOperators.Intervals.

Second import is a private import in the upstream file. This lemma would add no imports upstream.

Could possibly also try and make the docstrings a bit clearer for the various telescoping lemmas.
-/

@[expose] public section

open Finset

variable {M : Type*}

/-- Telescopic product over `Fin`. -/
@[to_additive /-- Telescopic sum over `Fin`. -/]
lemma Fin.prod_div [CommGroup M] {n : ℕ} (f : Fin (n + 1) → M) :
    ∏ (i : Fin n), (f i.succ / f i.castSucc) = f (Fin.last n) / f 0 := by
  rw [← prod_ite_mem_eq, prod_fin_eq_prod_range]
  convert prod_range_div
    (fun i ↦ if hi : i < n + 1 then f ⟨i, hi⟩ else 1) (Fin.last n) using 1 with k hk
  · exact prod_congr_of_eq_on_inter (by grind) (by grind) (by simp_all; grind)
  · grind
