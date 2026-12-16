module

public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic

/-!
# Extended Non-Negative Reals

Auxiliary lemmas about `ℝ≥0∞`.
-/

@[expose] public section

open ENNReal Filter Topology

-- `ENNReal.Tendsto.rpow` is now mathlib's `Filter.Tendsto.ennrpow_const`.

theorem ENNReal.div_div_div_cancel_left {a b c : ENNReal} (ha : a ≠ 0) (ha' : a ≠ ⊤) :
    (a / b) / (a / c) = c / b := by
  simp_rw [div_eq_mul_inv a]
  rw [ENNReal.mul_div_mul_left _ _ ha ha', div_eq_mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
