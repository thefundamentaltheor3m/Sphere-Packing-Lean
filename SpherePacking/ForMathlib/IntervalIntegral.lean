/-
Copyright (c) 2026 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace intervalIntegral

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {a b c d : ℝ} {f g : ℝ → E} {μ : Measure ℝ}

theorem sum_fin_integral_adjacent_intervals {n : ℕ} {a : Fin (n + 1) → ℝ}
    (hint : ∀ k : Fin n, IntervalIntegrable f μ (a k.castSucc) (a k.succ)) :
    ∑ k : Fin n,
      ∫ x in a k.castSucc..a k.succ, f x ∂μ = ∫ x in (a 0)..(a <| Fin.last n), f x ∂μ := by
  rw [Finset.sum_fin_eq_sum_range]
  let b : ℕ → ℝ := fun x ↦ if h : x < n + 1 then a ⟨x, h⟩ else a <| Fin.last n
  have hbcastSucc : ∀ (k : ℕ) (hk : k < n), b k = a (⟨k, hk⟩ : Fin n).castSucc := by
    intro k hk
    rw [show b k = a ⟨k, Nat.lt_add_right 1 hk⟩ by grind]
    congr
  have hbsucc : ∀ (k : ℕ) (hk : k < n), b (k + 1) = a (⟨k, hk⟩ : Fin n).succ := by grind
  have hbgt' : ∀ (k : ℕ), n ≤ k → b k = b (k + 1) := by grind
  calc
  _ = ∑ i ∈ Finset.range n, ∫ (x : ℝ) in (b i)..(b <| i + 1), f x ∂μ := by
    congr
    ext k
    by_cases hk : k < n
    · grind
    · simp [hk, ↓reduceDIte, hbgt' k (not_lt.mp hk)]
  _ = _ := by
    rw [sum_integral_adjacent_intervals (a := b)]
    · grind
    · intro k hk
      rw [hbcastSucc k hk, hbsucc k hk]
      exact hint ⟨k, hk⟩

end intervalIntegral
