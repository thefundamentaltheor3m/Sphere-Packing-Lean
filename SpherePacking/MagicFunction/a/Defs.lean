/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
module

public import SpherePacking.MagicFunction.IntegralParametrisations
public import SpherePacking.MagicFunction.a.Phi

/-!
# The Function `a`: definitions

This file defines Viazovska's function `a` via its integral representations: the complex
integrands `Φⱼ'`, their restrictions `Φⱼ` to the contours, the integrals `Iⱼ'Complex` and
`a'Complex` as functions of a complex variable, their restrictions `Iⱼ'` and `a'` to the real line,
and the radial functions `Iⱼ` and `a` on `ℝ⁸`.

The parameter `s` of the integrands is complex: the integrals make sense for complex `s`, and
`a'Complex` is the function to which analytic continuation arguments apply. The real-variable
versions are what the Schwartz theory and the radial functions use; they agree with the complex
ones by `rfl`.

The bundled Schwartz versions of these functions are defined in
`SpherePacking.MagicFunction.a.Schwartz`, since they depend on proofs of smoothness and decay.
-/

@[expose] public section

local notation "V" => EuclideanSpace ℝ (Fin 8)

open Set Complex Real MagicFunction.Parametrisations
open scoped UpperHalfPlane

noncomputable section Integrands

variable (s : ℂ)

namespace MagicFunction.a.ComplexIntegrands

def Φ₁' : ℂ → ℂ := fun z ↦ φ₀'' (-1 / (z + 1)) * (z + 1) ^ 2 * cexp (π * I * s * (z : ℂ))

def Φ₂' : ℂ → ℂ := fun z ↦ φ₀'' (-1 / (z + 1)) * (z + 1) ^ 2 * cexp (π * I * s * (z : ℂ))

def Φ₃' : ℂ → ℂ := fun z ↦ φ₀'' (-1 / (z - 1)) * (z - 1) ^ 2 * cexp (π * I * s * (z : ℂ))

def Φ₄' : ℂ → ℂ := fun z ↦ φ₀'' (-1 / (z - 1)) * (z - 1) ^ 2 * cexp (π * I * s * (z : ℂ))

def Φ₅' : ℂ → ℂ := fun z ↦ φ₀'' (-1 / z) * z ^ 2 * cexp (π * I * s * (z : ℂ))

def Φ₆' : ℂ → ℂ := fun z ↦ φ₀'' (z) * cexp (π * I * s * (z : ℂ))

end MagicFunction.a.ComplexIntegrands

namespace MagicFunction.a.RealIntegrands

open MagicFunction.a.ComplexIntegrands

def Φ₁ : ℝ → ℂ := fun t ↦ I * Φ₁' s (z₁' t)

def Φ₂ : ℝ → ℂ := fun t ↦ Φ₂' s (z₂' t)

def Φ₃ : ℝ → ℂ := fun t ↦ I * Φ₃' s (z₃' t)

def Φ₄ : ℝ → ℂ := fun t ↦ -1 * Φ₄' s (z₄' t)

def Φ₅ : ℝ → ℂ := fun t ↦ I * Φ₅' s (z₅' t)

def Φ₆ : ℝ → ℂ := fun t ↦ I * Φ₆' s (z₆' t)

end MagicFunction.a.RealIntegrands

end Integrands

namespace MagicFunction.a.ComplexIntegrals

noncomputable section Complex_Input

open MagicFunction.a.RealIntegrands

def I₁'Complex : ℂ → ℂ := fun s ↦ ∫ t in (0 : ℝ)..1, Φ₁ s t

def I₂'Complex : ℂ → ℂ := fun s ↦ ∫ t in (0 : ℝ)..1, Φ₂ s t

def I₃'Complex : ℂ → ℂ := fun s ↦ ∫ t in (0 : ℝ)..1, Φ₃ s t

def I₄'Complex : ℂ → ℂ := fun s ↦ ∫ t in (0 : ℝ)..1, Φ₄ s t

def I₅'Complex : ℂ → ℂ := fun s ↦ -2 * ∫ t in (0 : ℝ)..1, Φ₅ s t

def I₆'Complex : ℂ → ℂ := fun s ↦ 2 * ∫ t in Ici (1 : ℝ), Φ₆ s t

/-- The extension of `a'` to a complex variable, defined by the same contour integrals. -/
def a'Complex : ℂ → ℂ := fun s ↦
  I₁'Complex s + I₂'Complex s + I₃'Complex s + I₄'Complex s + I₅'Complex s + I₆'Complex s

end Complex_Input

end MagicFunction.a.ComplexIntegrals

namespace MagicFunction.a.RealIntegrals

noncomputable section Real_Input

open MagicFunction.a.ComplexIntegrals

def I₁' : ℝ → ℂ := fun s ↦ I₁'Complex s

def I₂' : ℝ → ℂ := fun s ↦ I₂'Complex s

def I₃' : ℝ → ℂ := fun s ↦ I₃'Complex s

def I₄' : ℝ → ℂ := fun s ↦ I₄'Complex s

def I₅' : ℝ → ℂ := fun s ↦ I₅'Complex s

def I₆' : ℝ → ℂ := fun s ↦ I₆'Complex s

def a' : ℝ → ℂ := fun s ↦ I₁' s + I₂' s + I₃' s + I₄' s + I₅' s + I₆' s

end Real_Input

end MagicFunction.a.RealIntegrals

open MagicFunction.a.RealIntegrals

namespace MagicFunction.a.RadialFunctions

noncomputable section Vector_Input

def I₁ : V → ℂ := fun x ↦ I₁' (‖x‖ ^ 2)

def I₂ : V → ℂ := fun x ↦ I₂' (‖x‖ ^ 2)

def I₃ : V → ℂ := fun x ↦ I₃' (‖x‖ ^ 2)

def I₄ : V → ℂ := fun x ↦ I₄' (‖x‖ ^ 2)

def I₅ : V → ℂ := fun x ↦ I₅' (‖x‖ ^ 2)

def I₆ : V → ℂ := fun x ↦ I₆' (‖x‖ ^ 2)

def a : V → ℂ := fun x ↦ a' (‖x‖ ^ 2)

end Vector_Input

end MagicFunction.a.RadialFunctions
