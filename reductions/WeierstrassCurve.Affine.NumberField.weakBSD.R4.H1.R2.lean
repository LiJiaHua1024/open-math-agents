import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R2 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1
-- Credit: @LiJiaHua1024

/-!
# Hasse-Weil meromorphic continuation split by number field signature

Splits `WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1` (Hasse-Weil meromorphic
continuation over every `Type 0` number field) along the natural arithmetic
classification of number fields:

- `H1`: totally real number fields (`NumberField.IsTotallyReal K`), where meromorphic
  continuation follows from potential modularity (Taylor; Barnet-Lamb-Gee-Geraghty-Taylor).
- `H2`: CM number fields (`NumberField.IsCMField K`), where meromorphic continuation
  follows from potential automorphy over CM fields (Allen et al.).
- `H3`: remaining mixed-signature number fields (neither totally real nor CM), which
  isolate the genuinely open arithmetic frontier (for example non-CM elliptic curves over
  cubic fields of mixed signature).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R2

open HasseWeil NumberField

/-- Hasse-Weil meromorphic continuation over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

/-- Hasse-Weil meromorphic continuation over mixed-signature (non-totally-real, non-CM) fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H1 := by
  intro hReal hCM hMixed K _ _ _ E _
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hReal K E
  by_cases hc : IsCMField K
  · let := hc
    exact hCM K E
  exact hMixed K E hr hc

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R2
