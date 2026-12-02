import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the meromorphic continuation and finite-order-at-1 step for the Hasse-Weil
L-function of `E / Q` into three disjoint arithmetic regimes by `j`-invariant:
- `H1`: extra-automorphism CM curves (`E.«j» = 0` or `E.«j» = 1728`), where Hecke's
  CM Grossencharakter L-function yields the continuation directly.
- `H2`: curves with integral `j`-invariant (`E.«j».den = 1`) and `E.«j» ≠ 0`,
  `E.«j» ≠ 1728` (everywhere potentially good reduction without extra automorphisms).
- `H3`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially
  multiplicative reduction at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

/-- Analytic continuation and finite order at `s = 1` for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» = 0 ∨ E.«j» = 1728 →
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

/-- Analytic continuation and finite order at `s = 1` for curves with integral `j`-invariant outside `{0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ≠ 0 → E.«j» ≠ 1728 → E.«j».den = 1 →
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

/-- Analytic continuation and finite order at `s = 1` for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 E _
  by_cases hj0 : E.«j» = 0
  · exact h1 E (Or.inl hj0)
  · by_cases hj1728 : E.«j» = 1728
    · exact h1 E (Or.inr hj1728)
    · by_cases hden : E.«j».den = 1
      · exact h2 E hj0 hj1728 hden
      · exact h3 E hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2
