import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H1.R1.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the entire analytic continuation and global functional equation of the
completed Hasse-Weil L-function of `E / Q` into three disjoint arithmetic regimes
by `j`-invariant:
- `H1`: extra-automorphism CM curves (`E.«j» = 0` or `E.«j» = 1728`), handled by
  Hecke's CM Grossencharakter L-functions.
- `H2`: curves with integral `j`-invariant outside `{0, 1728}` (`E.«j».den = 1`),
  which have everywhere potentially good reduction.
- `H3`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`), which have
  potentially multiplicative reduction at some finite prime.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1_H1_R2

open Filter
open scoped Topology

/-- Entire continuation and global functional equation for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    E.«j» = 0 ∨ E.«j» = 1728 →
    ∃ (F Λ : ℂ → ℂ) (N : ℕ) (ε : ℂ), HasseWeil.HasAnalyticContinuation E F ∧
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧ Differentiable ℂ Λ ∧
      (∀ z, Λ (2 - z) = ε * Λ z) ∧
      ∀ z : ℂ, 0 < z.«re» →
        Λ z = Complex.«exp» (Complex.«log» (N : ℂ) * (z / 2)) * (Complex.Gammaℂ z / 2) * F z

/-- Entire continuation and global functional equation for curves with integral `j`-invariant outside `{0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    E.«j» ≠ 0 → E.«j» ≠ 1728 → E.«j».den = 1 →
    ∃ (F Λ : ℂ → ℂ) (N : ℕ) (ε : ℂ), HasseWeil.HasAnalyticContinuation E F ∧
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧ Differentiable ℂ Λ ∧
      (∀ z, Λ (2 - z) = ε * Λ z) ∧
      ∀ z : ℂ, 0 < z.«re» →
        Λ z = Complex.«exp» (Complex.«log» (N : ℂ) * (z / 2)) * (Complex.Gammaℂ z / 2) * F z

/-- Entire continuation and global functional equation for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ (F Λ : ℂ → ℂ) (N : ℕ) (ε : ℂ), HasseWeil.HasAnalyticContinuation E F ∧
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧ Differentiable ℂ Λ ∧
      (∀ z, Λ (2 - z) = ε * Λ z) ∧
      ∀ z : ℂ, 0 < z.«re» →
        Λ z = Complex.«exp» (Complex.«log» (N : ℂ) * (z / 2)) * (Complex.Gammaℂ z / 2) * F z

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 E _
  by_cases hj0 : E.«j» = 0
  · exact h1 E (Or.inl hj0)
  · by_cases hj1728 : E.«j» = 1728
    · exact h1 E (Or.inr hj1728)
    · by_cases hden : E.«j».den = 1
      · exact h2 E hj0 hj1728 hden
      · exact h3 E hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1_H1_R2
