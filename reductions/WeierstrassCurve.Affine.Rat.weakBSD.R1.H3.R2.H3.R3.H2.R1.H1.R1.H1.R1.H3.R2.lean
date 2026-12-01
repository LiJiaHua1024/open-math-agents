import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits corank-one central vanishing (`A 1 = 0`) for elliptic curves with rational 2-torsion
into three disjoint reduction-type regimes by `E.«j»`:
- `H1`: extra-automorphism CM curves (`E.«j» = 0 ∨ E.«j» = 1728`).
- `H2`: everywhere potentially good reduction outside `j ∈ {0, 1728}` (`E.«j».den = 1`).
- `H3`: potentially multiplicative reduction at some prime (`E.«j».den ≠ 1`).
-/

open Filter WeierstrassCurve
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H3_R2

/-- Corank-one central vanishing for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    (E.«j» = 0 ∨ E.«j» = 1728) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V)
    c = 1 → ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → A 1 = 0

/-- Corank-one central vanishing for curves with everywhere potentially good reduction and `j ∉ {0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    (E.«j» ≠ 0 ∧ E.«j» ≠ 1728 ∧ E.«j».den = 1) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V)
    c = 1 → ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → A 1 = 0

/-- Corank-one central vanishing for curves with potentially multiplicative reduction (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V)
    c = 1 → ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → A 1 = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1.H3 := by
  intro hcm hgood hmult E _ L hL hP
  by_cases hj0 : E.«j» = 0
  · exact hcm E L hL hP (Or.inl hj0)
  · by_cases hj1728 : E.«j» = 1728
    · exact hcm E L hL hP (Or.inr hj1728)
    · by_cases hden : E.«j».den = 1
      · exact hgood E L hL hP ⟨hj0, hj1728, hden⟩
      · exact hmult E L hL hP hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H3_R2
