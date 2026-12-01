import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the bounded 2-primary Tate-Shafarevich exponent for rational elliptic curves with
unique rational 2-torsion (and nonsquare `B`) into three disjoint reduction-type regimes
by the `j`-invariant `E.«j»`:
- `H1`: extra-automorphism CM curves (`E.«j» = 0 ∨ E.«j» = 1728`).
- `H2`: everywhere potentially good reduction outside `j ∈ {0, 1728}` (`E.«j».den = 1`).
- `H3`: potentially multiplicative reduction at some prime (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Bounded 2-primary Sha exponent for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (r : ℚ),
    r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0 →
    (E.«j» = 0 ∨ E.«j» = 1728) →
    let A := 3*r + E.b₂/4
    let B := 3*r^2 + (E.b₂/2)*r + E.b₄/2
    B ≠ 0 → ¬ IsSquare (A^2 - 4*B) → ¬ IsSquare B →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

/-- Bounded 2-primary Sha exponent for curves with everywhere potentially good reduction outside `j ∈ {0, 1728}`. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (r : ℚ),
    r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0 →
    (E.«j» ≠ 0 ∧ E.«j» ≠ 1728 ∧ E.«j».den = 1) →
    let A := 3*r + E.b₂/4
    let B := 3*r^2 + (E.b₂/2)*r + E.b₄/2
    B ≠ 0 → ¬ IsSquare (A^2 - 4*B) → ¬ IsSquare B →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

/-- Bounded 2-primary Sha exponent for curves with potentially multiplicative reduction (`E.«j».den ≠ 1`). -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (r : ℚ),
    r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0 →
    E.«j».den ≠ 1 →
    let A := 3*r + E.b₂/4
    let B := 3*r^2 + (E.b₂/2)*r + E.b₄/2
    B ≠ 0 → ¬ IsSquare (A^2 - 4*B) → ¬ IsSquare B →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1.H2 := by
  intro hcm hgood hmult E _ r hr
  by_cases hj0 : E.«j» = 0
  · exact hcm E r hr (Or.inl hj0)
  · by_cases hj1728 : E.«j» = 1728
    · exact hcm E r hr (Or.inr hj1728)
    · by_cases hden : E.«j».den = 1
      · exact hgood E r hr ⟨hj0, hj1728, hden⟩
      · exact hmult E r hr hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1
