import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the construction of `a` linearly independent rational points in the even
higher-order analytic rank regime (`a ≥ 2`, even) into three disjoint regimes:
- `H1`: analytic rank `a = 2`.
- `H2`: even analytic rank `a ≥ 4` with integral `j`-invariant (`E.«j».den = 1`,
  everywhere potentially good reduction).
- `H3`: even analytic rank `a ≥ 4` with non-integral `j`-invariant (`E.«j».den ≠ 1`,
  potentially multiplicative reduction at some prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1_H2_R1

open WeierstrassCurve

/-- Analytic rank 2 case: constructing two linearly independent rational points. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  a = 2 → ∃ v : Fin a → E.Point, LinearIndependent ℤ v

/-- Higher even analytic rank (`a ≥ 4`) for curves with integral `j`-invariant. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  4 ≤ a → Even a → E.«j».den = 1 → ∃ v : Fin a → E.Point, LinearIndependent ℤ v

/-- Higher even analytic rank (`a ≥ 4`) for curves with non-integral `j`-invariant. -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  4 ≤ a → Even a → E.«j».den ≠ 1 → ∃ v : Fin a → E.Point, LinearIndependent ℤ v

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1.H2 := by
  intro hr2 hgood hmult E _ L a hL ha ha2 heven
  by_cases h2 : a = 2
  · exact hr2 E L a hL ha h2
  · have ha4 : 4 ≤ a := by
      rcases heven with ⟨k, rfl⟩
      omega
    by_cases hj : E.«j».den = 1
    · exact hgood E L a hL ha ha4 heven hj
    · exact hmult E L a hL ha ha4 heven hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1_H2_R1
