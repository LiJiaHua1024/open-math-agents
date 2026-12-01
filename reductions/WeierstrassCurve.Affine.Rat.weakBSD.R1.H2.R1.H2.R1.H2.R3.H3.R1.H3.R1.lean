import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H3.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the construction of `a` linearly independent rational points in the odd
higher-order analytic rank regime (`a ≥ 3`, odd) into three disjoint regimes:
- `H1`: analytic rank `a = 3`.
- `H2`: odd analytic rank `a ≥ 5` with integral `j`-invariant (`E.«j».den = 1`,
  everywhere potentially good reduction).
- `H3`: odd analytic rank `a ≥ 5` with non-integral `j`-invariant (`E.«j».den ≠ 1`,
  potentially multiplicative reduction at some prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1_H3_R1

open WeierstrassCurve

/-- Analytic rank 3 case: constructing three linearly independent rational points. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  a = 3 → ∃ v : Fin a → E.Point, LinearIndependent ℤ v

/-- Higher odd analytic rank (`a ≥ 5`) for curves with integral `j`-invariant. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  5 ≤ a → Odd a → E.«j».den = 1 → ∃ v : Fin a → E.Point, LinearIndependent ℤ v

/-- Higher odd analytic rank (`a ≥ 5`) for curves with non-integral `j`-invariant. -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  5 ≤ a → Odd a → E.«j».den ≠ 1 → ∃ v : Fin a → E.Point, LinearIndependent ℤ v

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1.H3 := by
  intro hr3 hgood hmult E _ L a hL ha ha3 hodd
  by_cases h3 : a = 3
  · exact hr3 E L a hL ha h3
  · have ha5 : 5 ≤ a := by
      rcases hodd with ⟨k, rfl⟩
      omega
    by_cases hj : E.«j».den = 1
    · exact hgood E L a hL ha ha5 hodd hj
    · exact hmult E L a hL ha ha5 hodd hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1_H3_R1
