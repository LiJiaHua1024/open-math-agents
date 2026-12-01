import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits modularity for elliptic curves `E / Q` into three disjoint arithmetic regimes
by integrality of `E.«j»` and existence of a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  without a nontrivial rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction
  at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1_H1_R1

/-- Modularity for elliptic curves over `Q` with integral `j`-invariant and rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity for elliptic curves over `Q` with integral `j`-invariant and no rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity for elliptic curves over `Q` with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 E _
  by_cases hj : E.«j».den = 1
  · by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E hj htor
    · exact h2 E hj htor
  · exact h3 E hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1_H1_R1
