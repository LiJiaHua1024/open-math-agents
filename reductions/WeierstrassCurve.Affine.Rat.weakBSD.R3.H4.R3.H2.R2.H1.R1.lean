import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R2.H1
-- Credit: @LiJiaHua1024

/-!
Splits invariance of `WeierstrassCurve.LFunction` under admissible `VariableChange ℚ`
into three disjoint arithmetic regimes by integrality of `E.«j»` and existence of
a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  without a nontrivial rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction
  at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H1_R1

/-- Invariance of `LFunction` under `VariableChange ℚ` for curves with integral `j`-invariant and rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ),
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    (C • E).LFunction = E.LFunction

/-- Invariance of `LFunction` under `VariableChange ℚ` for curves with integral `j`-invariant and no rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ),
    E.«j».den = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    (C • E).LFunction = E.LFunction

/-- Invariance of `LFunction` under `VariableChange ℚ` for curves with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ),
    E.«j».den ≠ 1 →
    (C • E).LFunction = E.LFunction

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2.H1 := by
  intro h1 h2 h3 E _ C
  classical
  by_cases hj : E.«j».den = 1
  · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E C hj h2t
    · exact h2 E C hj h2t
  · exact h3 E C hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H1_R1
