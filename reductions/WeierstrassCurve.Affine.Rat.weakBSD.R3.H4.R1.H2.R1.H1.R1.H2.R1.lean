import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits evenness of the 2-divisible Tate-Shafarevich corank for elliptic curves `E / Q`
into three disjoint arithmetic regimes by integrality of `E.«j»` and existence of a
nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  without a nontrivial rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction
  at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1_H2_R1

/-- Evenness of the 2-divisible Sha corank for curves with integral `j`-invariant and rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    Even (Nat.log 2 (Nat.card V))

/-- Evenness of the 2-divisible Sha corank for curves with integral `j`-invariant and no rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    Even (Nat.log 2 (Nat.card V))

/-- Evenness of the 2-divisible Sha corank for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    Even (Nat.log 2 (Nat.card V))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 E _
  dsimp only
  by_cases hj : E.«j».den = 1
  · by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E hj htor
    · exact h2 E hj htor
  · exact h3 E hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1_H2_R1
