import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits evenness of the `F_2`-dimension of the infinitely 2-divisible 2-torsion
subgroup of `Sha(E)` (cardinality `4 ^ k`) into three disjoint arithmetic regimes
by integrality of `E.«j»` and existence of a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`) with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`) without a nontrivial rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction
  at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H2_R1

open WeierstrassCurve

/-- Power-of-four cardinality of the infinitely 2-divisible 2-torsion subgroup of `Sha(E)`
for curves with integral `j`-invariant and a nontrivial rational 2-torsion point. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  E.«j».den = 1 →
  (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
  ∃ k : ℕ, Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x} = 4 ^ k

/-- Power-of-four cardinality of the infinitely 2-divisible 2-torsion subgroup of `Sha(E)`
for curves with integral `j`-invariant and no nontrivial rational 2-torsion point. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  E.«j».den = 1 →
  (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
  ∃ k : ℕ, Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x} = 4 ^ k

/-- Power-of-four cardinality of the infinitely 2-divisible 2-torsion subgroup of `Sha(E)`
for curves with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  E.«j».den ≠ 1 →
  ∃ k : ℕ, Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x} = 4 ^ k

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1.H2 := by
  intro h1 h2 h3 E _
  by_cases hj : E.«j».den = 1
  · by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E hj ht
    · exact h2 E hj ht
  · exact h3 E hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H2_R1
