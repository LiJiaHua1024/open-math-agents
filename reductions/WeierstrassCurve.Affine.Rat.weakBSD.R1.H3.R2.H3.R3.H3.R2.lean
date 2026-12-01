import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H3
-- Credit: @LiJiaHua1024

/-!
Splits the bounded-exponent property for the 2-primary Tate-Shafarevich group
of an elliptic curve `E / ℚ` into three disjoint arithmetic regimes by rational
2-torsion and integrality of the `j`-invariant:
- `H1`: curves with a nontrivial rational 2-torsion point and integral
  `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction).
- `H2`: curves with a nontrivial rational 2-torsion point and non-integral
  `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction at some prime).
- `H3`: curves without a nontrivial rational 2-torsion point.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R2

/-- Bounded 2-primary exponent of `Ш(E/ℚ)` for curves with rational 2-torsion and integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∃ b : ℕ, ∀ x : E.tateShafarevich, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0

/-- Bounded 2-primary exponent of `Ш(E/ℚ)` for curves with rational 2-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∃ b : ℕ, ∀ x : E.tateShafarevich, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0

/-- Bounded 2-primary exponent of `Ш(E/ℚ)` for curves without nontrivial rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ¬ (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ b : ℕ, ∀ x : E.tateShafarevich, (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) →
      (2 ^ b : ℕ) • x = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3.H3 := by
  classical
  intro h1 h2 h3 E _
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · by_cases hj : E.«j».den = 1
    · exact h1 E ht hj
    · exact h2 E ht hj
  · exact h3 E ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R2
