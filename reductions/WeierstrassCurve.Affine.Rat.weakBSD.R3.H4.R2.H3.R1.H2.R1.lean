import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the Mordell-Weil finite-generation hypothesis (`Module.Finite ℤ E.Point`)
for elliptic curves `E` over `ℚ` into three disjoint arithmetic regimes by rational
2-torsion and integrality of the `j`-invariant (`E.«j».den = 1`):
H1: curves with a nontrivial rational 2-torsion point
    (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), where 2-isogeny descent applies;
H2: curves with trivial rational 2-torsion and integral `j`-invariant
    (`E.«j».den = 1`, everywhere potentially good reduction);
H3: curves with trivial rational 2-torsion and non-integral `j`-invariant
    (`E.«j».den ≠ 1`, potentially multiplicative reduction at some prime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H2_R1

/-- Finite generation of `E(ℚ)` for elliptic curves with a nontrivial rational
2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Module.Finite ℤ E.Point

/-- Finite generation of `E(ℚ)` for elliptic curves with trivial rational
2-torsion and integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    Module.Finite ℤ E.Point

/-- Finite generation of `E(ℚ)` for elliptic curves with trivial rational
2-torsion and non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    Module.Finite ℤ E.Point

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1.H2 := by
  intro h1 h2 h3 E _
  classical
  by_cases h2tor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E h2tor
  · by_cases hj : E.«j».den = 1
    · exact h2 E h2tor hj
    · exact h3 E h2tor hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H2_R1
