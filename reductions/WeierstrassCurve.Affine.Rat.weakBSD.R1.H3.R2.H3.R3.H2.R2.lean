import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits the BSD rank equality for elliptic curves over `ℚ` with a meromorphic continuation `L`
into four disjoint arithmetic regimes by integrality of the `j`-invariant (`E.«j».den = 1`,
everywhere potentially good reduction) and existence of a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`) with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`) with trivial rational 2-torsion.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with a nontrivial rational 2-torsion point.
- `H4`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with trivial rational 2-torsion.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R2

/-- BSD rank equality for curves with integral `j`-invariant and a rational 2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

/-- BSD rank equality for curves with integral `j`-invariant and trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

/-- BSD rank equality for curves with non-integral `j`-invariant and a rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

/-- BSD rank equality for curves with non-integral `j`-invariant and trivial rational 2-torsion. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3.H2 := by
  intro h1 h2 h3 h4 E hE L hL
  classical
  by_cases hj : E.«j».den = 1
  · by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E L hL hj ht
    · exact h2 E L hL hj ht
  · by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h3 E L hL hj ht
    · exact h4 E L hL hj ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R2
