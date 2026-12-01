import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the finite-level 2-descent bound on liftable 2-torsion in `E.tateShafarevich`
(outside the `p % 8 = 3` family) into three disjoint arithmetic regimes by integrality
of `E.«j»` and existence of a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction)
  with trivial rational 2-torsion.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potential multiplicative reduction
  at some prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H1_R1

/-- Finite-level 2-descent bound for curves with integral `j`-invariant and nontrivial rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ n : ℕ,
      let S := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x}
      0 < Nat.card S ∧ Nat.card S ≤ 2

/-- Finite-level 2-descent bound for curves with integral `j`-invariant and trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    E.«j».den = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ n : ℕ,
      let S := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x}
      0 < Nat.card S ∧ Nat.card S ≤ 2

/-- Finite-level 2-descent bound for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    E.«j».den ≠ 1 →
    ∃ n : ℕ,
      let S := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x}
      0 < Nat.card S ∧ Nat.card S ≤ 2

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 h3 E _ hcurve
  classical
  by_cases hj : E.«j».den = 1
  · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E hcurve hj h2t
    · exact h2 E hcurve hj h2t
  · exact h3 E hcurve hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H1_R1
