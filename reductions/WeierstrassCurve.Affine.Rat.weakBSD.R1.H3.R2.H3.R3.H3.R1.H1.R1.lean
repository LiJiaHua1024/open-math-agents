import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits finiteness of the 2-torsion subgroup of `Ш(E/ℚ)` into three disjoint
arithmetic regimes by integrality of the `j`-invariant (`E.«j».den = 1`) and
existence of a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good
  reduction, including CM curves and potentially good additive-reduction curves).
- `H2`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative
  reduction at some prime) with a nontrivial rational 2-torsion point (where
  2-isogeny descent applies directly).
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`) with no nontrivial rational
  2-torsion point.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1_H1_R1

/-- Finiteness of `Ш(E/ℚ)[2]` for elliptic curves over `ℚ` with integral
`j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Finiteness of `Ш(E/ℚ)[2]` for elliptic curves over `ℚ` with non-integral
`j`-invariant (`E.«j».den ≠ 1`) and a nontrivial rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Finiteness of `Ш(E/ℚ)[2]` for elliptic curves over `ℚ` with non-integral
`j`-invariant (`E.«j».den ≠ 1`) and no nontrivial rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1.H1 := by
  classical
  intro h1 h2 h3 E _
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E hj h2t
    · exact h3 E hj h2t

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H3_R1_H1_R1
