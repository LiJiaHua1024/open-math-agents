import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits finiteness of geometric p-torsion on an elliptic curve over Q into the two
classical parity regimes:
- `H1`: finiteness of the 2-torsion subgroup `E[2](Qbar)` (governed by the cubic 2-division equation).
- `H2`: finiteness of the p-torsion subgroup `E[p](Qbar)` for every odd prime `p`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1

/-- Finiteness of the geometric 2-torsion points on an elliptic curve over Q. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {P : E.galoisRepresentation // (2 : ℕ) • P = 0}

/-- Finiteness of the geometric p-torsion points for every odd prime p. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.«Prime» → p ≠ 2 →
    Finite {P : E.galoisRepresentation // p • P = 0}

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 E _ p hp
  by_cases hp2 : p = 2
  · subst hp2
    exact h1 E
  · exact h2 E p hp hp2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1
