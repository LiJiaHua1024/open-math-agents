import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Separates the combined finiteness hypothesis for rational elliptic curves into
two independent arithmetic theorems:
- `H1`: Mordell-Weil finite generation of `E(Q)`.
- `H2`: Finiteness of the 2-torsion subgroup of `Sha(E/Q)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1_H1_R1

/-- Mordell-Weil finite generation for every elliptic curve over `Q`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Module.Finite ℤ E.Point

/-- Finiteness of the 2-torsion subgroup of `Sha(E/Q)` for every elliptic curve over `Q`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite ((nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker»)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1.H1 := by
  intro hmw hsha E hE
  haveI : E.IsElliptic := hE
  exact ⟨hmw E, hsha E⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1_H1_R1
