import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H2.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits analytic-rank-zero BSD for modular elliptic curves into two sequential
Kolyvagin inputs:
- `H1`: non-vanishing of `L(f, 1)` implies Mordell-Weil rank `0`;
- `H2`: non-vanishing of `L(f, 1)` together with Mordell-Weil rank `0` implies
  finiteness of the Tate-Shafarevich group.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1_H1_R2

/-- Non-vanishing of the modular L-function at 1 implies Mordell-Weil rank zero. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 → Module.finrank ℤ E.Point = 0

/-- Given non-vanishing at 1 and Mordell-Weil rank zero, the Tate-Shafarevich group is finite. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Module.finrank ℤ E.Point = 0 → Finite E.tateShafarevich

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1.H1 := by
  intro hrank hsha E _ N _ f hf hL
  have hr : Module.finrank ℤ E.Point = 0 := hrank E N f hf hL
  exact ⟨hr, hsha E N f hf hL hr⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1_H1_R2
