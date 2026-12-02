import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H3.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits analytic-rank-one BSD for modular elliptic curves into the three
classical Gross-Zagier and Kolyvagin components:
- `H1`: `L(f, 1) = 0` and `L'(f, 1) ≠ 0` yield a non-torsion rational point (`finrank ≥ 1`);
- `H2`: combined with `finrank ≥ 1`, Kolyvagin's Euler system bounds `finrank ≤ 1`;
- `H3`: combined with `finrank = 1`, Kolyvagin's theorem yields finiteness of Sha.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R2

/-- Gross-Zagier lower bound: simple zero at 1 implies Mordell-Weil rank at least one. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    1 ≤ Module.finrank ℤ E.Point

/-- Kolyvagin upper bound: simple zero at 1 and rank at least one imply rank at most one. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    1 ≤ Module.finrank ℤ E.Point →
    Module.finrank ℤ E.Point ≤ 1

/-- Kolyvagin finiteness of Sha at analytic rank one once Mordell-Weil rank one is known. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    Module.finrank ℤ E.Point = 1 →
    Finite E.tateShafarevich

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1.H1 := by
  intro hge hle hsha E _ N _ f hf hL0 hL1
  have h1 : 1 ≤ Module.finrank ℤ E.Point := hge E N f hf hL0 hL1
  have h2 : Module.finrank ℤ E.Point ≤ 1 := hle E N f hf hL0 hL1 h1
  have hrank : Module.finrank ℤ E.Point = 1 := by omega
  exact ⟨hrank, hsha E N f hf hL0 hL1 hrank⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R2
