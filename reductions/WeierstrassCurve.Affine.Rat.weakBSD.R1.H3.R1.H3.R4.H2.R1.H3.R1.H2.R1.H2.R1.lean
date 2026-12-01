import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the finite-level divisible two-torsion bound for analytic rank at least
two into the boundary analytic rank two case (`j = 2`) and higher analytic
ranks (`3 ≤ j`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1_H2_R1

/-- Finite-level divisible two-torsion bound in the boundary analytic rank two case. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    let h := fun m : ℕ => Nat.card ((nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ m)).range : AddSubgroup E.tateShafarevich)
    ∀ j : ℕ, j = 2 → (∀ i < j, iteratedDeriv i F 1 = 0) → iteratedDeriv j F 1 ≠ 0 →
      ∃ m, 2 ^ Module.finrank ℤ E.Point * h m < 2 ^ (j + 2)

/-- Finite-level divisible two-torsion bound for analytic rank at least three. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    let h := fun m : ℕ => Nat.card ((nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ m)).range : AddSubgroup E.tateShafarevich)
    ∀ j : ℕ, 3 ≤ j → (∀ i < j, iteratedDeriv i F 1 = 0) → iteratedDeriv j F 1 ≠ 0 →
      ∃ m, 2 ^ Module.finrank ℤ E.Point * h m < 2 ^ (j + 2)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1.H2 := by
  intro hrank2 hrank3 E hE N hN f hf
  dsimp only
  intro j hj hv hn
  by_cases hj2 : j = 2
  · exact hrank2 E N f hf j hj2 hv hn
  · exact hrank3 E N f hf j (by omega) hv hn

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1_H2_R1
