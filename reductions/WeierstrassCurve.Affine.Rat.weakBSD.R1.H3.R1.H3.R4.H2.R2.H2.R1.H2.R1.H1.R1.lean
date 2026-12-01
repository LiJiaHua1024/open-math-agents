import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R2.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R2.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the Mordell-Weil finite generation theorem for primitive nonsplit
two-torsion models into its two classical stages:
- `H1`: The weak Mordell-Weil theorem (finiteness of the quotient by twice the group).
- `H2`: Infinite descent via canonical height from the weak Mordell-Weil finiteness to finite generation.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1_H1_R1

/-- Weak Mordell-Weil theorem: the quotient of rational points by twice the group is finite. -/
def H1 : Prop :=
  ∀ A B : ℤ, B ≠ 0 → A ^ 2 ≠ 4 * B → ¬ IsSquare (A ^ 2 - 4 * B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 2 ∣ A ∧ (m : ℤ) ^ 4 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, A, 0, B, 0⟩
    Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) (2 : ℕ)).range)

/-- Infinite descent: finiteness of the two-descent quotient implies finite generation of the rational points. -/
def H2 : Prop :=
  ∀ A B : ℤ, B ≠ 0 → A ^ 2 ≠ 4 * B → ¬ IsSquare (A ^ 2 - 4 * B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 2 ∣ A ∧ (m : ℤ) ^ 4 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, A, 0, B, 0⟩
    Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) (2 : ℕ)).range) →
    Module.Finite ℤ W.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1.H1 := by
  intro hweak hdesc A B hb hd hs hp
  exact hdesc A B hb hd hs hp (hweak A B hb hd hs hp)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1_H1_R1
