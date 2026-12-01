import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1
-- Credit: @LiJiaHua1024

/-!
Splits the dual 2-isogeny kernel bound on the Tate-Shafarevich group of the
short Weierstrass family `y^2 = x^3 + w x` (`w ≠ 0`) by the sign of the
parameter `w`:
- `H1`: positive parameter `0 < w` (negative discriminant, one real component).
- `H2`: negative parameter `w < 0` (positive discriminant, two real components,
  including the congruent-number curves `w = -n^2`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1

/-- Dual 2-isogeny induced homomorphism on Sha with 2-torsion kernel for positive `w`. -/
def H1 : Prop := ∀ w : ℤ, 0 < w →
  let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (w : ℚ), 0⟩
  let F' : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, ((-4 * w : ℤ) : ℚ), 0⟩
  ∃ r : F'.tateShafarevich →+ F.tateShafarevich, ∀ x, r x = 0 → (2 : ℕ) • x = 0

/-- Dual 2-isogeny induced homomorphism on Sha with 2-torsion kernel for negative `w`. -/
def H2 : Prop := ∀ w : ℤ, w < 0 →
  let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (w : ℚ), 0⟩
  let F' : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, ((-4 * w : ℤ) : ℚ), 0⟩
  ∃ r : F'.tateShafarevich →+ F.tateShafarevich, ∀ x, r x = 0 → (2 : ℕ) • x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2.H2 := by
  intro hpos hneg w hw
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · exact hneg w hlt
  · exact hpos w hgt

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1
