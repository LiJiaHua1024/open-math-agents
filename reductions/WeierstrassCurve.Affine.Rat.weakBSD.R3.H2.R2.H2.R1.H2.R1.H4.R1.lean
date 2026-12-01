import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H4_R1

/-- A primitive Pythagorean witness r * s * (r - s) * (r + s) = n * w^2 produces an affine
rational point on the congruent number curve y^2 = x^3 - n^2 x with nonzero y-coordinate. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ r s w : ℤ, 0 < s → s < r → Odd (r - s) →
    r * s * (r - s) * (r + s) = (n : ℤ) * w ^ 2 →
    ∃ p : ℚ × ℚ, p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1 ∧ p.2 ≠ 0

/-- Every affine rational point with nonzero y-coordinate on y^2 = x^3 - n^2 x (for n != 0)
is non-torsion, yielding infinitely many affine rational points. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    (∃ p : ℚ × ℚ, p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1 ∧ p.2 ≠ 0) →
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H4 := by
  intro hpt hinf n hn r s w hs hr hpar he
  exact hinf n hn (hpt n hn r s w hs hr hpar he)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H4_R1
