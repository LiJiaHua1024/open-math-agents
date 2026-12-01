import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1_H2_R1
-- Credit: @LiJiaHua1024

/-!
Splits finiteness of the 2-torsion Tate-Shafarevich subgroup on 2-torsion-free
primitive short integral Weierstrass models `y^2 = x^3 + A x + B` according to
the sign of `4 A^3 + 27 B^2` (equivalently the signature of the irreducible
cubic 2-division field `K = Q[x] / (x^3 + A x + B)`):
- `H1`: `0 < 4 A^3 + 27 B^2` (negative Weierstrass discriminant, signature `(1, 1)`).
- `H2`: `4 A^3 + 27 B^2 < 0` (positive Weierstrass discriminant, totally real `(3, 0)`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Finiteness of the 2-torsion Tate-Shafarevich subgroup when `4 A^3 + 27 B^2 > 0`. -/
def H1 : Prop :=
  ∀ A B : ℤ, 0 < 4 * A ^ 3 + 27 * B ^ 2 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let S := W.tateShafarevich
    Finite (nsmulAddMonoidHom (α := S) 2).«ker»

/-- Finiteness of the 2-torsion Tate-Shafarevich subgroup when `4 A^3 + 27 B^2 < 0`. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 < 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let S := W.tateShafarevich
    Finite (nsmulAddMonoidHom (α := S) 2).«ker»

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1.H2 := by
  intro hpos hneg A B hdisc hprim hnotors
  rcases lt_or_gt_of_ne hdisc with hlt | hgt
  · exact hneg A B hlt hprim hnotors
  · exact hpos A B hgt hprim hnotors

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1_H2_R1
