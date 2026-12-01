import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Transfers the bounded 2-primary Sha exponent from the two-isogenous dual curve
`E' : y^2 = x^3 - 2*A*x^2 + (A^2 - 4*B)*x` (which has full rational two-torsion
when `B` is a rational square) back to `E`:
- `H1`: Existence of a homomorphism `E.tateShafarevich ->+ E'.tateShafarevich` induced
  by the rational two-isogeny whose kernel is annihilated by `2`.
- `H2`: Bounded 2-primary Sha exponent for the dual family
  `E' : y^2 = x^3 - 2*A*x^2 + (A^2 - 4*B)*x` with `B != 0`, `A^2 - 4*B` nonsquare,
  and `B` a rational square.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1_H1_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- The rational two-isogeny induces a homomorphism on Tate-Shafarevich groups
from `E` to its dual curve `E' : y^2 = x^3 - 2*A*x^2 + (A^2 - 4*B)*x` with kernel killed by `2`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (r : ℚ),
    r ^ 3 + (E.b₂ / 4) * r ^ 2 + (E.b₄ / 2) * r + E.b₆ / 4 = 0 →
    let A := 3 * r + E.b₂ / 4
    let B := 3 * r ^ 2 + (E.b₂ / 2) * r + E.b₄ / 2
    B ≠ 0 → ¬ IsSquare (A ^ 2 - 4 * B) → IsSquare B →
    let E' : Affine ℚ := ⟨0, -2 * A, 0, A ^ 2 - 4 * B, 0⟩
    ∃ φ : E.tateShafarevich →+ E'.tateShafarevich, ∀ x, φ x = 0 → (2 : ℕ) • x = 0

/-- Bounded 2-primary Sha exponent for the two-isogenous dual curve
`E' : y^2 = x^3 - 2*A*x^2 + (A^2 - 4*B)*x` when `B` is a rational square. -/
def H2 : Prop :=
  ∀ (A B : ℚ), B ≠ 0 → ¬ IsSquare (A ^ 2 - 4 * B) → IsSquare B →
    let E' : Affine ℚ := ⟨0, -2 * A, 0, A ^ 2 - 4 * B, 0⟩
    ∃ e : ℕ, ∀ (y : E'.tateShafarevich) (n : ℕ), (2 ^ n : ℕ) • y = 0 → (2 ^ e : ℕ) • y = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro hisog hdual E hE r hr A B hB hdisc hBsq
  obtain ⟨φ, hker⟩ := @hisog E hE r hr hB hdisc hBsq
  obtain ⟨e, he⟩ := hdual A B hB hdisc hBsq
  refine ⟨e + 1, fun x n hx => ?_⟩
  have h1 : (2 ^ n : ℕ) • φ x = 0 := by
    rw [← map_nsmul, hx, map_zero]
  have h2 : φ ((2 ^ e : ℕ) • x) = 0 := by
    rw [map_nsmul]
    exact he (φ x) n h1
  have h3 : (2 : ℕ) • ((2 ^ e : ℕ) • x) = 0 := hker ((2 ^ e : ℕ) • x) h2
  rw [← mul_nsmul', ← pow_succ] at h3
  exact h3

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1_H1_R1
