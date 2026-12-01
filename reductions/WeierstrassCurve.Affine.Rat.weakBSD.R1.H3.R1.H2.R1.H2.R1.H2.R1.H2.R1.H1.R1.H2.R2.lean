import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Reduces Hasse's bound for elliptic curves over finite fields to two algebraic ingredients:
- `H1`: positive-semidefiniteness of the Frobenius degree quadratic form
  `m^2 - m * n * t + n^2 * q >= 0` on `ℤ × ℤ`, where `q = Nat.card F` and `t = q + 1 - #W(F)`.
- `H2`: the discriminant bound `t^2 <= 4 * q` for any real binary quadratic form
  `m^2 - m * n * t + n^2 * q` that is nonnegative on `ℤ × ℤ` with `0 <= q`.
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

/-- Positive-semidefiniteness of the Frobenius degree quadratic form on `ℤ × ℤ`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] (m n : ℤ),
    0 ≤ (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) *
      ((Nat.card F : ℝ) + 1 - (Nat.card W.«toAffine».Point : ℝ)) +
      (n : ℝ) ^ 2 * (Nat.card F : ℝ)

/-- Nonnegativity of `m^2 - m * n * t + n^2 * q` on `ℤ × ℤ` with `0 <= q` implies
the discriminant bound `t^2 <= 4 * q`. -/
def H2 : Prop :=
  ∀ (t q : ℝ), 0 ≤ q →
    (∀ m n : ℤ, 0 ≤ (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) * t + (n : ℝ) ^ 2 * q) →
    t ^ 2 ≤ 4 * q

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 F _ _ W _
  have hq : (0 : ℝ) ≤ (Nat.card F : ℝ) := Nat.cast_nonneg _
  set t : ℝ := (Nat.card F : ℝ) + 1 - (Nat.card W.«toAffine».Point : ℝ)
  set s : ℝ := Real.sqrt (Nat.card F)
  have ht2 : t ^ 2 ≤ 4 * (Nat.card F : ℝ) := h2 t (Nat.card F : ℝ) hq (h1 F W)
  have hs : (0 : ℝ) ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = (Nat.card F : ℝ) := Real.sq_sqrt hq
  rw [abs_le]
  constructor
  · by_contra hlt
    push_neg at hlt
    have hprod : 0 < (-t - 2 * s) * (-t + 2 * s) := mul_pos (by linarith) (by linarith)
    have heq : (-t - 2 * s) * (-t + 2 * s) = t ^ 2 - 4 * s ^ 2 := by ring
    linarith
  · by_contra hlt
    push_neg at hlt
    have hprod : 0 < (t - 2 * s) * (t + 2 * s) := mul_pos (by linarith) (by linarith)
    have heq : (t - 2 * s) * (t + 2 * s) = t ^ 2 - 4 * s ^ 2 := by ring
    linarith

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2
