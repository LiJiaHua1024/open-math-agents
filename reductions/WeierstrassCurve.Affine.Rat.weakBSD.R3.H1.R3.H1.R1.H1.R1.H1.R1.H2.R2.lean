import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits Hasse's point-count bound over finite fields by the characteristic of `F`:
- `H1`: characteristic `2` (`ringChar F = 2`), where Artin-Schreier Weierstrass models apply.
- `H2`: characteristic `3` (`ringChar F = 3`), where `y^2 = x^3 + a_2 x^2 + a_4 x + a_6` models apply.
- `H3`: characteristic distinct from `2` and `3`, where every elliptic curve admits a short Weierstrass model `y^2 = x^3 + A x + B`.
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R2

/-- Hasse's theorem for elliptic curves over finite fields of characteristic `2`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic],
    ringChar F = 2 →
      |(Nat.card F : ℝ) + 1 - (Nat.card W.«toAffine».«Point» : ℝ)| ≤ 2 * Real.sqrt (Nat.card F)

/-- Hasse's theorem for elliptic curves over finite fields of characteristic `3`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic],
    ringChar F = 3 →
      |(Nat.card F : ℝ) + 1 - (Nat.card W.«toAffine».«Point» : ℝ)| ≤ 2 * Real.sqrt (Nat.card F)

/-- Hasse's theorem for elliptic curves over finite fields of characteristic not `2` or `3`. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic],
    ringChar F ≠ 2 → ringChar F ≠ 3 →
      |(Nat.card F : ℝ) + 1 - (Nat.card W.«toAffine».«Point» : ℝ)| ≤ 2 * Real.sqrt (Nat.card F)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro h2 h3 h5 F _ _ W _
  by_cases hc2 : ringChar F = 2
  · exact h2 F W hc2
  · by_cases hc3 : ringChar F = 3
    · exact h3 F W hc3
    · exact h5 F W hc2 hc3

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R2
