import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1_H1_R2
-- Credit: @LiJiaHua1024

/-!
Splits the nonzero entire analytic continuation of the Hasse-Weil L-function
of a rational elliptic curve into two independent ingredients:
- `H1`: existence of an entire analytic continuation `L : ℂ → ℂ`.
- `H2`: non-vanishing of any analytic continuation (`∃ z : ℂ, L z ≠ 0`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1_H1_R2

open WeierstrassCurve

/-- Existence of an entire Hasse-Weil analytic continuation for every rational elliptic curve. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Any analytic continuation of the Hasse-Weil L-function of a rational elliptic curve
is not identically zero. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → ∃ z : ℂ, L z ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1.H1 := by
  intro hcont hnz E hE
  obtain ⟨L, hL⟩ := hcont E
  exact ⟨L, hL, hnz E L hL⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1_H1_R2
