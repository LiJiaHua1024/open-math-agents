import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the exponential decay bound for a convergent complex Fourier tail with zero
constant term into two steps:
- `H1`: the complex-to-real triangle inequality bounding the norm of the complex
  `tsum` by the real series of term norms.
- `H2`: the purely real exponential-rate bound factoring `exp (-beta / y)` out
  of the real majorant series for `0 < y < 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-- Triangle inequality reducing the complex Fourier tail norm to its real majorant series. -/
def H1 : Prop :=
  ∀ (β : ℝ) (b : ℕ → ℂ), 0 < β → b 0 = 0 →
    Summable (fun n : ℕ => ‖b n‖ * Real.«exp» (-(β * (n : ℝ)))) →
    ∀ y : ℝ, 0 < y → y < 1 →
      ‖∑' n : ℕ, b n * (Real.«exp» (-(β * (n : ℝ)) / y) : ℂ)‖ ≤
        ∑' n : ℕ, ‖b n‖ * Real.«exp» (-(β * (n : ℝ)) / y)

/-- Exponential decay at rate `exp (-beta / y)` for the real majorant series on `(0, 1)`. -/
def H2 : Prop :=
  ∀ (β : ℝ) (b : ℕ → ℂ), 0 < β → b 0 = 0 →
    Summable (fun n : ℕ => ‖b n‖ * Real.«exp» (-(β * (n : ℝ)))) →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : ℝ, 0 < y → y < 1 →
      (∑' n : ℕ, ‖b n‖ * Real.«exp» (-(β * (n : ℝ)) / y)) ≤ D * Real.«exp» (-β / y)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 β b hβ hb0 hs
  obtain ⟨D, hD, hbound⟩ := h2 β b hβ hb0 hs
  exact ⟨D, hD, fun y hy0 hy1 => le_trans (h1 β b hβ hb0 hs y hy0 hy1) (hbound y hy0 hy1)⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1
