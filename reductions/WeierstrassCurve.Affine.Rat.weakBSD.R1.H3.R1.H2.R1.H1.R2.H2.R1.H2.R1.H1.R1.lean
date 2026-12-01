import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the arithmetic cusp expansion with absolute convergence at reciprocal
height one by denominator size, separating the cusp at zero (`c = 1`, `a = 0`)
from proper reduced rational cusps with denominator `2 ≤ c`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-- Arithmetic cusp expansion at the rational cusp zero (`c = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ),
    0 < c → a < c → Nat.Coprime a c → c = 1 →
    ∃ (β : ℝ) (b : ℕ → ℂ), 0 < β ∧ b 0 = 0 ∧
      Summable (fun n : ℕ => ‖b n‖ * Real.«exp» (-(β * (n : ℝ)))) ∧
      ∀ y : ℝ, 0 < y → y < 1 →
        (∑' n : ℕ, (E.LFunction n : ℂ) *
          (Complex.«exp» (2 * Real.pi * Complex.I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
            (Real.«exp» (-(2 * Real.pi * n * y)) : ℂ))) =
          (∑' n : ℕ, b n * (Real.«exp» (-(β * (n : ℝ)) / y) : ℂ)) / (y : ℂ) ^ 2

/-- Arithmetic cusp expansion at proper reduced rational cusps (`2 ≤ c`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ),
    2 ≤ c → a < c → Nat.Coprime a c →
    ∃ (β : ℝ) (b : ℕ → ℂ), 0 < β ∧ b 0 = 0 ∧
      Summable (fun n : ℕ => ‖b n‖ * Real.«exp» (-(β * (n : ℝ)))) ∧
      ∀ y : ℝ, 0 < y → y < 1 →
        (∑' n : ℕ, (E.LFunction n : ℂ) *
          (Complex.«exp» (2 * Real.pi * Complex.I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
            (Real.«exp» (-(2 * Real.pi * n * y)) : ℂ))) =
          (∑' n : ℕ, b n * (Real.«exp» (-(β * (n : ℝ)) / y) : ℂ)) / (y : ℂ) ^ 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro hcusp0 hcuspgen E hE a c hc ha hac
  by_cases hc1 : c = 1
  · exact hcusp0 E a c hc ha hac hc1
  · exact hcuspgen E a c (by omega) ha hac

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
