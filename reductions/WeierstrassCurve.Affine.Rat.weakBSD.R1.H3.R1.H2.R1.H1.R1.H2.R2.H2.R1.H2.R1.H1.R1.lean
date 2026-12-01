import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the arithmetic cusp expansion at rational cusps `a / c` into two regimes:
- `H1`: The zero cusp (`a = 0, c = 1`) along the imaginary axis `I * y`, governed by Fricke inversion.
- `H2`: Non-zero finite cusps `a / c` with denominator `2 ≤ c` and `0 < a < c`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-- Reciprocal-height cusp expansion at the zero cusp (`a = 0, c = 1`) along the imaginary axis. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (β : ℝ) (b : ℕ → ℂ), 0 < β ∧ b 0 = 0 ∧
      Summable (fun n : ℕ => ‖b n‖ * Real.«exp» (-(β * (n : ℝ)))) ∧
      ∀ y : ℝ, 0 < y → y < 1 →
        (∑' n : ℕ, (E.LFunction n : ℂ) *
          Complex.«exp» (2 * Real.«pi» * Complex.I * n * (Complex.I * y))) =
          (∑' n : ℕ, b n * (Real.«exp» (-(β * (n : ℝ)) / y) : ℂ)) / (y : ℂ) ^ 2

/-- Reciprocal-height cusp expansion at non-zero finite cusps `a / c` with denominator `2 ≤ c`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ),
    2 ≤ c → 0 < a → a < c → Nat.Coprime a c →
    ∃ (β : ℝ) (b : ℕ → ℂ), 0 < β ∧ b 0 = 0 ∧
      Summable (fun n : ℕ => ‖b n‖ * Real.«exp» (-(β * (n : ℝ)))) ∧
      ∀ y : ℝ, 0 < y → y < 1 →
        (∑' n : ℕ, (E.LFunction n : ℂ) *
          Complex.«exp» (2 * Real.«pi» * Complex.I * n *
            ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * y))) =
          (∑' n : ℕ, b n * (Real.«exp» (-(β * (n : ℝ)) / y) : ℂ)) / (y : ℂ) ^ 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro hzero hfin E _ a c hc ha hac
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hc) with rfl | hc2
  · have ha0 : a = 0 := by omega
    subst ha0
    obtain ⟨β, b, hβ, hb0, hsum, hchart⟩ := hzero E
    refine ⟨β, b, hβ, hb0, hsum, fun y hy hy1 => ?_⟩
    simpa only [Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_add] using hchart y hy hy1
  · have ha_pos : 0 < a := by
      by_contra h
      have ha0 : a = 0 := by omega
      subst ha0
      rw [Nat.coprime_zero_left] at hac
      omega
    exact hfin E a c hc2 ha_pos ha hac

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1
