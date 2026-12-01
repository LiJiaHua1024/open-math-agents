import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Reduces absolute summability of `‖E.LFunction n‖ / n ^ 2` by direct comparison to a
convergent p-series:
- `H1`: sub-linear coefficient growth `‖(E.LFunction n : ℂ)‖ ≤ C * n ^ (3 / 4)` for `n ≥ 1`
  (following from Hasse's bound and the divisor bound).
- `H2`: convergence of the comparison p-series `∑ n, ((n : ℝ) ^ (5 / 4))⁻¹`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- Sub-linear growth bound `‖a_n‖ ≤ C * n ^ (3 / 4)` for the L-function coefficients of
an elliptic curve over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 4)

/-- Convergence of the `p = 5 / 4` comparison series. -/
def H2 : Prop :=
  Summable fun n : ℕ ↦ ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 E _
  obtain ⟨C, hC, hbound⟩ := h1 E
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (h2.mul_left C)
  cases n with
  | zero =>
    have hz : ((0 : ℕ) : ℝ) ^ (2 : ℝ) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    rw [hz, div_zero]
    positivity
  | succ m =>
    have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpos34 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hn _
    have hsplit : ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ) =
        ((m + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hn]
      norm_num
    calc
      ‖(E.LFunction (m + 1) : ℂ)‖ / ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ)
          ≤ (C * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) / ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by
            exact div_le_div_of_nonneg_right (hbound (m + 1) (Nat.succ_pos m)) (by positivity)
      _ = (C * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) /
            (((m + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
            rw [hsplit]
      _ = C / ((m + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) := by
            rw [mul_div_mul_right C (((m + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4)) (ne_of_gt hpos34)]
      _ = C * (((m + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
            rw [div_eq_mul_inv]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
