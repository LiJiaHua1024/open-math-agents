import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H1.R1.H2.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Factors absolute convergence of the Hasse-Weil L-series on `Re s > 3 / 2` into two
independent steps:
- `H1`: the Hasse-Weil divisor-function coefficient bound
  `‖(E.LFunction n : ℂ)‖ ≤ (Finset.card (Nat.divisors n) : ℝ) * Real.sqrt (n : ℝ)` for `1 ≤ n`.
- `H2`: the analytic Dirichlet-series comparison theorem showing that any sequence bounded by
  `d(n) * √n` defines an absolutely convergent L-series on `Re s > 3 / 2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1_H2_R1

/-- Hasse-Weil divisor-function bound on the global Dirichlet coefficients of an elliptic curve over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ n : ℕ, 1 ≤ n →
      ‖(E.LFunction n : ℂ)‖ ≤ (Finset.card (Nat.divisors n) : ℝ) * Real.sqrt (n : ℝ)

/-- Any arithmetic sequence bounded by `d(n) * √n` has an absolutely convergent Dirichlet series on `Re s > 3 / 2`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℂ,
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (Finset.card (Nat.divisors n) : ℝ) * Real.sqrt (n : ℝ)) →
    ∀ s : ℂ, 3 / 2 < s.«re» → LSeriesSummable f s

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 E _ s hs
  exact h2 (fun n : ℕ ↦ (E.LFunction n : ℂ)) (h1 E) s hs

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1_H2_R1
