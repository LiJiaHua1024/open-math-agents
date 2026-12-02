import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H2.R1.H3.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Factors the second-order linear recurrence bound `|x k| ≤ (k + 1) * q ^ k` into three
independent steps via the complex characteristic roots of `T^2 - a * T + q`:
- `H1`: existence of complex roots `α, β` with `α + β = a`, `α * β = q`, and `‖α‖, ‖β‖ ≤ q`
  whenever `1 ≤ q` and `|a| ≤ q`.
- `H2`: closed-form representation of the recurrence as the complete homogeneous symmetric
  polynomial `(x k : ℂ) = ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)`.
- `H3`: triangle-inequality modulus bound `|y| ≤ (k + 1) * q ^ k` for that homogeneous power sum.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1_H3_R1

/-- Complex factorization of `T^2 - a * T + q` with both roots bounded in modulus by `q`. -/
def H1 : Prop :=
  ∀ (a q : ℝ), 1 ≤ q → |a| ≤ q →
    ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (q : ℂ) ∧ ‖α‖ ≤ q ∧ ‖β‖ ≤ q

/-- Closed-form complete homogeneous symmetric polynomial identity for the recurrence. -/
def H2 : Prop :=
  ∀ (a q : ℝ) (α β : ℂ) (x : ℕ → ℝ),
    α + β = (a : ℂ) → α * β = (q : ℂ) → x 0 = 1 → x 1 = a →
    (∀ k : ℕ, x (k + 2) = a * x (k + 1) - q * x k) →
    ∀ k : ℕ, (x k : ℂ) = ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)

/-- Triangle-inequality bound on the degree-`k` homogeneous power sum when `‖α‖, ‖β‖ ≤ q`. -/
def H3 : Prop :=
  ∀ (q : ℝ) (α β : ℂ) (y : ℝ) (k : ℕ),
    1 ≤ q → ‖α‖ ≤ q → ‖β‖ ≤ q →
    (y : ℂ) = ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i) →
    |y| ≤ (k + 1) * q ^ k

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 a q x hq ha hx0 hx1 hrec k
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := h1 a q hq ha
  exact h3 q α β (x k) k hq hα hβ (h2 a q α β x hsum hprod hx0 hx1 hrec k)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1_H3_R1
