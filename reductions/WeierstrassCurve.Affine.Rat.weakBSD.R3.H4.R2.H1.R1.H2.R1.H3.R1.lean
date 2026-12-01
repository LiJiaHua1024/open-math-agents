import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1_H3_R1

/-- When 1 <= q and |a| <= q, the characteristic quadratic T^2 - a T + q factors over C
with both complex roots having modulus at most q. -/
def H1 : Prop :=
  ∀ a q : ℝ, 1 ≤ q → |a| ≤ q →
    ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (q : ℂ) ∧ ‖α‖ ≤ q ∧ ‖β‖ ≤ q

/-- Any solution of the second-order linear recurrence x(k + 2) = a x(k + 1) - q x(k) with
x(0) = 1 and x(1) = a satisfies |x(k)| <= (k + 1) * q^k once the characteristic roots have
modulus at most q. -/
def H2 : Prop :=
  ∀ (a q : ℝ) (x : ℕ → ℝ), 1 ≤ q → x 0 = 1 → x 1 = a →
    (∀ k : ℕ, x (k + 2) = a * x (k + 1) - q * x k) →
    ∀ α β : ℂ, α + β = (a : ℂ) → α * β = (q : ℂ) → ‖α‖ ≤ q → ‖β‖ ≤ q →
    ∀ k : ℕ, |x k| ≤ (k + 1) * q ^ k

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2 a q x hq ha hx0 hx1 hrec k
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := h1 a q hq ha
  exact h2 a q x hq hx0 hx1 hrec α β hsum hprod hα hβ k

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1_H3_R1
