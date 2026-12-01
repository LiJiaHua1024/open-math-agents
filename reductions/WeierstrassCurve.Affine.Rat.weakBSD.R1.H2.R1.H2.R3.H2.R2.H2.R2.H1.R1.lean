import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R2.H1
-- Credit: @LiJiaHua1024

/-!
Splits the quartic-free, non-divisible-by-4 biquadratic family `y^2 = x^3 + w*x`
according to the 2-adic valuation of `w`:
- `H1`: Odd coefficients (`2` does not divide `w`, so `v_2(w) = 0`), where the local
  2-descent image is governed by `w mod 16`.
- `H2`: Singly even coefficients (`2 | w` and `4` does not divide `w`, so `v_2(w) = 1`),
  where the curve has Kodaira type `III` at `2` with a distinct local 2-adic descent regime.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2_H1_R1

/-- No nontrivial 2-divisible tower in `Sha(F/Q)` for odd quartic-free `w`. -/
def H1 : Prop :=
  ∀ w : ℤ, w ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ) ^ 4 ∣ w) →
    (∀ p : ℕ, p.«Prime» → p % 8 = 3 → w ≠ -(p : ℤ) ∧ w ≠ 4 * (p : ℤ)) →
    ¬ (2 : ℤ) ∣ w →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (w : ℚ), 0⟩
    ¬ ∃ x : ℕ → F.tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n + 1) = x n

/-- No nontrivial 2-divisible tower in `Sha(F/Q)` for singly even quartic-free `w`
(`2 | w` and `4` does not divide `w`). -/
def H2 : Prop :=
  ∀ w : ℤ, w ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ) ^ 4 ∣ w) →
    (∀ p : ℕ, p.«Prime» → p % 8 = 3 → w ≠ -(p : ℤ) ∧ w ≠ 4 * (p : ℤ)) →
    (2 : ℤ) ∣ w → ¬ (4 : ℤ) ∣ w →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (w : ℚ), 0⟩
    ¬ ∃ x : ℕ → F.tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n + 1) = x n

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2.H1 := by
  intro hodd heven w hw hfree hexc h4
  by_cases h2 : (2 : ℤ) ∣ w
  · exact heven w hw hfree hexc h2 h4
  · exact hodd w hw hfree hexc h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2_H1_R1
