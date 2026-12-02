import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R1.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the Gaussian-field restriction homomorphism `Sha(F / ℚ) →+ Sha(F / ℚ(i))` with
2-torsion kernel for `F : y^2 = x^3 + z * x` into the two archimedean real-component
regimes determined by the sign of `z`:
- `H1`: positive `z` (`0 < z`), where `x^3 + z * x` has a single real root (`F(ℝ)` connected).
- `H2`: negative `z` (`z < 0`), where `x^3 + z * x` splits over `ℝ` (`F(ℝ)` has two components).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H1_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Restriction to the Gaussian field with 2-torsion kernel in the positive-`z` regime (`0 < z`). -/
def H1 : Prop :=
  ∀ z : ℤ, 0 < z → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
    (∀ p : ℕ, p.«Prime» → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let S := (F.baseChange (CyclotomicField 4 ℚ)).«toAffine».tateShafarevich
    ∃ r : F.tateShafarevich →+ S, ∀ x, r x = 0 → (2 : ℕ) • x = 0

/-- Restriction to the Gaussian field with 2-torsion kernel in the negative-`z` regime (`z < 0`). -/
def H2 : Prop :=
  ∀ z : ℤ, z < 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
    (∀ p : ℕ, p.«Prime» → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let S := (F.baseChange (CyclotomicField 4 ℚ)).«toAffine».tateShafarevich
    ∃ r : F.tateShafarevich →+ S, ∀ x, r x = 0 → (2 : ℕ) • x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 z hz h4 hp
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · exact h2 z hneg h4 hp
  · exact h1 z hpos h4 hp

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H1_R1
