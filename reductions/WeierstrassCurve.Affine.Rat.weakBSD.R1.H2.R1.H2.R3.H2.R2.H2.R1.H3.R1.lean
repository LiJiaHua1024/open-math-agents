import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the absence of a compatible `(1 + i)`-division tower in Gaussian Sha
for fourth-power-free quartic twists `y^2 = x^3 + z * x` by the sign of `z`:
- `H1`: positive twists `z > 0` (one real connected component).
- `H2`: negative twists `z < 0` (two real connected components).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H3_R1

/-- No compatible `(1 + i)`-division tower in Gaussian Sha for positive twists `z > 0`. -/
def H1 : Prop := ∀ z : ℤ, 0 < z → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let S := (F.baseChange (CyclotomicField 4 ℚ)).«toAffine».tateShafarevich
    ∀ i : S ≃+ S, (∀ x : S, i (i x) = -x) →
      ¬ ∃ y : ℕ → S, y 0 ≠ 0 ∧ y 0 + i (y 0) = 0 ∧
        ∀ n, y (n+1) + i (y (n+1)) = y n

/-- No compatible `(1 + i)`-division tower in Gaussian Sha for negative twists `z < 0`. -/
def H2 : Prop := ∀ z : ℤ, z < 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ)) →
    let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (z : ℚ), 0⟩
    let S := (F.baseChange (CyclotomicField 4 ℚ)).«toAffine».tateShafarevich
    ∀ i : S ≃+ S, (∀ x : S, i (i x) = -x) →
      ¬ ∃ y : ℕ → S, y 0 ≠ 0 ∧ y 0 + i (y 0) = 0 ∧
        ∀ n, y (n+1) + i (y (n+1)) = y n

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1.H3 := by
  intro hpos hneg z hz hfree hexc
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact hneg z hlt hfree hexc
  · exact hpos z hgt hfree hexc

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H3_R1
