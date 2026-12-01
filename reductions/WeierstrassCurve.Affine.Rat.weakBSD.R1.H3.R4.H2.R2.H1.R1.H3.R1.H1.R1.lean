import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the 2-descent quotient upper bound `|W(ℚ)/2W(ℚ)| ≤ 2^d` on 2-torsion-free primitive
short integral Weierstrass curves `y^2 = x^3 + A*x + B` into three disjoint regimes by CM
vanishing `A = 0` and real discriminant sign `4 * A ^ 3 + 27 * B ^ 2`:
- `H1`: CM `j = 0` sextic twists (`A = 0`).
- `H2`: non-`j = 0` curves with negative discriminant (`A ≠ 0 ∧ 0 < 4 * A ^ 3 + 27 * B ^ 2`, 1 real component).
- `H3`: curves with positive discriminant (`4 * A ^ 3 + 27 * B ^ 2 < 0`, 2 real components).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1_H1_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- 2-descent quotient upper bound for 2-torsion-free CM `j = 0` models (`A = 0`). -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    A = 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) ≤ 2 ^ d

/-- 2-descent quotient upper bound for non-`j = 0` curves with negative discriminant (1 real component). -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    (A ≠ 0 ∧ 0 < 4 * A ^ 3 + 27 * B ^ 2) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) ≤ 2 ^ d

/-- 2-descent quotient upper bound for curves with positive discriminant (2 real components). -/
def H3 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    4 * A ^ 3 + 27 * B ^ 2 < 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) ≤ 2 ^ d

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1.H1 := by
  intro hcm hneg hpos A B hdisc hprim hroot
  by_cases hA : A = 0
  · exact hcm A B hdisc hprim hroot hA
  · rcases lt_or_gt_of_ne hdisc with hlt | hgt
    · exact hpos A B hdisc hprim hroot hlt
    · exact hneg A B hdisc hprim hroot ⟨hA, hgt⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1_H1_R1
