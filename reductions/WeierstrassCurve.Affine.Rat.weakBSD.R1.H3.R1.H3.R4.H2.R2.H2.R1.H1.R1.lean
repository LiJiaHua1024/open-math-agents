import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R2.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R2.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the 2-primary descent growth law for primitive full-rational-2-torsion models
`y ^ 2 = x ^ 3 + A * x ^ 2 + B * x` (`B ≠ 0`, `A ^ 2 ≠ 4 * B`, `IsSquare (A ^ 2 - 4 * B)`)
into three disjoint arithmetic regimes by `A = 0` and the sign of `B`:
- `H1`: `A = 0` (CM `j = 1728` congruent-number family `y ^ 2 = x ^ 3 + B * x`).
- `H2`: `A ≠ 0 ∧ 0 < B` (non-`j = 1728` models whose two nonzero 2-torsion abscissas share sign).
- `H3`: `A ≠ 0 ∧ B < 0` (non-`j = 1728` models whose two nonzero 2-torsion abscissas have opposite signs).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H1_R1

open WeierstrassCurve
open scoped MatrixGroups

/-- 2-primary descent growth law for primitive full-2-torsion CM `j = 1728` models (`A = 0`). -/
def H1 : Prop :=
  ∀ A B : ℤ, B ≠ 0 → A ^ 2 ≠ 4 * B → IsSquare (A ^ 2 - 4 * B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 2 ∣ A ∧ (m : ℤ) ^ 4 ∣ B)) →
    A = 0 →
    let W : Affine ℚ := ⟨0, A, 0, B, 0⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (d : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).«coeff» n = (W.LFunction n : ℂ)) →
      (∀ j < d, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv d (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let X := fun n : ℕ ↦
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ M, ∀ n ≥ M, X n ≠ 0 ∧ X (n + 1) = 2 ^ d * X n

/-- 2-primary descent growth law for primitive full-2-torsion models with `A ≠ 0` and `0 < B`. -/
def H2 : Prop :=
  ∀ A B : ℤ, B ≠ 0 → A ^ 2 ≠ 4 * B → IsSquare (A ^ 2 - 4 * B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 2 ∣ A ∧ (m : ℤ) ^ 4 ∣ B)) →
    (A ≠ 0 ∧ 0 < B) →
    let W : Affine ℚ := ⟨0, A, 0, B, 0⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (d : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).«coeff» n = (W.LFunction n : ℂ)) →
      (∀ j < d, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv d (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let X := fun n : ℕ ↦
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ M, ∀ n ≥ M, X n ≠ 0 ∧ X (n + 1) = 2 ^ d * X n

/-- 2-primary descent growth law for primitive full-2-torsion models with `A ≠ 0` and `B < 0`. -/
def H3 : Prop :=
  ∀ A B : ℤ, B ≠ 0 → A ^ 2 ≠ 4 * B → IsSquare (A ^ 2 - 4 * B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 2 ∣ A ∧ (m : ℤ) ^ 4 ∣ B)) →
    (A ≠ 0 ∧ B < 0) →
    let W : Affine ℚ := ⟨0, A, 0, B, 0⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (d : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).«coeff» n = (W.LFunction n : ℂ)) →
      (∀ j < d, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv d (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let X := fun n : ℕ ↦
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ M, ∀ n ≥ M, X n ≠ 0 ∧ X (n + 1) = 2 ^ d * X n

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 A B hB hA hsq hprim
  by_cases hA0 : A = 0
  · exact h1 A B hB hA hsq hprim hA0
  · rcases lt_or_gt_of_ne hB with hBneg | hBpos
    · exact h3 A B hB hA hsq hprim ⟨hA0, hBneg⟩
    · exact h2 A B hB hA hsq hprim ⟨hA0, hBpos⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H1_R1
