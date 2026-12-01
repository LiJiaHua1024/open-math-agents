import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits cofinal real L-series modularity for short Weierstrass curves
`y^2 = x^3 + A x + B` over `ℚ` into three disjoint arithmetic regimes
by divisibility at the wild primes 2 and 3 (`2 ∣ (4 A^3 + 27 B^2)` iff `2 ∣ B`,
and `3 ∣ (4 A^3 + 27 B^2)` iff `3 ∣ A`):
- `H1`: `2 ∣ B` (even constant term).
- `H2`: `¬ 2 ∣ B` and `3 ∣ A` (odd constant term, `A` divisible by 3).
- `H3`: `¬ 2 ∣ B` and `¬ 3 ∣ A` (discriminant factor `4 A^3 + 27 B^2` coprime to 6).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R3_H2_R1

open Filter

/-- Cofinal real L-series modularity for short Weierstrass curves with `2 ∣ B`. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → (2 : ℤ) ∣ B →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.«ne'»⟩
      ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
        ∃ᶠ x : ℝ in atTop,
          ModularForm.L (two_pos : (0 : ℤ) < 2) f x = E.LSeries x

/-- Cofinal real L-series modularity for short Weierstrass curves with `¬ 2 ∣ B` and `3 ∣ A`. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → ¬ ((2 : ℤ) ∣ B) → (3 : ℤ) ∣ A →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.«ne'»⟩
      ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
        ∃ᶠ x : ℝ in atTop,
          ModularForm.L (two_pos : (0 : ℤ) < 2) f x = E.LSeries x

/-- Cofinal real L-series modularity for short Weierstrass curves with `¬ 2 ∣ B` and `¬ 3 ∣ A`. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → ¬ ((2 : ℤ) ∣ B) → ¬ ((3 : ℤ) ∣ A) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.«ne'»⟩
      ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
        ∃ᶠ x : ℝ in atTop,
          ModularForm.L (two_pos : (0 : ℤ) < 2) f x = E.LSeries x

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2 h3 A B hAB
  classical
  by_cases h2B : (2 : ℤ) ∣ B
  · exact h1 A B hAB h2B
  · by_cases h3A : (3 : ℤ) ∣ A
    · exact h2 A B hAB h2B h3A
    · exact h3 A B hAB h2B h3A

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R3_H2_R1
