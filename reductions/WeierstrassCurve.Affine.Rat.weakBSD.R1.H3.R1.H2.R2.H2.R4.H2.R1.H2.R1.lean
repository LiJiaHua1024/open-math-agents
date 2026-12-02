import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits Hecke's weight-two Gaussian theta series theorem for characters of modulus `m`
(`0 < m`, `4 ∣ m`) into three disjoint 2-adic and odd-conductor regimes of `m`:
- `H1`: minimal base modulus `m = 4` (ramified only at `1 + i` with `v_2(m) = 2`).
- `H2`: higher 2-adic level (`m ≠ 4`, `8 ∣ m`, wild ramification at `1 + i`).
- `H3`: odd-conductor twists with `v_2(m) = 2` (`m ≠ 4`, `¬ (8 ∣ m)`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H2_R1

open scoped BigOperators

/-- Weight-two Gaussian theta theorem at the minimal modulus `m = 4`. -/
def H1 : Prop := ∀ (m : ℕ), 0 < m → 4 ∣ m → m = 4 →
    ∀ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
      let q := Ideal.Quotient.«mk» (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.«toComplex» u.val = 1) →
      (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →
        χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) →
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
          ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
            (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.«toComplex» z else 0) / 4

/-- Weight-two Gaussian theta theorem for moduli `m ≠ 4` divisible by `8`. -/
def H2 : Prop := ∀ (m : ℕ), 0 < m → 4 ∣ m → m ≠ 4 → 8 ∣ m →
    ∀ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
      let q := Ideal.Quotient.«mk» (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.«toComplex» u.val = 1) →
      (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →
        χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) →
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
          ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
            (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.«toComplex» z else 0) / 4

/-- Weight-two Gaussian theta theorem for moduli `m ≠ 4` with `v_2(m) = 2` (`¬ 8 ∣ m`). -/
def H3 : Prop := ∀ (m : ℕ), 0 < m → 4 ∣ m → m ≠ 4 → ¬ (8 ∣ m) →
    ∀ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
      let q := Ideal.Quotient.«mk» (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.«toComplex» u.val = 1) →
      (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →
        χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) →
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
          ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
            (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.«toComplex» z else 0) / 4

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1.H2 := by
  intro h1 h2 h3 m hm h4
  by_cases hm4 : m = 4
  · exact h1 m hm h4 hm4
  · by_cases hm8 : 8 ∣ m
    · exact h2 m hm h4 hm4 hm8
    · exact h3 m hm h4 hm4 hm8

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H2_R1
