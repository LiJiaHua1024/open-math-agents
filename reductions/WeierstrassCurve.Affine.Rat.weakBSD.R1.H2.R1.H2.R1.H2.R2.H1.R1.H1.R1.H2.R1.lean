import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the arithmetic Euler-product comparison between the registered elliptic L-function
and point counts on an integral Weierstrass model into three disjoint reduction regimes by `E.«j»`:
- `H1`: extra-automorphism CM curves (`E.«j» = 0 ∨ E.«j» = 1728`).
- `H2`: everywhere potentially good reduction outside `j ∈ {0, 1728}` (`E.«j».den = 1`).
- `H3`: potentially multiplicative reduction at some prime (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

open ArithmeticFunction Filter Polynomial
open scoped BigOperators

/-- Arithmetic Euler-product comparison for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.«j» = 0 ∨ E.«j» = 1728) →
    ∃ (W : WeierstrassCurve ℤ) (Q : Nat.Primes → ℂ[X]), W.Δ ≠ 0 ∧
      (∀ p, (Q p).coeff 0 = 1) ∧
      ((E.LFunction : ArithmeticFunction ℂ) =
        eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
          (PowerSeries.invOfUnit (Q p : PowerSeries ℂ) 1))) ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        Q p = 1 - C (((p : ℕ) : ℂ) + 1 -
          (Nat.card ((W.«map» (Int.castRingHom (ZMod (p : ℕ)))).«toAffine».Point) : ℂ)) * X
          + C (((p : ℕ) : ℂ)) * X ^ 2

/-- Arithmetic Euler-product comparison for curves with everywhere potentially good reduction and `j ∉ {0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.«j» ≠ 0 ∧ E.«j» ≠ 1728 ∧ E.«j».den = 1) →
    ∃ (W : WeierstrassCurve ℤ) (Q : Nat.Primes → ℂ[X]), W.Δ ≠ 0 ∧
      (∀ p, (Q p).coeff 0 = 1) ∧
      ((E.LFunction : ArithmeticFunction ℂ) =
        eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
          (PowerSeries.invOfUnit (Q p : PowerSeries ℂ) 1))) ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        Q p = 1 - C (((p : ℕ) : ℂ) + 1 -
          (Nat.card ((W.«map» (Int.castRingHom (ZMod (p : ℕ)))).«toAffine».Point) : ℂ)) * X
          + C (((p : ℕ) : ℂ)) * X ^ 2

/-- Arithmetic Euler-product comparison for curves with potentially multiplicative reduction (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ (W : WeierstrassCurve ℤ) (Q : Nat.Primes → ℂ[X]), W.Δ ≠ 0 ∧
      (∀ p, (Q p).coeff 0 = 1) ∧
      ((E.LFunction : ArithmeticFunction ℂ) =
        eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
          (PowerSeries.invOfUnit (Q p : PowerSeries ℂ) 1))) ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        Q p = 1 - C (((p : ℕ) : ℂ) + 1 -
          (Nat.card ((W.«map» (Int.castRingHom (ZMod (p : ℕ)))).«toAffine».Point) : ℂ)) * X
          + C (((p : ℕ) : ℂ)) * X ^ 2

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro hcm hgood hmult E _
  by_cases h0 : E.«j» = 0
  · exact hcm E (Or.inl h0)
  · by_cases h1728 : E.«j» = 1728
    · exact hcm E (Or.inr h1728)
    · by_cases hden : E.«j».den = 1
      · exact hgood E ⟨h0, h1728, hden⟩
      · exact hmult E hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
