import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits classical modularity for integral Weierstrass equations by the sign of
the discriminant, separating curves with two real connected components (`0 < W.Δ`)
from curves with a single real connected component (`W.Δ < 0`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

open ArithmeticFunction Filter Polynomial

/-- Classical modularity for integral Weierstrass models with positive discriminant. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, 0 < W.Δ →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (P : Nat.Primes → ℂ[X]),
      (∀ p, (P p).coeff 0 = 1) ∧
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n =
        eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
          (PowerSeries.invOfUnit (P p : PowerSeries ℂ) 1)) n) ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        P p = 1 - C (((p : ℕ) : ℂ) + 1 -
          (Nat.card ((W.«map» (Int.castRingHom (ZMod (p : ℕ)))).«toAffine».Point) : ℂ)) * X
          + C (((p : ℕ) : ℂ)) * X ^ 2

/-- Classical modularity for integral Weierstrass models with negative discriminant. -/
def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ < 0 →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (P : Nat.Primes → ℂ[X]),
      (∀ p, (P p).coeff 0 = 1) ∧
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n =
        eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
          (PowerSeries.invOfUnit (P p : PowerSeries ℂ) 1)) n) ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        P p = 1 - C (((p : ℕ) : ℂ) + 1 -
          (Nat.card ((W.«map» (Int.castRingHom (ZMod (p : ℕ)))).«toAffine».Point) : ℂ)) * X
          + C (((p : ℕ) : ℂ)) * X ^ 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro hpos hneg W hΔ
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · exact hneg W hlt
  · exact hpos W hgt

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
