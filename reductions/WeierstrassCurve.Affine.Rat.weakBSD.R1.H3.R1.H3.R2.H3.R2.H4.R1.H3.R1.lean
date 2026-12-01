import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4.R1.H3
-- Credit: @LiJiaHua1024

/-!
Decouples the Tate-Shafarevich divisible-subgroup factor from the high-rank analytic-order bound:
- `H1`: Triviality of the 2-torsion in the 2-divisible subgroup of `Sha(E/Q)` (`Nat.card V = 1`).
- `H2`: Pure Mordell-Weil rank bound excluding central analytic order `a >= c + 2` of the same
  parity when `c >= 2` and `Nat.card (E(Q) / U) = 2 ^ c`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1_H3_R1

/-- The 2-torsion inside the 2-divisible subgroup of `Sha(E/Q)` is trivial. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    Nat.card V = 1

/-- Pure Mordell-Weil rank bound excluding central analytic orders `a >= c + 2` of the same parity. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    ∀ c a : ℕ, 2 ≤ c → c + 2 ≤ a → a % 2 = c % 2 →
      Nat.card (E.Point ⧸ U) = 2 ^ c →
      analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ a

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1.H3 := by
  intro hV hbound E _ N _ f hmatch U V c a hc hca hpar hcard
  have hV1 : Nat.card V = 1 := hV E
  rw [hV1, mul_one] at hcard
  exact hbound E N f hmatch c a hc hca hpar hcard

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1_H3_R1
