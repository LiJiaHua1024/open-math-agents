import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1_H1_R2
-- Credit: @LiJiaHua1024

/-!
Splits the cofinal 2-primary Selmer parity comparison into an algebraic descent
step and the 2-parity conjecture:
- `H1`: cofinal parity agreement between the dyadic quotient log and the
  algebraic rank plus 2-divisible Tate-Shafarevich corank.
- `H2`: parity agreement between the algebraic rank plus 2-divisible
  Tate-Shafarevich corank and the analytic order at `s = 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1_H1_R2

open Filter Set
open scoped Topology

/-- Cofinal parity agreement between the dyadic quotient log and the 2-Selmer corank. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ᶠ n in atTop, Nat.log 2 (D * s (n + 1) / (T * s n)) % 2 =
      (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2

/-- The 2-primary parity conjecture comparing the 2-Selmer corank with the analytic order at 1. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = analyticOrderNatAt L 1 % 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1.H1 := by
  intro harith hpar E hE N hN f hf L hord D T s
  exact Filter.Frequently.mono (harith E N f hf hord) fun _ hn => Eq.trans hn (hpar E N f hf hord)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1_H1_R2
