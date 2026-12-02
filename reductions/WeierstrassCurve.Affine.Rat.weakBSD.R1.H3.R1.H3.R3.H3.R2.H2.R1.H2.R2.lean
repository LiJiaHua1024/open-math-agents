import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R2.H2.R1.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Factors the analytic-order vs 2-descent geometric base inequality `2^a * T <= D * l`
into two independent statements:
- `H1`: the unconditional Mordell-Weil 2-descent index bound `2^r * T <= D`, relating
  the 2-torsion size `T`, Mordell-Weil rank `r`, and weak Mordell-Weil quotient `D`.
- `H2`: the analytic-rank upper bound `2^a <= 2^r * l` comparing the order of vanishing
  at `s = 1` of the modular L-function to the algebraic rank and dyadic Sha growth base `l`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H2_R2

open Filter UpperHalfPlane ModularForm
open scoped Topology

/-- Unconditional Mordell-Weil 2-descent index bound relating rank, 2-torsion, and the 2-quotient. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    2 ^ Module.finrank ℤ E.Point *
      Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker» ≤
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)

/-- Analytic-rank upper bound comparing the vanishing order at `s = 1` to rank and dyadic Sha growth base. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∀ (l : ℕ) (c : ℝ), 0 < l → 0 < c →
    Tendsto (fun n : ℕ => (s n : ℝ) / (l : ℝ) ^ n) atTop (𝓝 c) →
    2 ^ analyticOrderNatAt L 1 ≤ 2 ^ Module.finrank ℤ E.Point * l

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1.H2 := by
  intro hMW hRank E _ N _ f hf D T s L l c hl hc hs
  have h1 : 2 ^ Module.finrank ℤ E.Point * T ≤ D := hMW E
  have h2 : 2 ^ analyticOrderNatAt L 1 ≤ 2 ^ Module.finrank ℤ E.Point * l :=
    hRank E N f hf l c hl hc hs
  exact Nat.le_trans (Nat.mul_le_mul_right T h2)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_right_comm (2 ^ Module.finrank ℤ E.Point) l T))
      (Nat.mul_le_mul_right l h1))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H2_R2
