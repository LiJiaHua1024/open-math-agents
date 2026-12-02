import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R1.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R1.H2
-- Credit: @LiJiaHua1024

/-! Separate the algebraic-rank bound finrank <= a (for analytic order a >= 2) from
the purely arithmetic bound card V <= 2 on the 2-torsion of the 2-divisible subgroup
of Sha, which removes the L-function from the Sha term and yields log_2(card V) <= 1. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1_H2_R2

open WeierstrassCurve

/-- Mordell-Weil rank bounded by the analytic order a >= 2 at s = 1. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
  Module.finrank ℤ E.Point ≤ a

/-- Arithmetic bound on the persistent 2-divisible order-two layer of Sha (no L-function). -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  Nat.card V ≤ 2

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1.H2 := by
  intro h1 h2 E _ L a hL ha ha2
  dsimp only
  have hr : Module.finrank ℤ E.Point ≤ a := h1 E L a hL ha ha2
  have hv : Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x} ≤ 2 := h2 E
  have hlog : Nat.«log» 2 (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}) ≤ Nat.«log» 2 2 :=
    Nat.«log_mono_right» hv
  have hlog2 : Nat.«log» 2 2 = 1 := by decide
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1_H2_R2
