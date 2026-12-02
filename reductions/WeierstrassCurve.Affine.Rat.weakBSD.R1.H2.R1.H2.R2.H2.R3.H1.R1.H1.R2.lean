import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1.R1.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Separates the existence of a meromorphic continuation of the Hasse-Weil L-function
with finite order of vanishing at `s = 1` (`H1`) from the conditional 2-parity theorem
of Dokchitser-Dokchitser (`H2`), which equates the parity of the analytic order to
the parity of the Mordell-Weil rank plus the 2-divisible Sha corank.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H1_R2

open WeierstrassCurve

/-- Meromorphic continuation and finite order at `s = 1` for the Hasse-Weil L-function of `E / Q`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

/-- Conditional 2-parity theorem relating the analytic order at `s = 1` to the 2-infinity Selmer corank. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    a % 2 = (Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V)) % 2

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1.H1 := by
  intro hCont hPar E _
  obtain ⟨L, a, hL, ha⟩ := hCont E
  exact ⟨L, a, hL, ha, hPar E L a hL ha⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H1_R2
