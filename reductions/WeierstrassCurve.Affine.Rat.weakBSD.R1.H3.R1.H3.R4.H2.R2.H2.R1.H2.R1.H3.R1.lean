import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R2.H2.R1.H2.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R2.H2.R1.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the static rank/corank comparison for primitive nonsplit models into two
independent arithmetic components:
- `H1`: Triviality of the infinitely 2-divisible 2-torsion subgroup of `Sha(W/Q)`.
- `H2`: Equality between the algebraic Mordell-Weil rank and the central analytic order `d`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1_H3_R1

/-- The infinitely 2-divisible 2-torsion subgroup of `Sha(W/Q)` is trivial. -/
def H1 : Prop :=
  ∀ A B : ℤ, B ≠ 0 → A ^ 2 ≠ 4 * B → ¬ IsSquare (A ^ 2 - 4 * B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 2 ∣ A ∧ (m : ℤ) ^ 4 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, A, 0, B, 0⟩
    let V := {x : W.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Nat.card V = 1

/-- The Mordell-Weil rank equals the central analytic vanishing order `d`. -/
def H2 : Prop :=
  ∀ A B : ℤ, B ≠ 0 → A ^ 2 ≠ 4 * B → ¬ IsSquare (A ^ 2 - 4 * B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 2 ∣ A ∧ (m : ℤ) ^ 4 ∣ B)) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, A, 0, B, 0⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (d : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j < d, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv d (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      Module.finrank ℤ W.Point = d

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1.H3 := by
  intro hdiv hrank A B hb hd hs hp W N hn f d hmatch hz hne V
  haveI : NeZero N := hn
  have hV : Nat.card V = 1 := hdiv A B hb hd hs hp
  have hr : Module.finrank ℤ W.Point = d := hrank A B hb hd hs hp N f d hmatch hz hne
  rw [hV, hr, Nat.mul_one]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1_H3_R1
