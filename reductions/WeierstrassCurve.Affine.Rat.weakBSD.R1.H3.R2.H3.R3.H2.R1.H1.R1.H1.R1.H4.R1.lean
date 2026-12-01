import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H4.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H4
-- Credit: @LiJiaHua1024

/-!
Splits the corank-one first-derivative nonvanishing step into the two
complementary arithmetic regimes whose sum equals one: Mordell-Weil rank one
with trivial divisible two-torsion in Sha, and Mordell-Weil rank zero with
corank-one divisible two-torsion in Sha.
-/

open Filter WeierstrassCurve
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H4_R1

/-- First-derivative nonvanishing when Mordell-Weil rank is one and divisible two-torsion in Sha is trivial. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point = 1 → Nat.«log» 2 (Nat.card V) = 0 →
    ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → deriv A 1 ≠ 0

/-- First-derivative nonvanishing when Mordell-Weil rank is zero and divisible two-torsion in Sha has corank one. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point = 0 → Nat.«log» 2 (Nat.card V) = 1 →
    ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → deriv A 1 ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1.H4 := by
  intro hrank1 hsha1 E hE L hL hP
  dsimp only
  intro hc A ha hagree
  have hsplit : (Module.finrank ℤ E.Point = 1 ∧
      Nat.«log» 2 (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}) = 0) ∨
      (Module.finrank ℤ E.Point = 0 ∧
      Nat.«log» 2 (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}) = 1) := by
    omega
  rcases hsplit with ⟨hr, hv⟩ | ⟨hr, hv⟩
  · exact hrank1 E L hL hP hr hv A ha hagree
  · exact hsha1 E L hL hP hr hv A ha hagree

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H4_R1
