import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the corank-zero even central nonvanishing step by the rational
two-torsion structure of the elliptic curve into two complementary regimes:
- `H1`: Curves with a unique nonzero rational two-torsion point (cyclic two-torsion).
- `H2`: Curves with two distinct nonzero rational two-torsion points (full rational two-torsion).
-/

open Filter WeierstrassCurve
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1

/-- Central nonvanishing at corank zero when the rational two-torsion subgroup has order two. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 ∧
      ∀ Q : E.Point, Q ≠ 0 → (2 : ℕ) • Q = 0 → Q = P) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point = 0 → Nat.«log» 2 (Nat.card V) = 0 →
    ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → A 1 ≠ 0

/-- Central nonvanishing at corank zero when the curve has full rational two-torsion. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P Q : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 ∧ Q ≠ 0 ∧ (2 : ℕ) • Q = 0 ∧ Q ≠ P) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point = 0 → Nat.«log» 2 (Nat.card V) = 0 →
    ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → A 1 ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1.H2 := by
  intro hcyc hfull E hE L hL hP
  dsimp only
  intro hc A ha hagree
  have hr : Module.finrank ℤ E.Point = 0 := by omega
  have hv : Nat.«log» 2 (Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}) = 0 := by omega
  obtain ⟨P, hP0, hP2⟩ := hP
  by_cases hother : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0 ∧ Q ≠ P
  · obtain ⟨Q, hQ0, hQ2, hQP⟩ := hother
    exact hfull E L hL ⟨P, Q, hP0, hP2, hQ0, hQ2, hQP⟩ hr hv A ha hagree
  · refine hcyc E L hL ⟨P, hP0, hP2, ?_⟩ hr hv A ha hagree
    intro Q hQ0 hQ2
    by_contra hQP
    exact hother ⟨Q, hQ0, hQ2, hQP⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1
