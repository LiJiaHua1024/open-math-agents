import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the rank-at-most-one bound for rational elliptic curves of analytic rank one
by the presence of a nontrivial rational 2-torsion point:
- `H1`: curves with a nontrivial rational 2-torsion point (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`).
- `H2`: curves with trivial rational 2-torsion (`∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R2

/-- Rank-at-most-one bound at analytic rank one for curves with nontrivial rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Module.rank ℤ E.Point ≤ 1

/-- Rank-at-most-one bound at analytic rank one for curves with trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    (∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) →
    Module.rank ℤ E.Point ≤ 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1.H2 := by
  intro h1 h2 E _ L hL hord
  classical
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E L hL hord ht
  · refine h2 E L hL hord ?_
    intro P hP
    by_cases h0 : P = 0
    · exact h0
    · exact False.elim (ht ⟨P, h0, hP⟩)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R2
