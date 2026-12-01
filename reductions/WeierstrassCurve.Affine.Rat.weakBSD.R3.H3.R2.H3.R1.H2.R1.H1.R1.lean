import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Separates the rank-one Gross-Zagier-Kolyvagin finite-index theorem into two classical stages:
- `H1`: Gross-Zagier nonvanishing gives a rational point `P` of infinite order when `ord(L, 1) = 1`.
- `H2`: Kolyvagin's rank-one bound implies any infinite-order point `P` generates a finite-index subgroup of `E(Q)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R1_H1_R1

open WeierstrassCurve NumberField IsDedekindDomain

/-- Gross-Zagier existence of a non-torsion rational point when the analytic rank is one. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

/-- Kolyvagin finite-index theorem: at analytic rank one, any non-torsion point has finite index in `E(Q)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∀ P : E.Point, (∀ n : ℕ, n ≠ 0 → n • P ≠ 0) →
    Finite (E.Point ⧸ Submodule.span ℤ ({P} : Set E.Point))

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R1.H1 := by
  intro hGZ hKol E _ L hL h1
  obtain ⟨P, hP⟩ := hGZ E L hL h1
  exact ⟨P, hKol E L hL h1 P hP⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R1_H1_R1
