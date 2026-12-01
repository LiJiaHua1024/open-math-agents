import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Decomposes finiteness of `E(Q)` at analytic rank 0 into three independent components:
- `H1`: Mordell-Weil finite generation of the rational point group `E(Q)`.
- `H2`: Kolyvagin torsionness at analytic rank 0 (every rational point has finite order).
- `H3`: Pure algebra: every finitely generated torsion abelian group is finite.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1_H1_R1

/-- Mordell-Weil finite generation of the rational point group of every rational elliptic curve. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ S : Finset E.Point, Submodule.span ℤ (S : Set E.Point) = ⊤

/-- Analytic rank zero forces every rational point on `E` to be torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ P : E.Point, ∃ n : ℕ, n ≠ 0 ∧ n • P = 0

/-- A finitely generated torsion abelian group is finite. -/
def H3 : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    (∃ S : Finset A, Submodule.span ℤ (S : Set A) = ⊤) →
    (∀ P : A, ∃ n : ℕ, n ≠ 0 ∧ n • P = 0) →
    Finite A

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1.H1 := by
  intro hMW hTors hAlg E _ L hL h0
  exact hAlg E.Point (hMW E) (hTors E L hL h0)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1_H1_R1
