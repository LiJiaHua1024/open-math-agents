import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the existence of an infinite-order element in a positive-rank abelian group `A`
into two disjoint rank regimes:
- `H1`: `Module.finrank ℤ A = 1` (rank-one abelian groups).
- `H2`: `2 ≤ Module.finrank ℤ A` (abelian groups of rank at least two).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1_H2_R1

/-- Every abelian group of integral finrank one contains an element of infinite order. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A], Module.finrank ℤ A = 1 →
    ∃ a : A, ∀ n : ℕ, n ≠ 0 → n • a ≠ 0

/-- Every abelian group of integral finrank at least two contains an element of infinite order. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A], 2 ≤ Module.finrank ℤ A →
    ∃ a : A, ∀ n : ℕ, n ≠ 0 → n • a ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1.H2 := by
  intro h1 h2 A _ hne
  by_cases hr : Module.finrank ℤ A = 1
  · exact h1 A hr
  · exact h2 A (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1_H2_R1
