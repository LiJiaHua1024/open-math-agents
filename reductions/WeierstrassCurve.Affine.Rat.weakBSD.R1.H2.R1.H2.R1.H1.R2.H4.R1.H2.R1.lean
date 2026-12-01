import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H4.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H4.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the finite abelian group prime-torsion bound into Lagrange divisibility
and a prime-threshold annihilation criterion using `B = Nat.card A`:
- `H1`: For every element `x` in a finite additive abelian group `A`, `addOrderOf x ∣ Nat.card A`.
- `H2`: For any prime `p > Nat.card A`, `addOrderOf x ∣ Nat.card A` and `p • x = 0` imply `x = 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1_H2_R1

/-- Lagrange divisibility: the additive order of any element in a finite additive abelian group divides `Nat.card A`. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A] (x : A),
    addOrderOf x ∣ Nat.card A

/-- No prime strictly exceeding `Nat.card A` can annihilate a nonzero element whose additive order divides `Nat.card A`. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A] (p : ℕ), p.Prime → Nat.card A < p →
    ∀ x : A, addOrderOf x ∣ Nat.card A → p • x = 0 → x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1.H2 := by
  intro hlag hprime A _ _
  exact ⟨Nat.card A, fun p hp hlt x hx => hprime A p hp hlt x (hlag A x) hx⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1_H2_R1
