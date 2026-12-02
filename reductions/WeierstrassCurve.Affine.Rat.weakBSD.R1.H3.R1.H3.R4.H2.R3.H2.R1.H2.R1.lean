import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the triviality of infinitely `2`-divisible `2`-torsion elements in a finite
additive abelian group into two group-theoretic lemmas:
- `H1`: existence of an exponent of the form `2 ^ k * m` with `m` odd annihilating the group.
- `H2`: any odd natural multiple acts as the identity on a `2`-torsion element.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1_H2_R1

/-- Every finite additive abelian group has an exponent of the form `2 ^ k * m` with `m` odd. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A],
    ∃ (k m : ℕ), Odd m ∧ ∀ y : A, (2 ^ k * m : ℕ) • y = 0

/-- Any odd natural multiple fixes every `2`-torsion element of an additive abelian group. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] (x : A) (m : ℕ),
    (2 : ℕ) • x = 0 → Odd m → m • x = x

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1.H2 := by
  intro hexp hodd A _ _ x hx hdiv
  obtain ⟨k, m, hm, hkill⟩ := hexp A
  obtain ⟨y, hy⟩ := hdiv k
  have h1 : m • x = x := hodd A x m hx hm
  have h2 : (m * 2 ^ k) • y = 0 := by
    rw [Nat.mul_comm]
    exact hkill y
  rw [mul_smul, hy] at h2
  exact Eq.trans h1.symm h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1_H2_R1
