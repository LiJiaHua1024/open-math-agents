import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H3.R1.H2.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the triviality of infinitely 2-divisible 2-torsion elements in a finite abelian
group into two elementary arithmetic facts:
- `H1`: Lagrange's theorem (every element of a finite abelian group `A` is annihilated
  by `Nat.card A`).
- `H2`: 2-adic factorization of positive integers (`n = 2 ^ k * m` with `Odd m`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H2_R1

/-- Lagrange's theorem for finite abelian groups: every element is annihilated by the
cardinality of the group. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A], ∀ y : A, (Nat.card A : ℕ) • y = 0

/-- 2-adic factorization of positive natural numbers: every positive integer factors as
a power of 2 times an odd number. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1.H2 := by
  intro h1 h2 A _ _ x hx2 hdiv
  haveI : Nonempty A := ⟨x⟩
  obtain ⟨k, m, hm_odd, hcard⟩ := h2 (Nat.card A) Nat.card_pos
  obtain ⟨y, hy⟩ := hdiv k
  have hmx0 : m • x = 0 := by
    rw [← hy, ← mul_smul, Nat.mul_comm, ← hcard]
    exact h1 A y
  rcases hm_odd with ⟨r, rfl⟩
  have hmx : (2 * r + 1) • x = x := by
    rw [add_smul, Nat.mul_comm 2 r, mul_smul, hx2, smul_zero, zero_add, one_smul]
  exact hmx.symm.trans hmx0

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H2_R1
