import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the low-Selmer-corank converse (`c <= 1`) into the two classical arithmetic rank cases:
- `H1`: Corank-0 converse (`c = 0`, descent product `= 1`), yielding `L(f, 1) != 0`.
- `H2`: Corank-1 converse (`c = 1`, descent product `= 2`), yielding `L'(f, 1) != 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1_H2_R1

/-- Corank-0 converse: trivial descent product implies non-vanishing of `L(f, 1)`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    Nat.card (E.Point ⧸ U) * Nat.card V = 1 →
    iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- Corank-1 converse: descent product equal to 2 implies non-vanishing of `L'(f, 1)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    Nat.card (E.Point ⧸ U) * Nat.card V = 2 →
    iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1.H2 := by
  intro h0 h1 E _ N _ f hmatch U V c hc hcard
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · rw [pow_zero] at hcard
    exact Or.inl (h0 E N f hmatch hcard)
  · rw [pow_one] at hcard
    exact Or.inr (h1 E N f hmatch hcard)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1_H2_R1
