import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1_H2_R2
-- Credit: @LiJiaHua1024

/-!
Splits the upper analytic bound `2 ^ a ≤ 2 * M` (with one exponent of slack)
by analytic rank regime:
- `H1`: positivity of the 2-descent product (`1 ≤ M`) in the low-rank regime `a ≤ 1`.
- `H2`: the upper analytic bound `2 ^ a ≤ 2 * M` in the high-rank regime `2 ≤ a`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1_H2_R2

open Complex Filter Topology UpperHalfPlane

/-- Positivity of the 2-descent product `M` in the low analytic rank regime `a ≤ 1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let M := Nat.card (E.Point ⧸ U) * Nat.card V
    ∀ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a →
      a ≤ 1 → 1 ≤ M

/-- Upper analytic bound with one exponent of slack in the high-rank regime `2 ≤ a`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let M := Nat.card (E.Point ⧸ U) * Nat.card V
    ∀ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a →
      2 ≤ a → 2 ^ a ≤ 2 * M

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1.H2 := by
  intro hlow hhigh E hE N hN f hf U V M a ha
  by_cases h : a ≤ 1
  · have hM : 1 ≤ M := hlow E N f hf a ha h
    have h2a : 2 ^ a ≤ 2 := by
      match a, h with
      | 0, _ => decide
      | 1, _ => decide
      | _ + 2, h => omega
    omega
  · exact hhigh E N f hf a ha (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1_H2_R2
