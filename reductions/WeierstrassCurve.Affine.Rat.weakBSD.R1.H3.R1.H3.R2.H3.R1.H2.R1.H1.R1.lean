import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Separates the lower analytic-rank descent bound `M ≤ 2 * 2 ^ a` (where `M = |E(ℚ)/U| * |V|`)
into two independent components:
- `H1`: analytic vanishing order existence and Mordell-Weil 2-descent quotient bound
  `|E(ℚ)/U| ≤ 2 * 2 ^ a` (independent of the Tate-Shafarevich group).
- `H2`: triviality of the 2-torsion in the 2-divisible subgroup of `Sha(E/ℚ)`,
  namely `|V| = 1` (independent of modular forms and L-functions).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1_H1_R1

open UpperHalfPlane

/-- Existence of the central vanishing order `a` together with the Mordell-Weil 2-descent
quotient upper bound `Nat.card (E.Point ⧸ U) ≤ 2 * 2 ^ a`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).«coeff» n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a ∧
      Nat.card (E.Point ⧸ U) ≤ 2 * 2 ^ a

/-- Triviality of the 2-torsion inside the 2-divisible subgroup of `Sha(E/ℚ)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    Nat.card V = 1

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 E _ N _ f hm U V M
  have h1' :
      ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a ∧
        Nat.card (E.Point ⧸ U) ≤ 2 * 2 ^ a := h1 E N f hm
  obtain ⟨a, ha, hU⟩ := h1'
  have hV : Nat.card V = 1 := h2 E
  refine ⟨a, ha, ?_⟩
  change Nat.card (E.Point ⧸ U) * Nat.card V ≤ 2 * 2 ^ a
  rw [hV, mul_one]
  exact hU

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1_H1_R1
