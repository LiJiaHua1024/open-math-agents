import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4.R1.H1
-- Credit: @LiJiaHua1024

/-!
Separates the 2-primary Selmer parity comparison into three independent components:
- `H1`: The Mordell-Weil quotient `E(Q) / (2 E(Q) + E(Q)[2^inf])` has cardinality a power of 2.
- `H2`: The 2-torsion in the 2-divisible subgroup of `Sha(E/Q)` has cardinality a power of 2.
- `H3`: Given those two dyadic exponents `r` and `d`, the central analytic order `a` satisfies
  `a % 2 = (r + d) % 2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1_H1_R1

/-- The Mordell-Weil quotient by `2 E(Q) + E(Q)[2^inf]` has cardinality a power of 2. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ r : ℕ, Nat.card (E.Point ⧸ ((nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»)) = 2 ^ r

/-- The 2-torsion inside the 2-divisible subgroup of `Sha(E/Q)` has cardinality a power of 2. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ d : ℕ, Nat.card ((nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range) = 2 ^ d

/-- Two-primary Selmer parity comparison given the Mordell-Weil and divisible-Sha exponents. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ r d : ℕ,
      Nat.card (E.Point ⧸ ((nsmulAddMonoidHom (α := E.Point) 2).range ⊔
        ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»)) = 2 ^ r →
      Nat.card ((nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
        ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range) = 2 ^ d →
      ∀ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a →
        a % 2 = (r + d) % 2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1.H1 := by
  intro hU hV hpar E _ N _ f hmatch
  dsimp only
  obtain ⟨r, hr⟩ := hU E
  obtain ⟨d, hd⟩ := hV E
  refine ⟨r + d, ?_, ?_⟩
  · rw [hr, hd, pow_add]
  · exact hpar E N f hmatch r d hr hd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1_H1_R1
