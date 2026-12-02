import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the finite-Dirichlet-convolution modularity step
(`(E.LFunction : ArithmeticFunction ℂ) * A = g * B` with finitely supported
`A`, `B` and `A 1 = 1`) into three disjoint arithmetic regimes by
`j`-invariant:
- `H1`: extra-automorphism CM curves (`E.«j» = 0` or `E.«j» = 1728`).
- `H2`: curves with integral `j`-invariant outside `{0, 1728}`
  (`E.«j» ≠ 0`, `E.«j» ≠ 1728`, `E.«j».den = 1`).
- `H3`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R2

/-- Finite-Dirichlet-convolution modularity for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» = 0 ∨ E.«j» = 1728 →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (g A B : ArithmeticFunction ℂ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = g n) ∧
      (Function.«support» A).Finite ∧ (Function.«support» B).Finite ∧ A 1 = 1 ∧
      (E.LFunction : ArithmeticFunction ℂ) * A = g * B

/-- Finite-Dirichlet-convolution modularity for curves with integral `j`-invariant outside `{0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ≠ 0 → E.«j» ≠ 1728 → E.«j».den = 1 →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (g A B : ArithmeticFunction ℂ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = g n) ∧
      (Function.«support» A).Finite ∧ (Function.«support» B).Finite ∧ A 1 = 1 ∧
      (E.LFunction : ArithmeticFunction ℂ) * A = g * B

/-- Finite-Dirichlet-convolution modularity for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (g A B : ArithmeticFunction ℂ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = g n) ∧
      (Function.«support» A).Finite ∧ (Function.«support» B).Finite ∧ A 1 = 1 ∧
      (E.LFunction : ArithmeticFunction ℂ) * A = g * B

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 h3 E _
  by_cases hj0 : E.«j» = 0
  · exact h1 E (Or.inl hj0)
  · by_cases hj1728 : E.«j» = 1728
    · exact h1 E (Or.inr hj1728)
    · by_cases hden : E.«j».den = 1
      · exact h2 E hj0 hj1728 hden
      · exact h3 E hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R2
