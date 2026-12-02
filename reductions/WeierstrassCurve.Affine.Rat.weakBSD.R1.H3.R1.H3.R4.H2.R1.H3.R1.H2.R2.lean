import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the higher-analytic-rank single-level finite descent count bound
(`j ≥ 2`, `0 < X n < 2 ^ ((j + 2) * n)`) into three disjoint arithmetic
regimes by `j`-invariant:
- `H1`: extra-automorphism CM curves (`E.«j» = 0` or `E.«j» = 1728`).
- `H2`: curves with integral `j`-invariant outside `{0, 1728}`
  (`E.«j» ≠ 0`, `E.«j» ≠ 1728`, `E.«j».den = 1`).
- `H3`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R2

/-- Single-level finite descent count bound at analytic order `j ≥ 2` for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» = 0 ∨ E.«j» = 1728 →
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
      let X := fun n : ℕ => Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) (2^n)).range) *
        Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
      ∀ j : ℕ, 2 ≤ j → (∀ i < j, iteratedDeriv i F 1 = 0) → iteratedDeriv j F 1 ≠ 0 →
        ∃ n : ℕ, 0 < n ∧ 0 < X n ∧ X n < 2^((j+2)*n)

/-- Single-level finite descent count bound at analytic order `j ≥ 2` for curves with integral `j`-invariant outside `{0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ≠ 0 → E.«j» ≠ 1728 → E.«j».den = 1 →
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
      let X := fun n : ℕ => Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) (2^n)).range) *
        Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
      ∀ j : ℕ, 2 ≤ j → (∀ i < j, iteratedDeriv i F 1 = 0) → iteratedDeriv j F 1 ≠ 0 →
        ∃ n : ℕ, 0 < n ∧ 0 < X n ∧ X n < 2^((j+2)*n)

/-- Single-level finite descent count bound at analytic order `j ≥ 2` for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
      let X := fun n : ℕ => Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) (2^n)).range) *
        Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
      ∀ j : ℕ, 2 ≤ j → (∀ i < j, iteratedDeriv i F 1 = 0) → iteratedDeriv j F 1 ≠ 0 →
        ∃ n : ℕ, 0 < n ∧ 0 < X n ∧ X n < 2^((j+2)*n)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 E _
  by_cases hj0 : E.«j» = 0
  · exact h1 E (Or.inl hj0)
  · by_cases hj1728 : E.«j» = 1728
    · exact h1 E (Or.inr hj1728)
    · by_cases hden : E.«j».den = 1
      · exact h2 E hj0 hj1728 hden
      · exact h3 E hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R2
