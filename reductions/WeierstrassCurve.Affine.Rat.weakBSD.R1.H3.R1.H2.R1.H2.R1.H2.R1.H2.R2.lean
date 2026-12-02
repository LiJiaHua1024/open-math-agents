import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the global conjugate-reflection and conductor-power normalization of
twisted Hasse-Weil L-functions into three disjoint arithmetic regimes by
`j`-invariant:
- `H1`: extra-automorphism CM curves (`E.«j» = 0` or `E.«j» = 1728`).
- `H2`: curves with integral `j`-invariant outside `{0, 1728}`
  (`E.«j» ≠ 0`, `E.«j» ≠ 1728`, `E.«j».den = 1`).
- `H3`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-- Global conjugate-reflection and conductor-power normalization for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» = 0 ∨ E.«j» = 1728 →
    ∃ N : ℕ, 0 < N ∧
      ∀ (q : ℕ) [NeZero q], N ∣ q → ∀ χ : DirichletCharacter ℂ q,
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
          (∀ s : ℂ, 3 / 2 < s.«re» →
            F s = (q : ℂ) ^ (s - 1) *
              (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
              LSeries (fun n : ℕ ↦ let g := n.gcd q
                (E.LFunction n : ℂ) * (χ.primitiveCharacter⁻¹ ((n / g : ℕ) : ZMod χ.conductor) *
                  gaussSum χ (ZMod.stdAddChar.mulShift (g : ZMod q)))) s) ∧
          ∀ s : ℂ, F (2 - starRingEnd ℂ s) = -starRingEnd ℂ (F s)

/-- Global conjugate-reflection and conductor-power normalization for curves with integral `j`-invariant outside `{0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ≠ 0 → E.«j» ≠ 1728 → E.«j».den = 1 →
    ∃ N : ℕ, 0 < N ∧
      ∀ (q : ℕ) [NeZero q], N ∣ q → ∀ χ : DirichletCharacter ℂ q,
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
          (∀ s : ℂ, 3 / 2 < s.«re» →
            F s = (q : ℂ) ^ (s - 1) *
              (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
              LSeries (fun n : ℕ ↦ let g := n.gcd q
                (E.LFunction n : ℂ) * (χ.primitiveCharacter⁻¹ ((n / g : ℕ) : ZMod χ.conductor) *
                  gaussSum χ (ZMod.stdAddChar.mulShift (g : ZMod q)))) s) ∧
          ∀ s : ℂ, F (2 - starRingEnd ℂ s) = -starRingEnd ℂ (F s)

/-- Global conjugate-reflection and conductor-power normalization for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ N : ℕ, 0 < N ∧
      ∀ (q : ℕ) [NeZero q], N ∣ q → ∀ χ : DirichletCharacter ℂ q,
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
          (∀ s : ℂ, 3 / 2 < s.«re» →
            F s = (q : ℂ) ^ (s - 1) *
              (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
              LSeries (fun n : ℕ ↦ let g := n.gcd q
                (E.LFunction n : ℂ) * (χ.primitiveCharacter⁻¹ ((n / g : ℕ) : ZMod χ.conductor) *
                  gaussSum χ (ZMod.stdAddChar.mulShift (g : ZMod q)))) s) ∧
          ∀ s : ℂ, F (2 - starRingEnd ℂ s) = -starRingEnd ℂ (F s)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 E _
  by_cases hj0 : E.«j» = 0
  · exact h1 E (Or.inl hj0)
  · by_cases hj1728 : E.«j» = 1728
    · exact h1 E (Or.inr hj1728)
    · by_cases hden : E.«j».den = 1
      · exact h2 E hj0 hj1728 hden
      · exact h3 E hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R2
