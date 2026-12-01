import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits modularity away from a finite set of additive places for short Weierstrass curves
`y^2 = x^3 + A x + B` over `ℚ` into three disjoint arithmetic families:
- `H1`: `A = 0` (the CM `j = 0` family `y^2 = x^3 + B`).
- `H2`: `B = 0` (the CM `j = 1728` family `y^2 = x^3 + A x`).
- `H3`: `A ≠ 0` and `B ≠ 0` (generic short Weierstrass models with `j ≠ 0, 1728`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1_H1_R1

open UpperHalfPlane IsDedekindDomain NumberField
open scoped MatrixGroups

/-- Modularity away from additive places for the CM `j = 0` family (`A = 0`). -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A = 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
    ∃ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ), 0 < N ∧
      (∀ v ∈ S, (E.baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) = 1) ∧
      ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2, ∀ n : ℕ, 0 < n →
        (∀ v ∈ S, ¬(Rat.HeightOneSpectrum.primesEquiv v).val ∣ n) →
          (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity away from additive places for the CM `j = 1728` family (`B = 0`). -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → B = 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
    ∃ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ), 0 < N ∧
      (∀ v ∈ S, (E.baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) = 1) ∧
      ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2, ∀ n : ℕ, 0 < n →
        (∀ v ∈ S, ¬(Rat.HeightOneSpectrum.primesEquiv v).val ∣ n) →
          (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity away from additive places for generic short Weierstrass models (`A ≠ 0`, `B ≠ 0`). -/
def H3 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
    ∃ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (N : ℕ), 0 < N ∧
      (∀ v ∈ S, (E.baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) = 1) ∧
      ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2, ∀ n : ℕ, 0 < n →
        (∀ v ∈ S, ¬(Rat.HeightOneSpectrum.primesEquiv v).val ∣ n) →
          (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 A B hAB
  by_cases hA : A = 0
  · exact h1 A B hAB hA
  · by_cases hB : B = 0
    · exact h2 A B hAB hB
    · exact h3 A B hAB hA hB

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1_H1_R1
