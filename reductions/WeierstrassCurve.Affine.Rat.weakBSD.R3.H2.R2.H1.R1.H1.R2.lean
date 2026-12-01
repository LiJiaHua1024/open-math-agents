import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the existence of an auxiliary Heegner imaginary quadratic field `K / ℚ`
(splitting all primes of bad reduction of `E` with `ord_{s=1} L(E/K, s) = 1`)
for analytic rank-zero elliptic curves `E / ℚ` into three disjoint regimes:
- `H1`: curves with integral `j`-invariant (`E.«j».den = 1`, everywhere
  potentially good reduction).
- `H2`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) and a
  nontrivial rational 2-torsion point.
- `H3`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`) and no
  nontrivial rational 2-torsion point.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R2

open WeierstrassCurve NumberField IsDedekindDomain
open scoped NumberField

/-- Existence of an auxiliary Heegner imaginary quadratic field for analytic rank-zero curves with integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∀ (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K) (_ : DecidableEq K),
        Module.finrank ℚ K = 2 ∧ ¬ IsTotallyReal K ∧
        (∀ p : HeightOneSpectrum (𝓞 ℚ),
          ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
            (p.adicCompletionIntegers ℚ) →
          ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
            I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») ∧
        ∃ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U ∧
          meromorphicOrderAt U 1 = 1

/-- Existence of an auxiliary Heegner imaginary quadratic field for analytic rank-zero curves with non-integral `j`-invariant and rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∀ (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K) (_ : DecidableEq K),
        Module.finrank ℚ K = 2 ∧ ¬ IsTotallyReal K ∧
        (∀ p : HeightOneSpectrum (𝓞 ℚ),
          ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
            (p.adicCompletionIntegers ℚ) →
          ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
            I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») ∧
        ∃ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U ∧
          meromorphicOrderAt U 1 = 1

/-- Existence of an auxiliary Heegner imaginary quadratic field for analytic rank-zero curves with non-integral `j`-invariant and no rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ¬ (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∀ (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra ℚ K) (_ : DecidableEq K),
        Module.finrank ℚ K = 2 ∧ ¬ IsTotallyReal K ∧
        (∀ p : HeightOneSpectrum (𝓞 ℚ),
          ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
            (p.adicCompletionIntegers ℚ) →
          ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
            I * J = Ideal.«map» (algebraMap (𝓞 ℚ) (𝓞 K)) p.«asIdeal») ∧
        ∃ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U ∧
          meromorphicOrderAt U 1 = 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1.H1 := by
  classical
  intro h1 h2 h3 E _ L hL h0
  by_cases hj : E.«j».den = 1
  · exact h1 E hj L hL h0
  · by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E hj ht L hL h0
    · exact h3 E hj ht L hL h0

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R2
