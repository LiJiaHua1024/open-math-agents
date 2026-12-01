import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the construction of an imaginary quadratic Heegner field `K` with simple
base-change central zero into the two classical analytic-rank regimes at `s = 1`:
- `H1`: analytic rank 0 (`L(f, 1) ≠ 0`), requiring a quadratic twist with a simple
  central zero (Bump-Friedberg-Hoffstein / Murty-Murty).
- `H2`: analytic rank 1 (`L(f, 1) = 0` and `L'(f, 1) ≠ 0`), requiring a quadratic
  twist nonvanishing at `s = 1` (Waldspurger / Friedberg-Hoffstein).
-/

open NumberField
open scoped MatrixGroups ModularForm

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1

/-- Analytic rank 0 case: when `L(f, 1) ≠ 0`, there exists a Heegner imaginary
quadratic field `K` where `E` base-changed to `K` has simple central order 1. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    ∃ (K : Type) (fieldK : Field K),
      letI : Field K := fieldK
      ∃ (nfK : NumberField K),
        letI : NumberField K := nfK
        ∃ (decK : DecidableEq K),
          letI : DecidableEq K := decK
          Module.finrank ℚ K = 2 ∧ IsTotallyComplex K ∧
          (∀ q : ℕ, q.Prime → q ∣ N →
            (Ideal.primesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) (𝓞 K)).ncard = 2) ∧
          ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) L ∧
            meromorphicOrderAt L 1 = 1

/-- Analytic rank 1 case: when `L(f, 1) = 0` and `L'(f, 1) ≠ 0`, there exists a
Heegner imaginary quadratic field `K` preserving simple central order 1. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    ∃ (K : Type) (fieldK : Field K),
      letI : Field K := fieldK
      ∃ (nfK : NumberField K),
        letI : NumberField K := nfK
        ∃ (decK : DecidableEq K),
          letI : DecidableEq K := decK
          Module.finrank ℚ K = 2 ∧ IsTotallyComplex K ∧
          (∀ q : ℕ, q.Prime → q ∣ N →
            (Ideal.primesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) (𝓞 K)).ncard = 2) ∧
          ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) L ∧
            meromorphicOrderAt L 1 = 1

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1.H1 := by
  intro h0 h1 E _ N _ f hf hcen
  rcases hcen with hL | hd
  · exact h0 E N f hf hL
  · by_cases hL : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0
    · exact h1 E N f hf hL hd
    · exact h0 E N f hf hL

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1
