import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the `p`-primary exponent bound on the Tate-Shafarevich group over a Heegner
imaginary quadratic field `K` into three disjoint prime regimes relative to the
modular level `N`:
- `H1`: `p = 2` (the even prime).
- `H2`: `p ≠ 2` with `p ∣ N` (odd primes of bad reduction dividing the level).
- `H3`: `p ≠ 2` with `¬ p ∣ N` (odd primes of good reduction coprime to the level).
-/

open NumberField
open scoped MatrixGroups ModularForm

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1

/-- Even prime case (`p = 2`) for the `p`-primary exponent bound over `K`. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → IsTotallyComplex K →
      (∀ q : ℕ, q.Prime → q ∣ N →
        (Ideal.primesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) (𝓞 K)).ncard = 2) →
      ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) L →
        meromorphicOrderAt L 1 = 1 →
        ∀ p : ℕ, p.Prime → p = 2 → ∃ k : ℕ, ∀ x : (E.baseChange K).tateShafarevich,
          (∃ n : ℕ, p ^ n • x = 0) → p ^ k • x = 0

/-- Odd bad-reduction primes (`p ≠ 2`, `p ∣ N`) for the `p`-primary exponent bound over `K`. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → IsTotallyComplex K →
      (∀ q : ℕ, q.Prime → q ∣ N →
        (Ideal.primesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) (𝓞 K)).ncard = 2) →
      ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) L →
        meromorphicOrderAt L 1 = 1 →
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ N → ∃ k : ℕ, ∀ x : (E.baseChange K).tateShafarevich,
          (∃ n : ℕ, p ^ n • x = 0) → p ^ k • x = 0

/-- Odd good-reduction primes (`p ≠ 2`, `¬ p ∣ N`) for the `p`-primary exponent bound over `K`. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → IsTotallyComplex K →
      (∀ q : ℕ, q.Prime → q ∣ N →
        (Ideal.primesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) (𝓞 K)).ncard = 2) →
      ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) L →
        meromorphicOrderAt L 1 = 1 →
        ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ N → ∃ k : ℕ, ∀ x : (E.baseChange K).tateShafarevich,
          (∃ n : ℕ, p ^ n • x = 0) → p ^ k • x = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1.H2 := by
  intro h2 hbad hgood E _ N _ f hf K _ _ _ hdeg hc hsplit L hL h1 p hp
  by_cases hp2 : p = 2
  · exact h2 E N f hf K hdeg hc hsplit L hL h1 p hp hp2
  · by_cases hdiv : p ∣ N
    · exact hbad E N f hf K hdeg hc hsplit L hL h1 p hp hp2 hdiv
    · exact hgood E N f hf K hdeg hc hsplit L hL h1 p hp hp2 hdiv

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1
