import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the no-dyadic-tower hypothesis for base-changed curves with `j ≠ 1728`
and a rational 2-torsion point over a degree-1 or degree-3 number field `L`
into its two field-degree regimes:
- `H1`: `[L : ℚ] = 1` (the curve already has a rational 2-isogeny over `ℚ`).
- `H2`: `[L : ℚ] = 3` (the 2-division cubic is irreducible and `L` is cubic).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1_H2_R1

/-- Absence of a dyadic division tower in Sha when `[L : ℚ] = 1` (`j ≠ 1728`, rational 2-torsion). -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : Type) [Field L] [NumberField L] [Algebra ℚ L] [DecidableEq L],
    Module.finrank ℚ L = 1 → E.«j» ≠ 1728 →
    (∃ P : (E.baseChange L).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ¬ ∃ x : ℕ → (E.baseChange L).tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n+1) = x n

/-- Absence of a dyadic division tower in Sha when `[L : ℚ] = 3` (`j ≠ 1728`, cubic 2-torsion field). -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : Type) [Field L] [NumberField L] [Algebra ℚ L] [DecidableEq L],
    Module.finrank ℚ L = 3 → E.«j» ≠ 1728 →
    (∃ P : (E.baseChange L).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ¬ ∃ x : ℕ → (E.baseChange L).tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n+1) = x n

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1.H2 := by
  intro hdeg1 hdeg3 E hE L hF hNF hAlg hDec hdeg hj hP
  rcases hdeg with h1 | h3
  · exact hdeg1 E L h1 hj hP
  · exact hdeg3 E L h3 hj hP

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1_H2_R1
