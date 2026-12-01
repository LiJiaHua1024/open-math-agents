import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits modularity for quartic twists `y^2 = x^3 + a*x` (`a : ℚ`, `a ≠ 0`) into three disjoint
arithmetic regimes by integrality and sign of `a`:
- `H1`: positive integral models (`0 < a` and `a.den = 1`).
- `H2`: negative integral models (`a < 0` and `a.den = 1`).
- `H3`: non-integral rational models (`a.den ≠ 1`), reducible by fourth-power denominator clearing.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H3_R1

open WeierstrassCurve ModularForm Matrix MatrixGroups

/-- Modularity for positive integral quartic twists `y^2 = x^3 + a*x` (`0 < a`, `a.den = 1`). -/
def H1 : Prop :=
  ∀ a : ℚ, a ≠ 0 → 0 < a → a.den = 1 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, a, 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

/-- Modularity for negative integral quartic twists `y^2 = x^3 + a*x` (`a < 0`, `a.den = 1`). -/
def H2 : Prop :=
  ∀ a : ℚ, a ≠ 0 → a < 0 → a.den = 1 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, a, 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

/-- Modularity for non-integral rational quartic twists `y^2 = x^3 + a*x` (`a.den ≠ 1`). -/
def H3 : Prop :=
  ∀ a : ℚ, a ≠ 0 → a.den ≠ 1 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, a, 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1.H3 := by
  intro hpos hneg hnonint a ha
  by_cases hden : a.den = 1
  · rcases lt_or_gt_of_ne ha with hlt | hgt
    · exact hneg a ha hlt hden
    · exact hpos a ha hgt hden
  · exact hnonint a ha hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H3_R1
