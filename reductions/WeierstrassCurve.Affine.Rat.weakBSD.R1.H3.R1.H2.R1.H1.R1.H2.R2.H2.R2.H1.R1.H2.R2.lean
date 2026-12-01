import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits modularity for sextic twists `y^2 = x^3 + b` (`b : ℚ`, `b ≠ 0`) into three disjoint
arithmetic regimes by integrality and sign of `b`:
- `H1`: positive integral models (`0 < b` and `b.den = 1`).
- `H2`: negative integral models (`b < 0` and `b.den = 1`).
- `H3`: non-integral rational models (`b.den ≠ 1`), reducible by sixth-power denominator clearing.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H2_R2

open WeierstrassCurve ModularForm Matrix MatrixGroups

/-- Modularity for positive integral sextic twists `y^2 = x^3 + b` (`0 < b`, `b.den = 1`). -/
def H1 : Prop :=
  ∀ b : ℚ, b ≠ 0 → 0 < b → b.den = 1 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, b⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

/-- Modularity for negative integral sextic twists `y^2 = x^3 + b` (`b < 0`, `b.den = 1`). -/
def H2 : Prop :=
  ∀ b : ℚ, b ≠ 0 → b < 0 → b.den = 1 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, b⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

/-- Modularity for non-integral rational sextic twists `y^2 = x^3 + b` (`b.den ≠ 1`). -/
def H3 : Prop :=
  ∀ b : ℚ, b ≠ 0 → b.den ≠ 1 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, b⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1.H2 := by
  intro hpos hneg hnonint b hb
  by_cases hden : b.den = 1
  · rcases lt_or_gt_of_ne hb with hlt | hgt
    · exact hneg b hb hlt hden
    · exact hpos b hb hgt hden
  · exact hnonint b hb hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H2_R2
