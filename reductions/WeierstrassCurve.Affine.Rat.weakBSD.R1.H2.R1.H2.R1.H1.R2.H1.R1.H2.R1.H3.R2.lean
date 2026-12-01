import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the uniform local discriminant-exponent bound `v_q(discr K) <= C(d, q)` for number fields
of degree at most `d` into three disjoint ramification regimes:
- `H1`: tame ramification regime (`d < q`), where every prime above `q` is at most tamely ramified.
- `H2`: odd wild ramification regime (`q <= d` and `q != 2`).
- `H3`: dyadic wild ramification regime (`q = 2` and `2 <= d`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R2

/-- Uniform discriminant exponent bound at `q` in the tame ramification regime (`d < q`). -/
def H1 : Prop :=
  ∀ (d q : ℕ), q.Prime → d < q → ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ d → (NumberField.discr K).natAbs.factorization q ≤ C

/-- Uniform discriminant exponent bound at `q` in the odd wild ramification regime (`q ≤ d ∧ q ≠ 2`). -/
def H2 : Prop :=
  ∀ (d q : ℕ), q.Prime → (q ≤ d ∧ q ≠ 2) → ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ d → (NumberField.discr K).natAbs.factorization q ≤ C

/-- Uniform discriminant exponent bound at `q` in the dyadic wild ramification regime (`q = 2 ∧ 2 ≤ d`). -/
def H3 : Prop :=
  ∀ (d q : ℕ), q.Prime → (q = 2 ∧ 2 ≤ d) → ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ d → (NumberField.discr K).natAbs.factorization q ≤ C

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H3 := by
  intro htame hwild hdyadic d q hq
  by_cases hlt : d < q
  · exact htame d q hq hlt
  · have hle : q ≤ d := Nat.le_of_not_lt hlt
    by_cases h2 : q = 2
    · exact hdyadic d q hq ⟨h2, h2 ▸ hle⟩
    · exact hwild d q hq ⟨hle, h2⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R2
