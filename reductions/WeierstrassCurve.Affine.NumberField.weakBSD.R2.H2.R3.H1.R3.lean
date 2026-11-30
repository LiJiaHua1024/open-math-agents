import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1
-- Credit: @LiJiaHua1024

/-!
Split the number-field analytic/algebraic parity conjecture by Mordell-Weil rank
into the rank-0 regime (Gross-Zagier-Kolyvagin), the rank-1 regime
(Gross-Zagier-Kolyvagin / Heegner points), and the higher-rank regime (rank >= 2).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R3

/-- Parity in the rank-0 regime: curves of Mordell-Weil rank 0 have finite even central order. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    ∃ a : ℤ, meromorphicOrderAt L 1 = a ∧ a % 2 = 0

/-- Parity in the rank-1 regime: curves of Mordell-Weil rank 1 have finite odd central order. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    ∃ a : ℤ, meromorphicOrderAt L 1 = a ∧ a % 2 = 1

/-- Parity in the higher-rank regime: curves of Mordell-Weil rank at least 2 satisfy central order parity. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∃ a : ℤ, meromorphicOrderAt L 1 = a ∧
      a % 2 = (Module.finrank ℤ E.Point : ℤ) % 2

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H1 := by
  intro h0 h1 h2 K _ _ _ E _ L hL
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · obtain ⟨a, ha, heven⟩ := h0 K E L hL hr0
    exact ⟨a, ha, by rw [hr0]; omega⟩
  · by_cases hr1 : Module.finrank ℤ E.Point = 1
    · obtain ⟨a, ha, hodd⟩ := h1 K E L hL hr1
      exact ⟨a, ha, by rw [hr1]; omega⟩
    · exact h2 K E L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R3
