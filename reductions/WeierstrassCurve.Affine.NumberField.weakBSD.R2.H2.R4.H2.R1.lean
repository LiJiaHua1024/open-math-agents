import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2
-- Credit: @LiJiaHua1024
--
-- Splits the right-hand logarithmic-derivative lower bound H2 into three
-- independent ingredients:
-- H1: Finite central order (meromorphicOrderAt L 1 ≠ ⊤), ruling out identical vanishing.
-- H2: Analytic lower residue bound at finite central order m:
--     m - 1/2 ≤ Re((x - 1) * logDeriv L x) eventually as x → 1⁺.
-- H3: Arithmetic rank lower bound at finite central order m:
--     Mordell-Weil rank of E over K ≤ m.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R1

open Filter Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (m : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re»

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    (Module.finrank ℤ E.Point : ℤ) ≤ m

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  cases hm : meromorphicOrderAt L 1 with
  | top => exact absurd hm (h1 K E L hL)
  | coe m =>
    have hzm : ((Module.finrank ℤ E.Point : ℤ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast h3 K E L hL m hm
    have hle : (Module.finrank ℤ E.Point : ℝ) ≤ (m : ℝ) := by
      simpa using hzm
    filter_upwards [h2 K E L hL m hm] with x hx
    linarith

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R1
