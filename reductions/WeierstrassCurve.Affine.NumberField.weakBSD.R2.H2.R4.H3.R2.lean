import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3
-- Credit: @LiJiaHua1024
--
-- Splits the eventual right-axis logarithmic-derivative upper bound of R2.H2.R4.H3 into three
-- independent ingredients:
-- H1: Non-vanishing of the meromorphic continuation L at s = 1 (finite central order).
-- H2: Right-axis real logarithmic-derivative residue limit converging to the finite central order.
-- H3: Arithmetic upper bound asserting that the finite central order is at most the Mordell-Weil rank.
-- main: Combines the right-axis limit with the half-unit margin from the integer order inequality.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R2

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
    meromorphicOrderAt L 1 ≠ ⊤ →
    Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re»)
      (𝓝[>] 1) (𝓝 ((meromorphicOrderAt L 1).untop₀ : ℝ))

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ →
    (meromorphicOrderAt L 1).untop₀ ≤ (Module.finrank ℤ E.Point : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4.H3 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  have hnt : meromorphicOrderAt L 1 ≠ ⊤ := h1 K E L hL
  have hlim := h2 K E L hL hnt
  have hord := h3 K E L hL hnt
  have hordR : ((meromorphicOrderAt L 1).untop₀ : ℝ) < (Module.finrank ℤ E.Point : ℝ) + 1 / 2 := by
    have hle : ((meromorphicOrderAt L 1).untop₀ : ℝ) ≤ ((Module.finrank ℤ E.Point : ℤ) : ℝ) :=
      Int.cast_le.mpr hord
    simp only [Int.cast_natCast] at hle
    linarith
  filter_upwards [hlim.eventually (Iio_mem_nhds hordR)] with x hx
  exact le_of_lt hx

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R2
