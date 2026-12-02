import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the local reflection transfer near `s = 1` into two independent facts:
- `H1`: on a neighborhood of `1` in `ℂ`, both `z` and `2 - z` lie in the open right half-plane.
- `H2`: pointwise transfer of the reflection identity `Λ (2 - z) = ε * Λ z` to `B` on the
  open vertical strip where `0 < z.«re»` and `0 < (2 - z).«re»`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1_H2_R1

open Filter
open scoped Topology

/-- Near `1` in `ℂ`, both `z` and `2 - z` have strictly positive real part. -/
def H1 : Prop :=
  ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 0 < z.«re» ∧ 0 < (2 - z).«re»

/-- Pointwise transfer of the reflection equation from `Λ` to `B` on the strip
where both `z` and `2 - z` have positive real part. -/
def H2 : Prop :=
  ∀ (Λ B : ℂ → ℂ) (ε : ℂ),
    (∀ z, Λ (2 - z) = ε * Λ z) → (∀ z : ℂ, 0 < z.«re» → Λ z = B z) →
    ∀ z : ℂ, 0 < z.«re» → 0 < (2 - z).«re» → B (2 - z) = ε * B z

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro hnhds hpt Λ B ε hrefl hag
  exact hnhds.mono fun z hz => hpt Λ B ε hrefl hag z hz.1 hz.2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1_H2_R1
