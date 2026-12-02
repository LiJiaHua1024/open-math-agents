import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the low-analytic-rank Gross-Zagier and Kolyvagin theorem (`r ≤ 1`) into
three independent subgoals:
- `H1`: analytic rank `0` implies Mordell-Weil rank `0`;
- `H2`: analytic rank `0` implies finiteness of the Tate-Shafarevich group;
- `H3`: analytic rank `1` implies Mordell-Weil rank `1` and finiteness of the
  Tate-Shafarevich group.
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R2

/-- Analytic rank zero implies Mordell-Weil rank zero. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((0 : ℕ) : WithTop ℤ) →
      Module.finrank ℤ E.Point = 0

/-- Analytic rank zero implies finiteness of the Tate-Shafarevich group. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((0 : ℕ) : WithTop ℤ) →
      Finite E.tateShafarevich

/-- Analytic rank one implies Mordell-Weil rank one and finite Tate-Shafarevich group. -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((1 : ℕ) : WithTop ℤ) →
      Module.finrank ℤ E.Point = 1 ∧ Finite E.tateShafarevich

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1.H3 := by
  intro h0r h0s h1 E _ L r hL hr hord
  have hr01 : r = 0 ∨ r = 1 := by omega
  rcases hr01 with rfl | rfl
  · exact ⟨h0r E L hL hord, h0s E L hL hord⟩
  · exact h1 E L hL hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R2
