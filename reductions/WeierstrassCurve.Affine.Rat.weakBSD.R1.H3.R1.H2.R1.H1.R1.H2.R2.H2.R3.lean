import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R3 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits rapid vertical-line cusp decay for the L-series q-expansion of an elliptic curve
`E / ℚ` across three disjoint rational cusp regimes in `[0, 1)`:
- `H1`: the untwisted cusp `r = 0` (purely imaginary axis, governed by the Fricke involution).
- `H2`: nonzero rational cusps `0 < r < 1` with even reduced denominator (`Even r.den`).
- `H3`: nonzero rational cusps `0 < r < 1` with odd reduced denominator (`Odd r.den`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R3

open Complex Filter Asymptotics Topology

/-- Rapid cusp decay at the untwisted cusp `r = 0` (the purely imaginary vertical axis). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ N : ℕ,
    (fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
      Complex.«exp» (2 * Real.pi * Complex.I * n * ((((0 : ℚ) : ℝ) : ℂ) + Complex.I * y)))
      =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)

/-- Rapid cusp decay at nonzero rational cusps `0 < r < 1` with even reduced denominator. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ r : ℚ, 0 < r → r < 1 → Even r.den →
    ∀ N : ℕ,
      (fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.«exp» (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y)))
        =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)

/-- Rapid cusp decay at nonzero rational cusps `0 < r < 1` with odd reduced denominator. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ r : ℚ, 0 < r → r < 1 → Odd r.den →
    ∀ N : ℕ,
      (fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.«exp» (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y)))
        =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 E _ r hr0 hr1 N
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · exact h1 E N
  · rcases Nat.even_or_odd r.den with heven | hodd
    · exact h2 E r hrpos hr1 heven N
    · exact h3 E r hrpos hr1 hodd N

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R3
