import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits rapid cusp decay of the L-series Fourier expansion at coprime rational cusps `a / c`
into three disjoint cusp regimes by denominator:
- `H1`: the cusp at `0` (`c = 1`, Fricke involution regime).
- `H2`: nonzero cusps with even denominator (`1 < c` and `c % 2 = 0`).
- `H3`: nonzero cusps with odd denominator (`1 < c` and `c % 2 = 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R2

open Complex Filter Asymptotics Topology

/-- Rapid decay at the cusp `0 / 1` (`c = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ), 0 < c → a < c → Nat.Coprime a c →
    c = 1 →
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y < 1 →
      ‖∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.«exp» (2 * Real.«pi» * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * y))‖ ≤ C * y ^ N

/-- Rapid decay at nonzero rational cusps with even denominator (`1 < c`, `c % 2 = 0`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ), 1 < c → a < c → Nat.Coprime a c →
    c % 2 = 0 →
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y < 1 →
      ‖∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.«exp» (2 * Real.«pi» * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * y))‖ ≤ C * y ^ N

/-- Rapid decay at nonzero rational cusps with odd denominator (`1 < c`, `c % 2 = 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ), 1 < c → a < c → Nat.Coprime a c →
    c % 2 = 1 →
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y < 1 →
      ‖∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.«exp» (2 * Real.«pi» * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * y))‖ ≤ C * y ^ N

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro h0 heven hodd E _ a c hc ha hac N
  by_cases hc1 : c = 1
  · exact h0 E a c hc ha hac hc1 N
  · have hgt : 1 < c := by omega
    by_cases hpar : c % 2 = 0
    · exact heven E a c hgt ha hac hpar N
    · have hodd_mod : c % 2 = 1 := by omega
      exact hodd E a c hgt ha hac hodd_mod N

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R2
