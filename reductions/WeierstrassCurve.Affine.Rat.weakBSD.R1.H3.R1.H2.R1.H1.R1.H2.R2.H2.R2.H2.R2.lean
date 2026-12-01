import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits rapid rational-cusp decay for non-CM elliptic curves over `ℚ` into three disjoint regimes
by `j`-invariant integrality and cusp position:
- `H1`: non-CM curves with everywhere potentially good reduction (`E.«j».den = 1`).
- `H2`: non-CM curves with potentially multiplicative reduction at the Fricke zero cusp (`r = 0`).
- `H3`: non-CM curves with potentially multiplicative reduction at nonzero cusps (`0 < r < 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R2

open Filter Asymptotics
open scoped Topology

/-- Rapid rational-cusp decay for non-CM curves with everywhere potentially good reduction (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    E.«j».den = 1 →
    ∀ r : ℚ, 0 ≤ r → r < 1 → ∀ N : ℕ,
      (fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.«exp» (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y)))
        =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)

/-- Rapid decay at the Fricke zero cusp (`r = 0`) for non-CM curves with potentially multiplicative reduction. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    E.«j».den ≠ 1 →
    ∀ r : ℚ, r = 0 → ∀ N : ℕ,
      (fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.«exp» (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y)))
        =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)

/-- Rapid decay at nonzero rational cusps (`0 < r < 1`) for non-CM curves with potentially multiplicative reduction. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    E.«j».den ≠ 1 →
    ∀ r : ℚ, 0 < r → r < 1 → ∀ N : ℕ,
      (fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.«exp» (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y)))
        =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2.H2 := by
  intro hgood hzero hpos E _ hj r hr0 hr1 N
  by_cases hden : E.«j».den = 1
  · exact hgood E hj hden r hr0 hr1 N
  · rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
    · exact hzero E hj hden r hr_eq.symm N
    · exact hpos E hj hden r hr_pos hr1 N

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R2
