import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the central analytic order lower bound for elliptic curves `E / ℚ` with algebraic
rank `≥ 3` and positive functional equation sign into three disjoint arithmetic regimes:
- `H1`: odd algebraic rank (`≥ 3`), the parity-obstruction regime under even sign.
- `H2`: even algebraic rank (`≥ 4`) with integral `j`-invariant (`E.«j».den = 1`,
  everywhere potentially good reduction).
- `H3`: even algebraic rank (`≥ 4`) with non-integral `j`-invariant (`E.«j».den ≠ 1`,
  potentially multiplicative reduction at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1_H1_R1

open Filter Polynomial NumberField IsDedekindDomain WeierstrassCurve ArithmeticFunction
open scoped BigOperators Topology

/-- Central rank bound under even functional equation sign for odd algebraic rank `≥ 3`. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N : ℕ),
  HasseWeil.HasAnalyticContinuation E F → 0 < N → 3 ≤ Module.finrank ℤ E.Point →
  Module.finrank ℤ E.Point % 2 = 1 → F 1 = 0 →
  let B (z : ℂ) := Complex.«exp» (Complex.«log» (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
  (fun z ↦ B (2-z)) =ᶠ[𝓝 1] B →
  (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt F 1

/-- Central rank bound under even sign for even algebraic rank `≥ 4` and integral `j`-invariant. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N : ℕ),
  HasseWeil.HasAnalyticContinuation E F → 0 < N → 4 ≤ Module.finrank ℤ E.Point →
  Module.finrank ℤ E.Point % 2 = 0 → E.«j».den = 1 → F 1 = 0 →
  let B (z : ℂ) := Complex.«exp» (Complex.«log» (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
  (fun z ↦ B (2-z)) =ᶠ[𝓝 1] B →
  (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt F 1

/-- Central rank bound under even sign for even algebraic rank `≥ 4` and non-integral `j`-invariant. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N : ℕ),
  HasseWeil.HasAnalyticContinuation E F → 0 < N → 4 ≤ Module.finrank ℤ E.Point →
  Module.finrank ℤ E.Point % 2 = 0 → E.«j».den ≠ 1 → F 1 = 0 →
  let B (z : ℂ) := Complex.«exp» (Complex.«log» (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
  (fun z ↦ B (2-z)) =ᶠ[𝓝 1] B →
  (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt F 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 E _ F N hAC hN hrank hF1
  by_cases hpar : Module.finrank ℤ E.Point % 2 = 0
  · have hrank4 : 4 ≤ Module.finrank ℤ E.Point := by omega
    by_cases hj : E.«j».den = 1
    · exact h2 E F N hAC hN hrank4 hpar hj hF1
    · exact h3 E F N hAC hN hrank4 hpar hj hF1
  · have hodd : Module.finrank ℤ E.Point % 2 = 1 := by omega
    exact h1 E F N hAC hN hrank hodd hF1

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H2_R1_H1_R1
