import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H4.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H4.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the low analytic rank Gross-Zagier and Kolyvagin arithmetic input (`d ≤ 1`)
into three disjoint arithmetic regimes by analytic rank (`d = 0` vs `d = 1`) and
integrality of the `j`-invariant (`E.«j».den = 1`):
- `H1`: analytic rank 0 (`d = 0`, Kolyvagin non-vanishing regime).
- `H2`: analytic rank 1 (`d = 1`) with integral `j`-invariant (`E.«j».den = 1`,
  everywhere potentially good reduction).
- `H3`: analytic rank 1 (`d = 1`) with non-integral `j`-invariant (`E.«j».den ≠ 1`,
  potentially multiplicative reduction at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H2_R2

open WeierstrassCurve

/-- Analytic rank 0 (`d = 0`) Kolyvagin arithmetic input: finite generation, algebraic rank 0,
and finiteness of the Tate-Shafarevich group. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((0 : ℕ) : WithTop ℤ) →
    Module.Finite ℤ E.Point ∧ Module.finrank ℤ E.Point = 0 ∧ Finite E.tateShafarevich

/-- Analytic rank 1 (`d = 1`) Gross-Zagier and Kolyvagin arithmetic input for elliptic curves
with integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((1 : ℕ) : WithTop ℤ) →
    E.«j».den = 1 →
    Module.Finite ℤ E.Point ∧ Module.finrank ℤ E.Point = 1 ∧ Finite E.tateShafarevich

/-- Analytic rank 1 (`d = 1`) Gross-Zagier and Kolyvagin arithmetic input for elliptic curves
with non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((1 : ℕ) : WithTop ℤ) →
    E.«j».den ≠ 1 →
    Module.Finite ℤ E.Point ∧ Module.finrank ℤ E.Point = 1 ∧ Finite E.tateShafarevich

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1.H2 := by
  intro hr0 hr1_int hr1_nonint E _ L d hL hd hle
  by_cases hd0 : d = 0
  · subst hd0
    exact hr0 E L hL hd
  · have hd1 : d = 1 := by omega
    subst hd1
    classical
    by_cases hj : E.«j».den = 1
    · exact hr1_int E L hL hd hj
    · exact hr1_nonint E L hL hd hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H2_R2
