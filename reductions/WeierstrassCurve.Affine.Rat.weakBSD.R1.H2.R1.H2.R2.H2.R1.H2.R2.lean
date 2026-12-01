import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits Gross-Zagier-Kolyvagin finiteness of `E.tateShafarevich` for analytic rank at most 1
into four disjoint arithmetic regimes by analytic rank (`0` vs `1`) and integrality of `E.«j»`:
- `H1`: analytic rank `0` (`meromorphicOrderAt L 1 = 0`) with integral `j`-invariant (`E.«j».den = 1`).
- `H2`: analytic rank `0` (`meromorphicOrderAt L 1 = 0`) with non-integral `j`-invariant (`E.«j».den ≠ 1`).
- `H3`: analytic rank `1` (`meromorphicOrderAt L 1 = 1`) with integral `j`-invariant (`E.«j».den = 1`).
- `H4`: analytic rank `1` (`meromorphicOrderAt L 1 = 1`) with non-integral `j`-invariant (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H2_R2

/-- Finiteness of `E.tateShafarevich` in analytic rank 0 for curves with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 0 →
    E.«j».den = 1 →
    Finite E.tateShafarevich

/-- Finiteness of `E.tateShafarevich` in analytic rank 0 for curves with non-integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 0 →
    E.«j».den ≠ 1 →
    Finite E.tateShafarevich

/-- Finiteness of `E.tateShafarevich` in analytic rank 1 for curves with integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    E.«j».den = 1 →
    Finite E.tateShafarevich

/-- Finiteness of `E.tateShafarevich` in analytic rank 1 for curves with non-integral `j`-invariant. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    E.«j».den ≠ 1 →
    Finite E.tateShafarevich

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 E _ L hL hord
  classical
  rcases hord with h0 | h1ord
  · by_cases hj : E.«j».den = 1
    · exact h1 E L hL h0 hj
    · exact h2 E L hL h0 hj
  · by_cases hj : E.«j».den = 1
    · exact h3 E L hL h1ord hj
    · exact h4 E L hL h1ord hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H2_R2
