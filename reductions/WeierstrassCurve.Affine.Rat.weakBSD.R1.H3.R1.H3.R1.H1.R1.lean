import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits finiteness of the analytic order of vanishing at `s = 1` for the Hecke L-function of a
nonzero weight-two cusp form on `Γ₀(N)` into three disjoint 2-adic level regimes:
- `H1`: odd level (`¬ 2 ∣ N`, unramified at `p = 2`).
- `H2`: singly even level (`2 ∣ N` and `¬ 4 ∣ N`, Steinberg level at `p = 2`).
- `H3`: doubly even level (`4 ∣ N`, higher 2-adic conductor level).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1_H1_R1

/-- Finite analytic order at `s = 1` for nonzero weight-two cusp forms of odd level `N`. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    f ≠ 0 → ¬ 2 ∣ N →
      ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a

/-- Finite analytic order at `s = 1` for nonzero weight-two cusp forms of singly even level `N`. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    f ≠ 0 → 2 ∣ N → ¬ 4 ∣ N →
      ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a

/-- Finite analytic order at `s = 1` for nonzero weight-two cusp forms of level divisible by `4`. -/
def H3 : Prop :=
  ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    f ≠ 0 → 4 ∣ N →
      ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 N hN f hf
  by_cases h2dvd : 2 ∣ N
  · by_cases h4dvd : 4 ∣ N
    · exact h3 N f hf h4dvd
    · exact h2 N f hf h2dvd h4dvd
  · exact h1 N f hf h2dvd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1_H1_R1
