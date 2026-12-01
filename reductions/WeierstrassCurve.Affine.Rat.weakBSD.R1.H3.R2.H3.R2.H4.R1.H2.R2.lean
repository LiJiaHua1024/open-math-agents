import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the finite-interval Mellin moment domination criterion into three disjoint
arithmetic regimes by the parity of the Fricke sign exponent `e` and existence of
a nontrivial rational 2-torsion point on `E / ℚ`:
- `H1`: even Fricke sign exponent (`e % 2 = 0`, root number `+1`, even moment `j`).
- `H2`: odd Fricke sign exponent (`e % 2 = 1`, root number `-1`, odd moment `j`)
  with a nontrivial rational 2-torsion point.
- `H3`: odd Fricke sign exponent (`e % 2 = 1`, root number `-1`, odd moment `j`)
  without a nontrivial rational 2-torsion point.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R2

open Set MeasureTheory UpperHalfPlane

/-- Finite-interval Mellin moment domination for even Fricke sign (`e % 2 = 0`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (c : ℝ) (e : ℕ), 0 < c →
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c * t : ℝ) : ℂ)))
    (∀ t > 0, F t⁻¹ = (-1 : ℂ) ^ e * ((t : ℂ) ^ 2 * F t)) →
    e % 2 = 0 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V), j % 2 = e % 2 ∧
      ∃ T : ℝ, 1 < T ∧
        let U (t : ℝ) := (Real.log t) ^ j • F t
        (∫ t in Ioi T, ‖U t‖) < ‖∫ t in Ioc 1 T, U t‖

/-- Finite-interval Mellin moment domination for odd Fricke sign (`e % 2 = 1`)
with a nontrivial rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (c : ℝ) (e : ℕ), 0 < c →
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c * t : ℝ) : ℂ)))
    (∀ t > 0, F t⁻¹ = (-1 : ℂ) ^ e * ((t : ℂ) ^ 2 * F t)) →
    e % 2 = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V), j % 2 = e % 2 ∧
      ∃ T : ℝ, 1 < T ∧
        let U (t : ℝ) := (Real.log t) ^ j • F t
        (∫ t in Ioi T, ‖U t‖) < ‖∫ t in Ioc 1 T, U t‖

/-- Finite-interval Mellin moment domination for odd Fricke sign (`e % 2 = 1`)
without a nontrivial rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (c : ℝ) (e : ℕ), 0 < c →
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c * t : ℝ) : ℂ)))
    (∀ t > 0, F t⁻¹ = (-1 : ℂ) ^ e * ((t : ℂ) ^ 2 * F t)) →
    e % 2 = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V), j % 2 = e % 2 ∧
      ∃ T : ℝ, 1 < T ∧
        let U (t : ℝ) := (Real.log t) ^ j • F t
        (∫ t in Ioi T, ‖U t‖) < ‖∫ t in Ioc 1 T, U t‖

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1.H2 := by
  intro heven hodd_tors hodd_notors E _ N _ f hm c e hc F hFE
  by_cases he : e % 2 = 0
  · exact heven E N f hm c e hc hFE he
  · have he1 : e % 2 = 1 := by omega
    classical
    by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact hodd_tors E N f hm c e hc hFE he1 htor
    · exact hodd_notors E N f hm c e hc hFE he1 htor

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R2
