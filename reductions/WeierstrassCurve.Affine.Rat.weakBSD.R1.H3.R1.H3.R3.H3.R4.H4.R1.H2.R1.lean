import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H4.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H4.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the one-sided comparison between consecutive dyadic 2-Selmer layer counts
and the central logarithmic slope of `L(f, s)` into three disjoint arithmetic
regimes by integrality of `E.«j»` and existence of a nontrivial rational
2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`) with a nontrivial rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`) without a nontrivial rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction
  at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1_H2_R1

open Filter Set
open scoped Topology

/-- One-sided dyadic Selmer-to-slope comparison for curves with integral `j`-invariant
and a nontrivial rational 2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n in atTop, ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      (Nat.log 2 (D * s (n + 1) / (T * s n)) : ℝ) ≤
        (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» + 3 / 2

/-- One-sided dyadic Selmer-to-slope comparison for curves with integral `j`-invariant
and no nontrivial rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    E.«j».den = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n in atTop, ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      (Nat.log 2 (D * s (n + 1) / (T * s n)) : ℝ) ≤
        (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» + 3 / 2

/-- One-sided dyadic Selmer-to-slope comparison for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    E.«j».den ≠ 1 →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).«ker»
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n in atTop, ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      (Nat.log 2 (D * s (n + 1) / (T * s n)) : ℝ) ≤
        (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» + 3 / 2

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1.H2 := by
  intro h1 h2 h3 E _ N _ f hf
  by_cases hj : E.«j».den = 1
  · by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E N f hf hj ht
    · exact h2 E N f hf hj ht
  · exact h3 E N f hf hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1_H2_R1
