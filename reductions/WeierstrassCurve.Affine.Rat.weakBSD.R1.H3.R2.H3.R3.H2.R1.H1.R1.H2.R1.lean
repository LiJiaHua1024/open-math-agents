import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the pointwise 2-converse for curves with irreducible 2-torsion (`c ≤ 1`)
into the rank-0 case (`c = 0`) and two rank-1 arithmetic regimes (`c = 1`):
- `H1`: 2-Selmer corank `c = 0` gives analytic rank `0`.
- `H2`: 2-Selmer corank `c = 1` with integral `j`-invariant (`E.«j».den = 1`)
  gives analytic rank `1`.
- `H3`: 2-Selmer corank `c = 1` with non-integral `j`-invariant (`E.«j».den ≠ 1`)
  gives analytic rank `1`.
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H2_R1

/-- Pointwise 2-converse at 2-Selmer corank 0 for curves with irreducible 2-torsion. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    c = 0 → meromorphicOrderAt L 1 = (c : WithTop ℤ)

/-- Pointwise 2-converse at 2-Selmer corank 1 for curves with irreducible 2-torsion
and integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) →
    E.«j».den = 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    c = 1 → meromorphicOrderAt L 1 = (c : WithTop ℤ)

/-- Pointwise 2-converse at 2-Selmer corank 1 for curves with irreducible 2-torsion
and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) →
    E.«j».den ≠ 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    c = 1 → meromorphicOrderAt L 1 = (c : WithTop ℤ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1.H2 := by
  intro h0 h1g h1m E _ L hL hirr
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  change c ≤ 1 → meromorphicOrderAt L 1 = (c : WithTop ℤ)
  intro hc
  by_cases h0c : c = 0
  · exact h0 E L hL hirr h0c
  · have h1c : c = 1 := by omega
    by_cases hj : E.«j».den = 1
    · exact h1g E L hL hirr hj h1c
    · exact h1m E L hL hirr hj h1c

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H2_R1
