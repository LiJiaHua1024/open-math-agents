import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the 2-infinity Selmer parity theorem at analytic rank `r >= 2` into three disjoint
arithmetic regimes by the parity of `r` (global root number `+1` vs `-1`) and the existence
of a nontrivial rational 2-torsion point on `E`:
- `H1`: even analytic rank (`r % 2 = 0`, global root number `+1`).
- `H2`: odd analytic rank (`r % 2 = 1`, global root number `-1`) with a nontrivial rational
  2-torsion point (where 2-isogeny descent applies).
- `H3`: odd analytic rank (`r % 2 = 1`, global root number `-1`) without a nontrivial rational
  2-torsion point.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1_H1_R1

/-- The 2-infinity Selmer parity theorem for even analytic rank `r >= 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → r % 2 = 0 → meromorphicOrderAt L 1 = r →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = 0

/-- The 2-infinity Selmer parity theorem for odd analytic rank `r >= 2` with rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → r % 2 = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) → meromorphicOrderAt L 1 = r →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = 1

/-- The 2-infinity Selmer parity theorem for odd analytic rank `r >= 2` without rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → r % 2 = 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) → meromorphicOrderAt L 1 = r →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 E _ L r hL hr ho
  dsimp only
  by_cases hpar : r % 2 = 0
  · rw [hpar]
    exact h1 E L r hL hr hpar ho
  · have hodd : r % 2 = 1 := by omega
    rw [hodd]
    by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E L r hL hr hodd htor ho
    · exact h3 E L r hL hr hodd htor ho

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1_H1_R1
