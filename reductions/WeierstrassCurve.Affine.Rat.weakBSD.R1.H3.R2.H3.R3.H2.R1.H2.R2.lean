import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the complementary high-Selmer-corank (`2 ≤ c`) BSD rank equality into
three disjoint regimes by the 2-divisible Tate-Shafarevich corank
`d = Nat.log 2 (Nat.card V)` and parity of the algebraic rank
`r = Module.finrank ℤ E.Point`:
- `H1`: zero 2-divisible Tate-Shafarevich corank (`d = 0`) with even algebraic
  rank `2 ≤ r` (`r % 2 = 0`).
- `H2`: zero 2-divisible Tate-Shafarevich corank (`d = 0`) with odd algebraic
  rank `3 ≤ r` (`r % 2 = 1`).
- `H3`: positive 2-divisible Tate-Shafarevich corank (`1 ≤ d`, corresponding to
  the presence of a divisible 2-primary subgroup in `Ш(E/ℚ)`).
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R2

/-- High-corank BSD rank equality when `Ш(E/ℚ)` has zero 2-divisible corank
(`Nat.log 2 (Nat.card V) = 0`) and the algebraic rank is even (`2 ≤ r`, `r % 2 = 0`). -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Nat.log 2 (Nat.card V) = 0 →
    2 ≤ Module.finrank ℤ E.Point →
    Module.finrank ℤ E.Point % 2 = 0 →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

/-- High-corank BSD rank equality when `Ш(E/ℚ)` has zero 2-divisible corank
(`Nat.log 2 (Nat.card V) = 0`) and the algebraic rank is odd (`3 ≤ r`, `r % 2 = 1`). -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Nat.log 2 (Nat.card V) = 0 →
    3 ≤ Module.finrank ℤ E.Point →
    Module.finrank ℤ E.Point % 2 = 1 →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

/-- Complementary high-corank case with positive 2-divisible Tate-Shafarevich
corank (`1 ≤ Nat.log 2 (Nat.card V)`). -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    2 ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
    1 ≤ Nat.log 2 (Nat.card V) →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1.H2 := by
  intro h1 h2 h3 E _ L hL V hc
  by_cases hd : Nat.log 2 (Nat.card V) = 0
  · have hr2 : 2 ≤ Module.finrank ℤ E.Point := by omega
    by_cases hpar : Module.finrank ℤ E.Point % 2 = 0
    · exact h1 E L hL hd hr2 hpar
    · have hpar1 : Module.finrank ℤ E.Point % 2 = 1 := by omega
      exact h2 E L hL hd (by omega) hpar1
  · have hd1 : 1 ≤ Nat.log 2 (Nat.card V) := by omega
    exact h3 E L hL hc hd1

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R2
