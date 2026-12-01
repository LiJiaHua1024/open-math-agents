import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R2.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R2.H3
-- Credit: @LiJiaHua1024

/-!
Splits the higher-order same-parity gap exclusion (`2 <= b`, `b + 2 <= a`, `a % 2 = b % 2`)
into three disjoint regimes by parity (root number sign) and minimal vs higher even corank:
- `H1`: minimal even corank `b = 2` (excluding even analytic orders `a >= 4`).
- `H2`: higher even corank `4 <= b` with `b % 2 = 0` (excluding even orders `a >= b + 2`).
- `H3`: odd corank `3 <= b` with `b % 2 = 1` (excluding odd orders `a >= b + 2`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2_H3_R1

/-- Minimal even corank case (`b = 2`): excludes even analytic orders `a >= 4` at `s = 1`. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let b := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    ∀ a : ℕ, b = 2 → 4 ≤ a → a % 2 = 0 →
      analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ a

/-- Higher even corank case (`4 <= b`, `b % 2 = 0`): excludes even orders `a >= b + 2` at `s = 1`. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let b := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    ∀ a : ℕ, 4 ≤ b → b % 2 = 0 → b + 2 ≤ a → a % 2 = 0 →
      analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ a

/-- Odd corank case (`3 <= b`, `b % 2 = 1`): excludes odd orders `a >= b + 2` at `s = 1`. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let b := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    ∀ a : ℕ, 3 ≤ b → b % 2 = 1 → b + 2 ≤ a → a % 2 = 1 →
      analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ a

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2.H3 := by
  intro h1 h2 h3 E _ N _ f hmatch V b a hb hgap hpar
  by_cases hbmod : b % 2 = 0
  · have hamod : a % 2 = 0 := by omega
    by_cases hb2 : b = 2
    · exact h1 E N f hmatch a hb2 (by omega) hamod
    · exact h2 E N f hmatch a (by omega) hbmod hgap hamod
  · have hbmod1 : b % 2 = 1 := by omega
    have hamod1 : a % 2 = 1 := by omega
    exact h3 E N f hmatch a (by omega) hbmod1 hgap hamod1

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2_H3_R1
