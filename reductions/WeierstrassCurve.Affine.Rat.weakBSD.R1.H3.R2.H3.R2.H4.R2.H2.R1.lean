import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the low-corank non-vanishing hypothesis (`finrank + log2 |V| <= 1`) into its three
exact arithmetic regimes by algebraic rank and 2-divisible Tate-Shafarevich corank:
- `H1`: rank 0 with trivial 2-divisible Sha (`finrank = 0`, `log2 |V| = 0`), yielding non-vanishing
  of the 0-th derivative `L(E, 1) != 0`.
- `H2`: rank 1 with trivial 2-divisible Sha (`finrank = 1`, `log2 |V| = 0`), yielding non-vanishing
  of the 1-st derivative `L'(E, 1) != 0`.
- `H3`: rank 0 with 2-divisible Sha corank 1 (`finrank = 0`, `log2 |V| = 1`), yielding
  `L(E, 1) != 0` or `L'(E, 1) != 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2_H2_R1

/-- Corank-0 non-vanishing: when both algebraic rank and 2-divisible Sha corank vanish,
the 0-th derivative of `L(f, s)` at `s = 1` is nonzero. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point = 0 → Nat.log 2 (Nat.card V) = 0 →
      iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- Rank-1 non-vanishing: when algebraic rank is 1 and 2-divisible Sha corank vanishes,
the 1-st derivative of `L(f, s)` at `s = 1` is nonzero. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point = 1 → Nat.log 2 (Nat.card V) = 0 →
      iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- Degenerate rank-0, 2-divisible Sha corank-1 case: excludes simultaneous vanishing
of the 0-th and 1-st Taylor coefficients of `L(f, s)` at `s = 1`. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point = 0 → Nat.log 2 (Nat.card V) = 1 →
      iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 ∨
      iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2.H2 := by
  intro h1 h2 h3 E _ N _ f hmatch V hle
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · by_cases hv0 : Nat.log 2 (Nat.card V) = 0
    · exact Or.inl (h1 E N f hmatch hr0 hv0)
    · have hv1 : Nat.log 2 (Nat.card V) = 1 := by omega
      exact h3 E N f hmatch hr0 hv1
  · have hr1 : Module.finrank ℤ E.Point = 1 := by omega
    have hv0 : Nat.log 2 (Nat.card V) = 0 := by omega
    exact Or.inr (h2 E N f hmatch hr1 hv0)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2_H2_R1
