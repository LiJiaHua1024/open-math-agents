import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3
-- Credit: @LiJiaHua1024

/-! Factor the combined 2-power descent growth bound into three independent statements:
the unconditional Mordell-Weil quotient bound from rank and torsion, the rank inequality
finrank <= a for analytic order a >= 2, and the residual cofinal Sha 2-power torsion bound
with exponent a - finrank. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2

/-- Unconditional Mordell-Weil 2^n-quotient bound governed by the algebraic rank. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ C₁ : ℕ, ∀ n : ℕ,
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) ≤
        C₁ * 2 ^ (Module.finrank ℤ E.Point * n)

/-- Weak BSD rank inequality: algebraic rank is bounded by analytic order a >= 2. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    Module.finrank ℤ E.Point ≤ a

/-- Residual cofinal growth bound on the 2^n-torsion of Sha with exponent a - finrank. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ C₂ : ℕ, ∀ B : ℕ, ∃ n ≥ B,
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0} ≤
        C₂ * 2 ^ ((a - Module.finrank ℤ E.Point) * n)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 E _ L a hL ha ha2
  obtain ⟨C₁, hC₁⟩ := h1 E
  have hle : Module.finrank ℤ E.Point ≤ a := h2 E L a hL ha ha2
  obtain ⟨C₂, hC₂⟩ := h3 E L a hL ha ha2
  refine ⟨C₁ * C₂, fun B => ?_⟩
  obtain ⟨n, hnB, hn⟩ := hC₂ B
  refine ⟨n, hnB, ?_⟩
  calc Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
          Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
      ≤ (C₁ * 2 ^ (Module.finrank ℤ E.Point * n)) *
          (C₂ * 2 ^ ((a - Module.finrank ℤ E.Point) * n)) := Nat.mul_le_mul (hC₁ n) hn
    _ = (C₁ * C₂) * (2 ^ (Module.finrank ℤ E.Point * n) *
          2 ^ ((a - Module.finrank ℤ E.Point) * n)) := by ring
    _ = (C₁ * C₂) * 2 ^ (Module.finrank ℤ E.Point * n +
          (a - Module.finrank ℤ E.Point) * n) := by rw [← pow_add]
    _ = (C₁ * C₂) * 2 ^ (a * n) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hle]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2
