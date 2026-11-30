import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1
import Mathlib

/-!
Reduce weight-two modularity for arbitrary elliptic curves over the rationals
to integral short Weierstrass models with identical Hasse-Weil L-function.
-/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R2

/-- Every elliptic curve over the rationals admits an integral short Weierstrass model
with identical Hasse-Weil L-function coefficients. -/
def H1 : Prop := ∀ (A : WeierstrassCurve.Affine ℚ) [A.IsElliptic],
  ∃ (B : WeierstrassCurve.Affine ℚ), B.IsElliptic ∧
    B.«a₁» = 0 ∧ B.«a₂» = 0 ∧ B.«a₃» = 0 ∧
    (∃ a₄ : ℤ, B.«a₄» = (a₄ : ℚ)) ∧ (∃ a₆ : ℤ, B.«a₆» = (a₆ : ℚ)) ∧
    B.LFunction = A.LFunction

/-- Every integral short Weierstrass elliptic curve over the rationals is modular of weight two
for some congruence subgroup Gamma0(N), matching its width-one q-expansion. -/
def H2 : Prop := ∀ (B : WeierstrassCurve.Affine ℚ) [B.IsElliptic],
  B.«a₁» = 0 → B.«a₂» = 0 → B.«a₃» = 0 →
  (∃ a₄ : ℤ, B.«a₄» = (a₄ : ℚ)) → (∃ a₆ : ℤ, B.«a₆» = (a₆ : ℚ)) →
  ∃ N : ℕ, ∃ _ : NeZero N,
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.«qExpansion» 1 f).coeff n = (B.LFunction n : ℂ)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1.H1 := by
  intro hmodel hmod A _
  obtain ⟨B, hBell, h1, h2, h3, h4, h6, hL⟩ := hmodel A
  let _ : B.IsElliptic := hBell
  obtain ⟨N, hN, f, hf⟩ := hmod B h1 h2 h3 h4 h6
  refine ⟨N, hN, f, fun n hn ↦ ?_⟩
  rw [hf n hn, hL]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R2
