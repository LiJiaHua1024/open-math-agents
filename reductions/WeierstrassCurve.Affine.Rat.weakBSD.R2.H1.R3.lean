import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R2.H1
-- Credit: @LiJiaHua1024

/-! Split the real self-dual weight-two Mellin model existence for elliptic curves
over `ℚ` by Mordell-Weil rank parity:
H1: rational elliptic curves of even Mordell-Weil rank
    (`Even (Module.finrank ℤ E.Point)`), corresponding under BSD parity to
    even analytic root number `ε = +1`;
H2: rational elliptic curves of odd Mordell-Weil rank
    (`Odd (Module.finrank ℤ E.Point)`), corresponding under BSD parity to
    odd analytic root number `ε = -1`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R3

/-- Real self-dual weight-two Mellin model for rational elliptic curves of even Mordell-Weil rank. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Even (Module.finrank ℤ E.Point) →
    ∃ (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < N ∧ HasseWeil.HasAnalyticContinuation E L ∧ IsStrongFEPair P ∧
      P.«k» = 2 ∧ P.«g» = P.«f» ∧
      P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.«log» (N : ℂ) * (s / 2)) *
        (Complex.Gammaℂ s / 2)) * L ∧
      ∀ t : ℝ, 0 < t → (P.«f» t).«im» = 0

/-- Real self-dual weight-two Mellin model for rational elliptic curves of odd Mordell-Weil rank. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Odd (Module.finrank ℤ E.Point) →
    ∃ (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < N ∧ HasseWeil.HasAnalyticContinuation E L ∧ IsStrongFEPair P ∧
      P.«k» = 2 ∧ P.«g» = P.«f» ∧
      P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.«log» (N : ℂ) * (s / 2)) *
        (Complex.Gammaℂ s / 2)) * L ∧
      ∀ t : ℝ, 0 < t → (P.«f» t).«im» = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H1 := by
  intro h1 h2 E hE
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with heven | hodd
  · exact h1 E heven
  · exact h2 E hodd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R3
