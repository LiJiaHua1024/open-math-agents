import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Separates elliptic modularity from the analytic continuation of Dirichlet-character
twists of weight-2 cusp forms:
- `H1`: Modularity of `E / Q`, providing a level `N` and a weight-2 cusp form on
  `Gamma0 N` whose `q`-expansion coefficients agree with `E.LFunction n` for `n >= 1`.
- `H2`: Entire, strip-bounded analytic continuation of the completed Dirichlet-character
  twist `(2*pi)^(-s) * Gamma(s) * L(f, chi, s)` for any weight-2 cusp form on `Gamma0 N`
  and any Dirichlet character `chi` of modulus `q`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- Modularity of rational elliptic curves: matching `q`-expansion coefficients of a
weight-2 cusp form on `Gamma0 N` for all `n >= 1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
      ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Entire, strip-bounded continuation of the completed Dirichlet-character twist of
any weight-2 cusp form on `Gamma0 N`. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∃ M : ℝ, ∀ s : ℂ, s.«re» ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
        ∀ s : ℂ, 3 / 2 < s.«re» →
          L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n * (χ n : ℂ)) s

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hmod htwist E hE q hq χ
  obtain ⟨N, hN, f, hmatch⟩ := @hmod E hE
  obtain ⟨L, hdiff, hbdd, heq⟩ := @htwist N hN f q hq χ
  refine ⟨L, hdiff, hbdd, fun s hs ↦ ?_⟩
  rw [heq s hs]
  congr 1
  unfold LSeries
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      hmatch n (Nat.pos_of_ne_zero hn)]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
