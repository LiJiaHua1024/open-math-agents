import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H1.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the existence of an analytic representative at `s = 1` for a meromorphic continuation `L`
of the Hasse-Weil L-function into two components:
- `H1`: existence of an entire analytic continuation `A : ℂ → ℂ` agreeing with the Dirichlet
  series of `E` on the half-plane `Re s > 3 / 2`.
- `H2`: uniqueness of meromorphic continuation (identity theorem) forcing any such entire
  continuation `A` to agree with `L` on a punctured neighborhood of `s = 1`.
-/

open Filter WeierstrassCurve
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R3

/-- Every elliptic curve over `ℚ` admits an entire continuation agreeing with its Hasse-Weil
Dirichlet series on `Re s > 3 / 2`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      ∀ s : ℂ, (3 / 2 : ℝ) < s.«re» →
        A s = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Any entire continuation of the Hasse-Weil Dirichlet series agrees on a punctured neighborhood
of `s = 1` with any meromorphic continuation `L` of `E`. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L A : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Differentiable ℂ A →
    (∀ s : ℂ, (3 / 2 : ℝ) < s.«re» →
      A s = LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    A =ᶠ[𝓝[≠] (1 : ℂ)] L

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 E _ L hL
  obtain ⟨A, hA_diff, hA_eq⟩ := h1 E
  exact ⟨A, hA_diff.analyticAt 1, h2 E L A hL hA_diff hA_eq⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R3
