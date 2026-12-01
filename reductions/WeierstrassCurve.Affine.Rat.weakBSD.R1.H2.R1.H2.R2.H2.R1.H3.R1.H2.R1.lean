import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Reduces vanishing of the full 2-adic Tate module of `Sha(E)` in analytic rank
outside `{0, 1}` to vanishing of the base 2-torsion element `f 1 = 0` via
induction along shifted division towers `m ↦ f (k + m)`, split by integrality
of the `j`-invariant:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction).
- `H2`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction
  at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

/-- Base-layer vanishing (`f 1 = 0`) for 2-adic Tate-module towers in `Sha(E)` when
`E` has integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L →
  meromorphicOrderAt L 1 ≠ 0 → meromorphicOrderAt L 1 ≠ 1 →
  E.«j».den = 1 →
  ∀ f : ℕ → E.tateShafarevich, f 0 = 0 →
    (∀ n : ℕ, (2 : ℕ) • f (n + 1) = f n) → f 1 = 0

/-- Base-layer vanishing (`f 1 = 0`) for 2-adic Tate-module towers in `Sha(E)` when
`E` has non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L →
  meromorphicOrderAt L 1 ≠ 0 → meromorphicOrderAt L 1 ≠ 1 →
  E.«j».den ≠ 1 →
  ∀ f : ℕ → E.tateShafarevich, f 0 = 0 →
    (∀ n : ℕ, (2 : ℕ) • f (n + 1) = f n) → f 1 = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro hgood hmult E _ L hL h0 h1 f hf0 hf n
  have hstep : ∀ g : ℕ → E.tateShafarevich, g 0 = 0 →
      (∀ m : ℕ, (2 : ℕ) • g (m + 1) = g m) → g 1 = 0 := by
    intro g hg0 hg
    by_cases hj : E.«j».den = 1
    · exact hgood E L hL h0 h1 hj g hg0 hg
    · exact hmult E L hL h0 h1 hj g hg0 hg
  induction n with
  | zero => exact hf0
  | succ k ih => exact hstep (fun m => f (k + m)) ih (fun m => hf (k + m))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
