import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H3.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the quadratic-extension restriction kernel bound on Tate-Shafarevich groups
into a restriction-corestriction composition identity and a kernel annihilation lemma:
- `H1`: Existence of restriction and corestriction homomorphisms satisfying
  `cor (res x) = (Module.finrank ℚ K) • x`.
- `H2`: Any homomorphism with a left-inverse up to scalar `d` has kernel annihilated by `d`.
-/

open NumberField
open scoped MatrixGroups ModularForm

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1

/-- Restriction and corestriction between `E.tateShafarevich` and `(E.baseChange K).tateShafarevich` compose to multiplication by the extension degree. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [DecidableEq K],
    ∃ (res : E.tateShafarevich →+ (E.baseChange K).tateShafarevich)
      (cor : (E.baseChange K).tateShafarevich →+ E.tateShafarevich),
      ∀ x : E.tateShafarevich, cor (res x) = (Module.finrank ℚ K) • x

/-- If `cor (res x) = d • x` for all `x`, then every element in the kernel of `res` is annihilated by `d`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [DecidableEq K] (d : ℕ)
    (res : E.tateShafarevich →+ (E.baseChange K).tateShafarevich)
    (cor : (E.baseChange K).tateShafarevich →+ E.tateShafarevich),
    (∀ x : E.tateShafarevich, cor (res x) = d • x) →
    ∀ x : E.tateShafarevich, res x = 0 → d • x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1.H3 := by
  intro hrc hker E _ K _ _ _ hdeg
  obtain ⟨res, cor, hcomp⟩ := hrc E K
  refine ⟨res, fun x hx => ?_⟩
  rw [← hdeg]
  exact hker E K (Module.finrank ℚ K) res cor hcomp x hx

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1
