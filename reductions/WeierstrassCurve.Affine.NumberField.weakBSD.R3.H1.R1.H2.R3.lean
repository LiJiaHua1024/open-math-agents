import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
# Archimedean signature split for Hasse-Weil meromorphic continuation

Splits far-right-ray meromorphic continuation of the L-series of an elliptic curve `E` over a
number field `K` according to the archimedean signature of `K`:

- `H1`: totally real number fields (every infinite place is real). Potential modularity and Brauer
  induction establish meromorphic continuation for every elliptic curve over every totally real
  number field.
- `H2`: totally complex number fields (every infinite place is complex), including CM fields where
  potential automorphy is known.
- `H3`: mixed-signature number fields (having both a real place and a complex place), which isolate
  the remaining open frontier such as mixed-signature cubic fields.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R3

/-- Far-right meromorphic continuation over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∀ v : NumberField.InfinitePlace K, v.IsReal) →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Far-right meromorphic continuation over totally complex number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∀ v : NumberField.InfinitePlace K, v.IsComplex) →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Far-right meromorphic continuation over mixed-signature number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ v : NumberField.InfinitePlace K, v.IsReal) ∧
      (∃ w : NumberField.InfinitePlace K, w.IsComplex) →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  by_cases hreal : ∀ v : NumberField.InfinitePlace K, v.IsReal
  · exact h1 K E hreal
  · by_cases hcx : ∀ v : NumberField.InfinitePlace K, v.IsComplex
    · exact h2 K E hcx
    · push_neg at hreal hcx
      rcases hreal with ⟨w, hw⟩
      rcases hcx with ⟨v, hv⟩
      have hvreal : v.IsReal := by
        by_contra hnr
        exact hv (NumberField.InfinitePlace.«not_isReal_iff_isComplex».mp hnr)
      exact h3 K E
        ⟨⟨v, hvreal⟩, ⟨w, NumberField.InfinitePlace.«not_isReal_iff_isComplex».mp hw⟩⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R3
