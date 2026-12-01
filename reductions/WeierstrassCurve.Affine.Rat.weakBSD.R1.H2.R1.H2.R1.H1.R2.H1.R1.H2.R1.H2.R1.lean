import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits uniform finite-Galois factoring of p-torsion Tate-Shafarevich 1-cocycles
into three disjoint prime regimes:
- `H1`: the wild prime `p = 2` (2-descent cocycles).
- `H2`: the wild prime `p = 3` (3-descent cocycles).
- `H3`: primes `p > 3` (tame primes `p ≥ 5` for additive reduction).
-/

open ContinuousCohomology CategoryTheory

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1

/-- Uniform finite-Galois factoring of 2-torsion Tate-Shafarevich 1-cocycles (`p = 2`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime → p = 2 →
    Finite {P : E.galoisRepresentation // p • P = 0} →
    ∃ (S : Finset ℕ) (d : ℕ), ∀ z : cocycles E.galoisRepresentation 1,
      p • z = 0 → π E.galoisRepresentation 1 z ∈ E.tateShafarevich →
      ∃ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
        letI : NumberField F := @NumberField.«mk» _ _ inferInstance F.finiteDimensional
        letI : Normal ℚ F := F.«isGalois».«to_normal»
        Module.finrank ℚ F ≤ d ∧ (NumberField.discr F).natAbs.«primeFactors» ⊆ S ∧
        ∃ f : (F ≃ₐ[ℚ] F) → (F ≃ₐ[ℚ] F) → {P : E.galoisRepresentation // p • P = 0},
          ∀ s t : Field.absoluteGaloisGroup ℚ,
            ((TopRep.homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 s t =
            (f (s.restrictNormal (F : Type)) (t.restrictNormal (F : Type))).1

/-- Uniform finite-Galois factoring of 3-torsion Tate-Shafarevich 1-cocycles (`p = 3`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime → p = 3 →
    Finite {P : E.galoisRepresentation // p • P = 0} →
    ∃ (S : Finset ℕ) (d : ℕ), ∀ z : cocycles E.galoisRepresentation 1,
      p • z = 0 → π E.galoisRepresentation 1 z ∈ E.tateShafarevich →
      ∃ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
        letI : NumberField F := @NumberField.«mk» _ _ inferInstance F.finiteDimensional
        letI : Normal ℚ F := F.«isGalois».«to_normal»
        Module.finrank ℚ F ≤ d ∧ (NumberField.discr F).natAbs.«primeFactors» ⊆ S ∧
        ∃ f : (F ≃ₐ[ℚ] F) → (F ≃ₐ[ℚ] F) → {P : E.galoisRepresentation // p • P = 0},
          ∀ s t : Field.absoluteGaloisGroup ℚ,
            ((TopRep.homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 s t =
            (f (s.restrictNormal (F : Type)) (t.restrictNormal (F : Type))).1

/-- Uniform finite-Galois factoring of p-torsion Tate-Shafarevich 1-cocycles for primes `p > 3`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime → 3 < p →
    Finite {P : E.galoisRepresentation // p • P = 0} →
    ∃ (S : Finset ℕ) (d : ℕ), ∀ z : cocycles E.galoisRepresentation 1,
      p • z = 0 → π E.galoisRepresentation 1 z ∈ E.tateShafarevich →
      ∃ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
        letI : NumberField F := @NumberField.«mk» _ _ inferInstance F.finiteDimensional
        letI : Normal ℚ F := F.«isGalois».«to_normal»
        Module.finrank ℚ F ≤ d ∧ (NumberField.discr F).natAbs.«primeFactors» ⊆ S ∧
        ∃ f : (F ≃ₐ[ℚ] F) → (F ≃ₐ[ℚ] F) → {P : E.galoisRepresentation // p • P = 0},
          ∀ s t : Field.absoluteGaloisGroup ℚ,
            ((TopRep.homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 s t =
            (f (s.restrictNormal (F : Type)) (t.restrictNormal (F : Type))).1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro h2 h3 hgt E _ p hp hfin
  by_cases hp2 : p = 2
  · exact h2 E p hp hp2 hfin
  · by_cases hp3 : p = 3
    · exact h3 E p hp hp3 hfin
    · have h5 : 3 < p := by
        have h1 : 1 < p := Nat.Prime.«one_lt» hp
        omega
      exact hgt E p hp h5 hfin

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1
