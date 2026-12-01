import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the unit normalization and coprime multiplicativity of the Gaussian-integer
norm sum `b n` into its two independent arithmetic components:
- `H1`: normalization at norm 1 (`b 1 = 1`), summing over the four Gaussian units.
- `H2`: multiplicativity at coprime norms (`b (a * b') = b a * b b'`), from unique
  factorization of ideals in Z[i].
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R2

/-- Normalization at norm 1 of the unit-averaged Gaussian-integer character sum. -/
def H1 : Prop :=
  ∀ (m : ℕ), 0 < m → 4 ∣ m →
    ∀ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
      let q := Ideal.Quotient.«mk» (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.«toComplex» u.val = 1) →
      let b := fun n : ℕ ↦
        (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.«toComplex» z else 0) / 4
      b 1 = 1

/-- Multiplicativity at coprime norms of the unit-averaged Gaussian-integer character sum. -/
def H2 : Prop :=
  ∀ (m : ℕ), 0 < m → 4 ∣ m →
    ∀ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
      let q := Ideal.Quotient.«mk» (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.«toComplex» u.val = 1) →
      let b := fun n : ℕ ↦
        (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.«toComplex» z else 0) / 4
      ∀ a b' : ℕ, a.Coprime b' → b (a * b') = b a * b b'

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hm h4 χ q hu b
  exact ⟨h1 m hm h4 χ hu, h2 m hm h4 χ hu⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R2
