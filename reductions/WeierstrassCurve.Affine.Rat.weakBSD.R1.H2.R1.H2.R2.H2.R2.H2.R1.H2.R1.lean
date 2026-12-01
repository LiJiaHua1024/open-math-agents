import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R2.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits finite-order character detection on the order-two subgroup of Sha over
the 2-torsion splitting field (for curves outside the covered congruent-number
block family) into three disjoint arithmetic regimes by j-invariant:
- `H1`: CM curves with `j = 0` (automorphism group of order 6).
- `H2`: CM curves with `j = 1728` (automorphism group of order 4).
- `H3`: generic non-special curves with `j ≠ 0` and `j ≠ 1728`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1

/-- Character detection of order-two Sha classes for non-covered curves with `j = 0`. -/
def H1 : Prop :=
  let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
  let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
  let model (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩
  let support (bs : List (Finset ℕ)) := bs.foldr (· ∪ ·) ∅
  let ordered (S T : Finset ℕ) := Disjoint S T ∧ ∀ p ∈ S, ∀ q ∈ T, jacobiSym p q = 1
  let covered (E : WeierstrassCurve.Affine ℚ) :=
    ∃ (bs : List (Finset ℕ)) (v : WeierstrassCurve.VariableChange ℚ),
      bs.Pairwise ordered ∧
      (∀ S ∈ bs, S.card ≤ 4 ∧ regular S ∧ ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3) ∧
      E = v • model (∏ p ∈ support bs, p)
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ¬ covered E → E.«j» = 0 →
    let K := E.twoTorsionPolynomial.«toPoly».SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).«toAffine».tateShafarevich
    ∃ k m : ℕ, ∃ χ : Fin m → A →+ ZMod (2^k),
      ∀ a : A, 2 • a = 0 → (∀ i, χ i a = 0) → a = 0

/-- Character detection of order-two Sha classes for non-covered curves with `j = 1728`. -/
def H2 : Prop :=
  let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
  let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
  let model (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩
  let support (bs : List (Finset ℕ)) := bs.foldr (· ∪ ·) ∅
  let ordered (S T : Finset ℕ) := Disjoint S T ∧ ∀ p ∈ S, ∀ q ∈ T, jacobiSym p q = 1
  let covered (E : WeierstrassCurve.Affine ℚ) :=
    ∃ (bs : List (Finset ℕ)) (v : WeierstrassCurve.VariableChange ℚ),
      bs.Pairwise ordered ∧
      (∀ S ∈ bs, S.card ≤ 4 ∧ regular S ∧ ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3) ∧
      E = v • model (∏ p ∈ support bs, p)
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ¬ covered E → E.«j» = 1728 →
    let K := E.twoTorsionPolynomial.«toPoly».SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).«toAffine».tateShafarevich
    ∃ k m : ℕ, ∃ χ : Fin m → A →+ ZMod (2^k),
      ∀ a : A, 2 • a = 0 → (∀ i, χ i a = 0) → a = 0

/-- Character detection of order-two Sha classes for non-covered curves with `j ≠ 0` and `j ≠ 1728`. -/
def H3 : Prop :=
  let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
  let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
  let model (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩
  let support (bs : List (Finset ℕ)) := bs.foldr (· ∪ ·) ∅
  let ordered (S T : Finset ℕ) := Disjoint S T ∧ ∀ p ∈ S, ∀ q ∈ T, jacobiSym p q = 1
  let covered (E : WeierstrassCurve.Affine ℚ) :=
    ∃ (bs : List (Finset ℕ)) (v : WeierstrassCurve.VariableChange ℚ),
      bs.Pairwise ordered ∧
      (∀ S ∈ bs, S.card ≤ 4 ∧ regular S ∧ ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3) ∧
      E = v • model (∏ p ∈ support bs, p)
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ¬ covered E → E.«j» ≠ 0 → E.«j» ≠ 1728 →
    let K := E.twoTorsionPolynomial.«toPoly».SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).«toAffine».tateShafarevich
    ∃ k m : ℕ, ∃ χ : Fin m → A →+ ZMod (2^k),
      ∀ a : A, 2 • a = 0 → (∀ i, χ i a = 0) → a = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro hcm0 hcm1728 hgen row regular model support ordered covered E hE hnc
  by_cases hj0 : E.«j» = 0
  · exact hcm0 E hnc hj0
  · by_cases hj1728 : E.«j» = 1728
    · exact hcm1728 E hnc hj1728
    · exact hgen E hnc hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1
