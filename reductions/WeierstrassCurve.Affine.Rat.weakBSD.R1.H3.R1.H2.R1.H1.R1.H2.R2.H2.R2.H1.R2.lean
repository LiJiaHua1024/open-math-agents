import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1
-- Credit: @LiJiaHua1024

/-!
Partitions coefficient-form modularity for the thirteen rational CM `j`-invariants into three
disjoint endomorphism-ring regimes:
- `H1`: extra-automorphism CM curves (`j in {0, 1728}`, discriminants `-3` and `-4`).
- `H2`: remaining seven maximal-order CM curves (`D in {-7, -8, -11, -19, -43, -67, -163}`).
- `H3`: four non-maximal-order CM curves of conductor greater than 1 (`D in {-12, -16, -27, -28}`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R2

open ModularForm

/-- Coefficient-form modularity for extra-automorphism rational CM curves (`j ∈ {0, 1728}`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∈ ({0, 1728} : Set ℚ) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Coefficient-form modularity for maximal-order rational CM curves with `|Aut(E)| = 2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∈ ({-3375, 8000, -32768, -884736, -884736000, -147197952000,
      -262537412640768000} : Set ℚ) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Coefficient-form modularity for non-maximal-order rational CM curves (`D ∈ {-12, -16, -27, -28}`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∈ ({54000, 287496, -12288000, 16581375} : Set ℚ) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2.H1 := by
  intro hextra hmax hnonmax E _ hj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hextra E (by simp [h])
  · exact hextra E (by simp [h])
  · exact hmax E (by simp [h])
  · exact hmax E (by simp [h])
  · exact hmax E (by simp [h])
  · exact hnonmax E (by simp [h])
  · exact hnonmax E (by simp [h])
  · exact hmax E (by simp [h])
  · exact hnonmax E (by simp [h])
  · exact hnonmax E (by simp [h])
  · exact hmax E (by simp [h])
  · exact hmax E (by simp [h])
  · exact hmax E (by simp [h])

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R2
