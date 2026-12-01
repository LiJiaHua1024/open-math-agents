import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H4.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H4
-- Credit: @LiJiaHua1024

/-!
Splits modularity for the 11 remaining rational CM j-invariants (excluding 0 and 1728)
into maximal versus non-maximal imaginary quadratic orders of class number one:
- `H1`: The 7 maximal-order CM j-invariants (fundamental discriminants -7, -8, -11, -19, -43, -67, -163).
- `H2`: The 4 non-maximal-order CM j-invariants (non-fundamental discriminants -12, -16, -27, -28).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H4_R1

open WeierstrassCurve ModularForm Matrix MatrixGroups

/-- Quadratic twists for the 7 maximal-order rational CM j-invariants other than 0 and 1728. -/
def H1 : Prop :=
  ∀ t : ℚ, t ∈ ({-3375, 8000, -32768, -884736, -884736000, -147197952000,
      -262537412640768000} : Set ℚ) →
    ∀ d : ℚ, d ≠ 0 →
      let W : WeierstrassCurve ℚ :=
        ⟨0, 0, 0, -3 * (t / (t - 1728)) * d ^ 2, -2 * (t / (t - 1728)) * d ^ 3⟩
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
          ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

/-- Quadratic twists for the 4 non-maximal-order rational CM j-invariants. -/
def H2 : Prop :=
  ∀ t : ℚ, t ∈ ({54000, 287496, -12288000, 16581375} : Set ℚ) →
    ∀ d : ℚ, d ≠ 0 →
      let W : WeierstrassCurve ℚ :=
        ⟨0, 0, 0, -3 * (t / (t - 1728)) * d ^ 2, -2 * (t / (t - 1728)) * d ^ 3⟩
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
          ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1.H4 := by
  intro hmax hnonmax t ht d hd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmax (-3375) (by simp) d hd
  · exact hmax 8000 (by simp) d hd
  · exact hmax (-32768) (by simp) d hd
  · exact hnonmax 54000 (by simp) d hd
  · exact hnonmax 287496 (by simp) d hd
  · exact hmax (-884736) (by simp) d hd
  · exact hnonmax (-12288000) (by simp) d hd
  · exact hnonmax 16581375 (by simp) d hd
  · exact hmax (-884736000) (by simp) d hd
  · exact hmax (-147197952000) (by simp) d hd
  · exact hmax (-262537412640768000) (by simp) d hd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H4_R1
