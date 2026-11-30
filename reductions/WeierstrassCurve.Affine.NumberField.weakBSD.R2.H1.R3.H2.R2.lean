import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3
import Mathlib

/-!
Split the truncated-moment certificate for Hasse-Weil meromorphic continuation
into uniform finite-window convergence of truncated logarithmic moments and
existence of a normalized entire multiplier sequence cancelling the exact
logarithmic moments at 2.
-/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R2

open scoped BigOperators

/-- Uniform finite-window convergence of the truncated logarithmic moments at 2 to the exact
Taylor coefficients of the Hasse-Weil L-series at 2. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let u := fun (X k : ℕ) ↦ (-1 : ℂ) ^ k *
      (∑ m ∈ Finset.range X, LSeries.term (LSeries.«logMul»^[k] f) 2 m) / k.factorial
    let a := fun k : ℕ ↦ (-1 : ℂ) ^ k * LSeries (LSeries.«logMul»^[k] f) 2 / k.factorial
    ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ X ≥ N, ∀ k ≤ N, ‖u X k - a k‖ ≤ ε

/-- Existence of a normalized entire multiplier sequence cancelling the exact logarithmic moments
at 2 within a common entire coefficient envelope. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let a := fun k : ℕ ↦ (-1 : ℂ) ^ k * LSeries (LSeries.«logMul»^[k] f) 2 / k.factorial
    ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ (∀ R : ℝ, 0 ≤ R → Summable fun k ↦ B k * R ^ k) ∧
      ∃ b : ℕ → ℂ, b 0 = 1 ∧ ∀ k,
        ‖b k‖ ≤ B k ∧ ‖∑ j ∈ Finset.range (k + 1), b j * a (k - j)‖ ≤ B k

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3.H2 := by
  intro hconv hmult K _ _ _ E _
  let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  let u : ℕ → ℕ → ℂ := fun X k ↦ (-1 : ℂ) ^ k *
    (∑ m ∈ Finset.range X, LSeries.term (LSeries.«logMul»^[k] f) 2 m) / k.factorial
  let a : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * LSeries (LSeries.«logMul»^[k] f) 2 / k.factorial
  obtain ⟨B, hB_nonneg, hB_sum, b, hb0, hb⟩ := hmult K E
  let M : ℕ → ℝ := fun k ↦ B k + 1 / (k.factorial : ℝ)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro k
    exact add_nonneg (hB_nonneg k) (div_nonneg zero_le_one (Nat.cast_nonneg _))
  · intro R hR
    have hadd : Summable fun k : ℕ ↦ B k * R ^ k + R ^ k / (k.factorial : ℝ) :=
      (hB_sum R hR).add (Real.summable_pow_div_factorial R)
    refine hadd.congr fun k ↦ ?_
    dsimp only [M]
    ring
  · intro N
    let S : ℝ := 1 + ∑ j ∈ Finset.range (N + 1), ‖b j‖
    have hS_pos : 0 < S := by
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (N + 1), ‖b j‖ :=
        Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      linarith
    have hNfac_pos : (0 : ℝ) < (N.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos N)
    let ε : ℝ := 1 / ((N.factorial : ℝ) * S)
    have hε_pos : 0 < ε := div_pos one_pos (mul_pos hNfac_pos hS_pos)
    obtain ⟨X, hXN, hX⟩ := hconv K E N ε hε_pos
    let q : Polynomial ℂ := ∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (b j)
    have hq_coeff : ∀ k ≤ N, q.coeff k = b k := by
      intro k hk
      have hk' : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.«lt_succ_of_le» hk)
      simp [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hk']
    refine ⟨X, hXN, q, ?_, ?_⟩
    · rw [hq_coeff 0 (Nat.«zero_le» N), hb0]
    · intro k hk
      constructor
      · rw [hq_coeff k hk]
        have h1 : 0 ≤ 1 / (k.factorial : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
        linarith [(hb k).1]
      · have hsum_eq : (∑ j ∈ Finset.range (k + 1), q.coeff j * u X (k - j)) =
            (∑ j ∈ Finset.range (k + 1), b j * a (k - j)) +
              ∑ j ∈ Finset.range (k + 1), b j * (u X (k - j) - a (k - j)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          have hjk : j ≤ k := Nat.«le_of_lt_succ» (Finset.mem_range.«mp» hj)
          rw [hq_coeff j (hjk.trans hk)]
          ring
        have herr : ‖∑ j ∈ Finset.range (k + 1), b j * (u X (k - j) - a (k - j))‖ ≤
            1 / (k.factorial : ℝ) := by
          calc ‖∑ j ∈ Finset.range (k + 1), b j * (u X (k - j) - a (k - j))‖
              ≤ ∑ j ∈ Finset.range (k + 1), ‖b j * (u X (k - j) - a (k - j))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range (k + 1), ‖b j‖ * ε := by
                apply Finset.sum_le_sum
                intro j _
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left
                  (hX (k - j) ((Nat.«sub_le» k j).trans hk)) (norm_nonneg _)
            _ = (∑ j ∈ Finset.range (k + 1), ‖b j‖) * ε := by
                rw [Finset.sum_mul]
            _ ≤ S * ε := by
                apply mul_le_mul_of_nonneg_right _ hε_pos.«le»
                have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) :=
                  Finset.range_mono (Nat.succ_le_succ hk)
                have hle : ∑ j ∈ Finset.range (k + 1), ‖b j‖ ≤
                    ∑ j ∈ Finset.range (N + 1), ‖b j‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
                linarith
            _ = 1 / (N.factorial : ℝ) := by
                dsimp only [ε]
                field_simp [hS_pos.«ne'», hNfac_pos.«ne'»]
            _ ≤ 1 / (k.factorial : ℝ) := by
                have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) :=
                  Nat.cast_pos.mpr (Nat.factorial_pos k)
                have hfac_le : (k.factorial : ℝ) ≤ (N.factorial : ℝ) :=
                  Nat.cast_le.mpr (Nat.factorial_le hk)
                exact one_div_le_one_div_of_le hkfac_pos hfac_le
        rw [hsum_eq]
        exact (norm_add_le _ _).trans (add_le_add (hb k).2 herr)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R2
