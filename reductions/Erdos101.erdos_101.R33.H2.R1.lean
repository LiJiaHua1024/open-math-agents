import OMAReductions.R_Erdos101_erdos_101_R33
import Mathlib

-- Reduction Erdos101.erdos_101.R33.H2.R1 of step Erdos101.erdos_101.R33.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R33.H2` into:
- `H1`: realization of the injective Menelaus coordinate map `L ↦ (β L, γ L)` on `B_trans` as
  an explicit dual finite point set `P_dual : Finset (ℝ × ℝ)` of equal cardinality with nonzero
  coordinates;
- `H2`: pure dual Menelaus contradiction core asserting that no arbitrarily large five-free `S`
  with barycentric coordinates `(w₀, w₁, w₂)` supports more than `(ε / 2) * |S| ^ 2` distinct
  nonzero dual Menelaus pairs `(u.1, u.2)` cutting four-point lines of `S`.
-/

namespace OMA.R_Erdos101_erdos_101_R33_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Realization of injective nonzero Menelaus line coordinates as a dual finite set in `ℝ × ℝ`. -/
def H1 : Prop :=
  ∀ (B_trans : Finset (AffineSubspace ℝ ℝ²)) (w₀ w₁ w₂ : ℝ² → ℝ)
    (β γ : AffineSubspace ℝ ℝ² → ℝ),
    Set.InjOn (fun L => (β L, γ L)) (B_trans : Set (AffineSubspace ℝ ℝ²)) →
    (∀ L ∈ B_trans,
      β L ≠ 0 ∧ γ L ≠ 0 ∧
      ∀ p : ℝ², p ∈ L ↔ w₀ p + β L * w₁ p + γ L * w₂ p = 0) →
    ∃ P_dual : Finset (ℝ × ℝ),
      P_dual.card = B_trans.card ∧
      ∀ u ∈ P_dual,
        u.1 ≠ 0 ∧ u.2 ≠ 0 ∧
        ∃ L ∈ B_trans,
          ∀ p : ℝ², p ∈ L ↔ w₀ p + u.1 * w₁ p + u.2 * w₂ p = 0

/-- Dual Menelaus contradiction core in `ℝ × ℝ` relative to a barycentric simplex `(v₀, v₁, v₂)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (v₀ v₁ v₂ : ℝ²) (w₀ w₁ w₂ : ℝ² → ℝ) (P_dual : Finset (ℝ × ℝ)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      v₀ ∈ S → v₁ ∈ S → v₂ ∈ S →
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      (∀ p : ℝ², w₀ p + w₁ p + w₂ p = 1 ∧
        w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 = p 0 ∧
        w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 = p 1) →
      (ε / 2) * (S.card : ℝ) ^ 2 < (P_dual.card : ℝ) →
      (∀ u ∈ P_dual,
        u.1 ≠ 0 ∧ u.2 ≠ 0 ∧
        ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²),
          ∀ p : ℝ², p ∈ L ↔ w₀ p + u.1 * w₁ p + u.2 * w₂ p = 0) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R33.H2 := by
  intro h1 h2 ε hε0 hε12
  obtain ⟨N, hN⟩ := h2 ε hε0 hε12
  refine ⟨N, fun S B B_trans v₀ v₁ v₂ w₀ w₁ w₂ β γ hSN hnc hB _hpair _hgt hv0 hv1 hv2 hne01 hne02 hne12 hbary hBt_eq _hBle hBt_gt hinj hmen => ?_⟩
  obtain ⟨P_dual, hPcard, hPmem⟩ := h1 B_trans w₀ w₁ w₂ β γ hinj hmen
  have hPgt : (ε / 2) * (S.card : ℝ) ^ 2 < (P_dual.card : ℝ) := by
    rw [hPcard]
    exact hBt_gt
  have hPlines : ∀ u ∈ P_dual,
      u.1 ≠ 0 ∧ u.2 ≠ 0 ∧
      ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²),
        ∀ p : ℝ², p ∈ L ↔ w₀ p + u.1 * w₁ p + u.2 * w₂ p = 0 := by
    intro u hu
    obtain ⟨hu1, hu2, L, hL_Bt, hL_eq⟩ := hPmem u hu
    have hL_B : L ∈ B := by
      rw [hBt_eq] at hL_Bt
      exact (Finset.mem_filter.«mp» hL_Bt).1
    exact ⟨hu1, hu2, L, (hB L).«mp» hL_B, hL_eq⟩
  exact hN S v₀ v₁ v₂ w₀ w₁ w₂ P_dual hSN hnc hv0 hv1 hv2 hne01 hne02 hne12 hbary hPgt hPlines

end OMA.R_Erdos101_erdos_101_R33_H2_R1
