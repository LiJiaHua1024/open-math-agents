import OMAReductions.R_Erdos101_erdos_101_R32
import Mathlib

-- Reduction Erdos101.erdos_101.R32.H2.R1 of step Erdos101.erdos_101.R32.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos101_erdos_101_R32.H2` into:
- `H1`: quadratic lower bound `3 * ε ^ 2 * |S| ^ 2 < ∑_{p ∈ I_core} deg_int(p)` on the
  straddling-interior incidence energy of `I_core` together with strict boundary separation
  `∃ p_ext ∈ S \ I_core, deg_int(p_ext) = 0`;
- `H2`: sub-Steiner contradiction core for five-free four-point line configurations equipped
  with the `(Ends, IntPts)` open-segment partition, the heavy interior core `I_core`, its
  quadratic interior-incidence energy lower bound, and a zero-interior extreme boundary point
  outside `I_core`.
-/

namespace OMA.R_Erdos101_erdos_101_R32_H2_R1

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Heavy-core interior incidence energy lower bound and strict extreme-boundary separation. -/
def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∀ (S I_core : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (IntPts : AffineSubspace ℝ ℝ² → Finset ℝ²),
      I_core ⊆ S →
      3 * ε * (S.card : ℝ) < (I_core.card : ℝ) →
      (∀ p ∈ I_core, ε * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ IntPts L)).card : ℝ)) →
      (∀ c : ℝ², ∃ p_ext ∈ S,
        (∀ x ∈ S, (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ≤
          (p_ext 0 - c 0) ^ 2 + (p_ext 1 - c 1) ^ 2) ∧
        (B.filter (fun L => p_ext ∈ IntPts L)).card = 0) →
      3 * ε ^ 2 * (S.card : ℝ) ^ 2 <
        ∑ p ∈ I_core, ((B.filter (fun L => p ∈ IntPts L)).card : ℝ) ∧
      ∃ p_ext ∈ S \ I_core, (B.filter (fun L => p_ext ∈ IntPts L)).card = 0

/-- Sub-Steiner contradiction core with open-segment straddling, quadratic core interior energy,
and a zero-interior extreme boundary vertex strictly outside `I_core`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S I_core : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (Ends IntPts : AffineSubspace ℝ ℝ² → Finset ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ L ∈ B,
        (Ends L).card = 2 ∧
        (IntPts L).card = 2 ∧
        Disjoint (Ends L) (IntPts L) ∧
        Ends L ∪ IntPts L = S.filter (fun p => p ∈ L) ∧
        ∃ e₀ e₁ : ℝ², e₀ ≠ e₁ ∧ Ends L = {e₀, e₁} ∧
          ∀ q ∈ IntPts L, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap e₀ e₁ t = q) →
      I_core ⊆ S →
      3 * ε * (S.card : ℝ) < (I_core.card : ℝ) →
      (∀ p ∈ I_core, ε * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ IntPts L)).card : ℝ)) →
      3 * ε ^ 2 * (S.card : ℝ) ^ 2 <
        ∑ p ∈ I_core, ((B.filter (fun L => p ∈ IntPts L)).card : ℝ) →
      (∃ p_ext ∈ S \ I_core, (B.filter (fun L => p_ext ∈ IntPts L)).card = 0) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R32.H2 := by
  intro h1 h2 ε hε0 hε12
  obtain ⟨N, hN⟩ := h2 ε hε0 hε12
  refine ⟨N, fun S I_core B Ends IntPts hSN hnc hB _hpair hgt hSplit _hSE _hSI hExt hsub hIcard hIdeg => ?_⟩
  obtain ⟨henergy, hbdry⟩ := h1 ε hε0 S I_core B IntPts hsub hIcard hIdeg hExt
  have hSplit' : ∀ L ∈ B,
      (Ends L).card = 2 ∧
      (IntPts L).card = 2 ∧
      Disjoint (Ends L) (IntPts L) ∧
      Ends L ∪ IntPts L = S.filter (fun p => p ∈ L) ∧
      ∃ e₀ e₁ : ℝ², e₀ ≠ e₁ ∧ Ends L = {e₀, e₁} ∧
        ∀ q ∈ IntPts L, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap e₀ e₁ t = q := by
    intro L hL
    obtain ⟨hc1, hc2, hdisj, hunion, e₀, e₁, hne, heq, hseg, _⟩ := hSplit L hL
    exact ⟨hc1, hc2, hdisj, hunion, e₀, e₁, hne, heq, hseg⟩
  exact hN S I_core B Ends IntPts hSN hnc hB hgt hSplit' hsub hIcard hIdeg henergy hbdry

end OMA.R_Erdos101_erdos_101_R32_H2_R1
