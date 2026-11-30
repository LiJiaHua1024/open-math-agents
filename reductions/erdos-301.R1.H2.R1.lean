import OMAReductions.R_erdos_301_R1

-- Credit: @LiJiaHua1024

/-!
# Reduction erdos-301 R1 H2 R1

For any admissible `A ⊆ {1, …, N}` and any `ε > 0`, strip out the tiny elements
`A ∩ [1, ⌊(ε / 6) * N⌋]` (at most `(ε / 6) * N` elements), leaving an admissible subset
`A' ⊆ (⌊(ε / 6) * N⌋, N]`. If `|A' ∩ [1, N/2]| ≤ (ε / 6) * N`, then `|A'| ≤ (N - N/2) + (ε / 6) * N`,
closing the bound directly. The remaining sets split by whether `A'` occupies more than half of
the upper interval `(N/2, N]`:
* `H1`: dense upper half (`N - N / 2 < 2 * |A' ∩ (N/2, N]|`) and nontrivial lower half.
* `H2`: sparse upper half (`2 * |A' ∩ (N/2, N]| ≤ N - N / 2`), where bounding `|A' ∩ [1, N/2]|`
  by `(1 / 4 + 2 * ε / 3) * N` closes the total size bound.
-/

namespace OMA.R_erdos_301_R1_H2_R1

open Filter

/-- Dense upper-half regime: admissible sets supported on `(⌊(ε / 3) * N⌋, N]` with nontrivial
lower-half density and upper-half density above `1 / 2` have size at most `(1 / 2 + 2 * ε / 3) * N`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.Ioc ⌊(ε / 3) * (N : ℝ)⌋₊ N →
        OMA.S_erdos_301.NoUnitFractionSolution A →
        (ε / 3) * (N : ℝ) < ((A.filter (· ≤ N / 2)).card : ℝ) →
        N - N / 2 < 2 * (A.filter (N / 2 < ·)).card →
        (A.card : ℝ) ≤ (1 / 2 + 2 * ε / 3) * (N : ℝ)

/-- Sparse upper-half regime: admissible sets supported on `(⌊(ε / 3) * N⌋, N]` with upper-half
density at most `1 / 2` have at most `(1 / 4 + 2 * ε / 3) * N` elements in `[1, N / 2]`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.Ioc ⌊(ε / 3) * (N : ℝ)⌋₊ N →
        OMA.S_erdos_301.NoUnitFractionSolution A →
        2 * (A.filter (N / 2 < ·)).card ≤ N - N / 2 →
        ((A.filter (· ≤ N / 2)).card : ℝ) ≤ (1 / 4 + 2 * ε / 3) * (N : ℝ)

lemma noUnitFractionSolution_subset {A B : Finset ℕ} (hBA : B ⊆ A)
    (hA : OMA.S_erdos_301.NoUnitFractionSolution A) :
    OMA.S_erdos_301.NoUnitFractionSolution B := by
  intro a ha C hCB haC
  exact hA a (hBA ha) C (hCB.trans hBA) haC

lemma card_split_le (A : Finset ℕ) (k : ℕ) :
    A.card = (A.filter (· ≤ k)).card + (A.filter (k < ·)).card := by
  have hunion : A.filter (· ≤ k) ∪ A.filter (k < ·) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h : x ≤ k
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hdisj : Disjoint (A.filter (· ≤ k)) (A.filter (k < ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

theorem main : H1 → H2 → OMA.R_erdos_301_R1.H2 := by
  intro h1 h2 ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.«mp» (h1 (ε / 2) hε2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.«mp» (h2 (ε / 2) hε2)
  rw [eventually_atTop]
  refine ⟨max (max N₁ N₂) (⌈(2 : ℝ) / ε⌉₊ + 1), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : ⌈(2 : ℝ) / ε⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_eps : (1 : ℝ) ≤ (ε / 2) * (N : ℝ) := by
    have hceil : (2 : ℝ) / ε ≤ (N : ℝ) := by
      have h1' : (2 : ℝ) / ε ≤ (⌈(2 : ℝ) / ε⌉₊ : ℝ) := Nat.«le_ceil» _
      have h2' : (⌈(2 : ℝ) / ε⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈(2 : ℝ) / ε⌉₊ ≤ N by omega)
      linarith
    have hmul : (2 : ℝ) ≤ ε * (N : ℝ) := by
      have := (div_le_iff₀ hε).«mp» hceil
      linarith
    linarith
  have hsup : OMA.S_erdos_301.f N ≤ ⌊(1 / 2 + ε) * (N : ℝ)⌋₊ := by
    unfold OMA.S_erdos_301.f
    apply Finset.sup_le
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    rcases hA with ⟨hAsub, hAnu⟩
    refine Nat.«le_floor» ?_
    set k : ℕ := ⌊((ε / 2) / 3) * (N : ℝ)⌋₊ with hk_def
    set A_tiny := A.filter (· ≤ k)
    set A' := A.filter (k < ·)
    have hA_card : A.card = A_tiny.card + A'.card := card_split_le A k
    have hA_tiny_sub : A_tiny ⊆ Finset.Icc 1 k := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxIcc := hAsub hx.1
      rw [Finset.mem_Icc] at hxIcc ⊢
      exact ⟨hxIcc.1, hx.2⟩
    have hA_tiny_card : (A_tiny.card : ℝ) ≤ (ε / 6) * (N : ℝ) := by
      have hle : A_tiny.card ≤ k := by
        calc A_tiny.card ≤ (Finset.Icc 1 k).card := Finset.card_le_card hA_tiny_sub
          _ = k := by simp
      have hk_le : (k : ℝ) ≤ ((ε / 2) / 3) * (N : ℝ) := by
        apply Nat.floor_le
        positivity
      have hle' : (A_tiny.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
      linarith
    have hA'_sub : A' ⊆ Finset.Ioc k N := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxIcc := hAsub hx.1
      rw [Finset.mem_Icc] at hxIcc
      rw [Finset.mem_Ioc]
      exact ⟨hx.2, hxIcc.2⟩
    have hA'_nu : OMA.S_erdos_301.NoUnitFractionSolution A' :=
      noUnitFractionSolution_subset (Finset.filter_subset _ A) hAnu
    have hA'_split : A'.card = (A'.filter (· ≤ N / 2)).card + (A'.filter (N / 2 < ·)).card :=
      card_split_le A' (N / 2)
    have hA'_large_sub : A'.filter (N / 2 < ·) ⊆ Finset.Ioc (N / 2) N := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxIoc := hA'_sub hx.1
      rw [Finset.mem_Ioc] at hxIoc ⊢
      exact ⟨hx.2, hxIoc.2⟩
    have hA'_large_le : (A'.filter (N / 2 < ·)).card ≤ N - N / 2 := by
      calc (A'.filter (N / 2 < ·)).card ≤ (Finset.Ioc (N / 2) N).card := Finset.card_le_card hA'_large_sub
        _ = N - N / 2 := by simp
    have hhalf : ((N - N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 + 1 / 2 := by
      have hdiv : 2 * (N - N / 2) ≤ N + 1 := by omega
      have hdiv' : (2 : ℝ) * ((N - N / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hdiv
      linarith
    have hA'_card_bound : (A'.card : ℝ) ≤ (1 / 2 + ε / 3) * (N : ℝ) + 1 / 2 := by
      by_cases hsmall : ((ε / 2) / 3) * (N : ℝ) < ((A'.filter (· ≤ N / 2)).card : ℝ)
      · by_cases hlarge : N - N / 2 < 2 * (A'.filter (N / 2 < ·)).card
        · have hbound := hN₁ N hN1 A' hA'_sub hA'_nu hsmall hlarge
          linarith
        · push Not at hlarge
          have hbound := hN₂ N hN2 A' hA'_sub hA'_nu hlarge
          have hlarge' : (2 : ℝ) * ((A'.filter (N / 2 < ·)).card : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) := by
            exact_mod_cast hlarge
          have hsplit' : (A'.card : ℝ) = ((A'.filter (· ≤ N / 2)).card : ℝ) + ((A'.filter (N / 2 < ·)).card : ℝ) := by
            exact_mod_cast hA'_split
          linarith
      · push Not at hsmall
        have hlarge' : ((A'.filter (N / 2 < ·)).card : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) := by
          exact_mod_cast hA'_large_le
        have hsplit' : (A'.card : ℝ) = ((A'.filter (· ≤ N / 2)).card : ℝ) + ((A'.filter (N / 2 < ·)).card : ℝ) := by
          exact_mod_cast hA'_split
        linarith
    have hA_card' : (A.card : ℝ) = (A_tiny.card : ℝ) + (A'.card : ℝ) := by
      exact_mod_cast hA_card
    linarith
  have hsup' : (OMA.S_erdos_301.f N : ℝ) ≤ (⌊(1 / 2 + ε) * (N : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast hsup
  have hfloor : (⌊(1 / 2 + ε) * (N : ℝ)⌋₊ : ℝ) ≤ (1 / 2 + ε) * (N : ℝ) := by
    apply Nat.floor_le
    positivity
  linarith

end OMA.R_erdos_301_R1_H2_R1
