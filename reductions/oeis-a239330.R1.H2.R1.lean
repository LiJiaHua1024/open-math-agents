import OMAReductions.R_oeis_a239330_R1

/-!
# Splitting odd n > 25 for OEIS A239330 into finite range and half-range prime witnesses

For odd n > 100, exhibiting one qualifying odd prime p <= n / 2 (H2) and one qualifying
odd prime n / 2 < p <= n (H3) yields two distinct elements in the filtered range [3, n],
proving 2 <= a n. The remaining odd values 25 < n <= 100 are isolated in H1.
-- Credit: @LiJiaHua1024
-/

namespace OMA.R_oeis_a239330_R1_H2_R1

open OMA.S_oeis_a239330

/-- Finite range 25 < n <= 100 for odd n: 2 <= a n. -/
def H1 : Prop :=
  ∀ n : ℕ, 25 < n → n ≤ 100 → Odd n → 2 ≤ a n

/-- Lower half-range witness for odd n > 100: a prime 3 <= p <= n / 2 with prime interval count. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n →
    ∃ p : ℕ, 3 ≤ p ∧ 2 * p ≤ n ∧ p.Prime ∧
      (Nat.«primeCounting» (n * (p + 1) / 2) - Nat.«primeCounting» (n * (p - 1) / 2)).Prime

/-- Upper half-range witness for odd n > 100: a prime n / 2 < p <= n with prime interval count. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n →
    ∃ p : ℕ, n < 2 * p ∧ p ≤ n ∧ p.Prime ∧
      (Nat.«primeCounting» (n * (p + 1) / 2) - Nat.«primeCounting» (n * (p - 1) / 2)).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a239330_R1.H2 := by
  intro h1 h2 h3 n hn hodd
  by_cases hle : n ≤ 100
  · exact h1 n hn hle hodd
  · have hgt : 100 < n := by omega
    obtain ⟨p1, hp1_ge, hp1_half, hp1_prime, hp1_cnt⟩ := h2 n hgt hodd
    obtain ⟨p2, hp2_half, hp2_le, hp2_prime, hp2_cnt⟩ := h3 n hgt hodd
    have hp1_mem :
        p1 ∈ (Finset.Icc 3 n).filter fun p =>
          p.Prime ∧ (Nat.«primeCounting» (n * (p + 1) / 2) -
            Nat.«primeCounting» (n * (p - 1) / 2)).Prime := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1_ge, by omega⟩, hp1_prime, hp1_cnt⟩
    have hp2_mem :
        p2 ∈ (Finset.Icc 3 n).filter fun p =>
          p.Prime ∧ (Nat.«primeCounting» (n * (p + 1) / 2) -
            Nat.«primeCounting» (n * (p - 1) / 2)).Prime := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp2_le⟩, hp2_prime, hp2_cnt⟩
    have hne : p1 ≠ p2 := by omega
    have hlt : 1 < a n := by
      unfold a
      exact Finset.«one_lt_card».mpr ⟨p1, hp1_mem, p2, hp2_mem, hne⟩
    omega

end OMA.R_oeis_a239330_R1_H2_R1
