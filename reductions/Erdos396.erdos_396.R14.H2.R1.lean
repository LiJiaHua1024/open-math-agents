import OMAReductions.R_Erdos396_erdos_396_R14
import Mathlib

-- Reduction Erdos396.erdos_396.R14.H2.R1 of step Erdos396.erdos_396.R14.H2
-- Credit: @LiJiaHua1024

/-!
Splits the cofactor central-binomial divisibility core along the quadratic
threshold `p ^ 2` versus `n - i`:
- `H1`: for every prime `p` dividing `m < p ^ 2` with `p ≤ 2 * (m / p)`,
  single-digit Lucas carry forces `p ∣ Nat.centralBinom (m / p)`;
- `H2`: dense progression witness `G ⊆ Finset.«range» T` where every prime
  `p > B` dividing `n - i` (`i ≤ k`) either lies in the upper-half Lucas band
  `n - i < p ^ 2 ∧ p ≤ 2 * ((n - i) / p)` or satisfies `p ^ 2 ≤ n - i` and
  `p ∣ Nat.centralBinom ((n - i) / p)`.
-/

namespace OMA.R_Erdos396_erdos_396_R14_H2_R1

open Finset
open scoped BigOperators

/-- Single-digit Lucas divisibility: if `p` is prime, `p ∣ m`, `m < p ^ 2`, and
`p ≤ 2 * (m / p)`, then `p ∣ Nat.centralBinom (m / p)`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.«Prime» → p ∣ m → m < p ^ 2 → p ≤ 2 * (m / p) →
    p ∣ Nat.centralBinom (m / p)

/-- Quadratic-threshold cofactor split on the extended primorial-power progression:
large primes `p > √(n - i)` land in the Lucas band `p ≤ 2 * ((n - i) / p)` while
medium primes `B < p ≤ √(n - i)` satisfy `p ∣ Nat.centralBinom ((n - i) / p)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.«Prime», q ^ (k + 1)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.«range» T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.«Prime» → B < p →
        let n := M * (t + 1) - 1
        ∀ i : ℕ, i ≤ k → p ∣ n - i →
          (n - i < p ^ 2 ∧ p ≤ 2 * ((n - i) / p)) ∨
          (p ^ 2 ≤ n - i ∧ p ∣ Nat.centralBinom ((n - i) / p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R14.H2 := by
  dsimp only [H1, H2, OMA.R_Erdos396_erdos_396_R14.H2]
  intro h1 h2 k
  obtain ⟨B, hB, hrest⟩ := h2 k
  dsimp only at hrest
  obtain ⟨T, G, hGT, hcard, hG⟩ := hrest
  refine ⟨B, hB, ?_⟩
  dsimp only
  refine ⟨T, G, hGT, hcard, ?_⟩
  intro t ht p hp hBp
  dsimp only
  intro i hik hpdvd
  have hG' := hG t ht p hp hBp
  dsimp only at hG'
  rcases hG' i hik hpdvd with ⟨hlt, h2q⟩ | ⟨_, hdvd⟩
  · exact h1 p _ hp hpdvd hlt h2q
  · exact hdvd

end OMA.R_Erdos396_erdos_396_R14_H2_R1
