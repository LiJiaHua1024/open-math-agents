import OMAReductions.R_Erdos470_erdos_470_parts_i_R1
import Mathlib

-- Reduction for Erdos470 R1 H2 (R2)
-- Credit: @LiJiaHua1024

/-!
# Hyperbolic quotient and mod-3 reduction for Erdős 470(i) R1 H2

For odd `t > 1` and `s = 2 * t ^ 2 - 1`, any `0 < u < s` with `s ^ 2 % u ≠ 0`
automatically satisfies `u < s ^ 2 / u`, `u * (s ^ 2 / u) < s ^ 2`, and
`s ^ 2 < u * (s ^ 2 / u + 1)`, eliminating the second witness `v`.
We split the resulting single-witness prime-pair problem by divisibility by 3:
* `H1`: `3 ∣ t` (where `s ≡ 17 (mod 48)`),
* `H2`: `¬ (3 ∣ t)` (where `s ≡ 1 (mod 48)`).
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R1_H2_R2

/-- Single-witness hyperbolic prime-pair existence for odd `t > 1` divisible by 3. -/
def H1 : Prop :=
  ∀ t : ℕ, 1 < t → Odd t → 3 ∣ t →
    let s := 2 * t ^ 2 - 1
    ∃ u : ℕ, 0 < u ∧ u < s ∧ s ^ 2 % u ≠ 0 ∧ (s + u).Prime ∧ (s + s ^ 2 / u).Prime

/-- Single-witness hyperbolic prime-pair existence for odd `t > 1` coprime to 3. -/
def H2 : Prop :=
  ∀ t : ℕ, 1 < t → Odd t → ¬ (3 ∣ t) →
    let s := 2 * t ^ 2 - 1
    ∃ u : ℕ, 0 < u ∧ u < s ∧ s ^ 2 % u ≠ 0 ∧ (s + u).Prime ∧ (s + s ^ 2 / u).Prime

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R1.H2 := by
  intro h1 h2 t ht hodd
  dsimp only
  have hu_ex :
      ∃ u : ℕ, 0 < u ∧ u < 2 * t ^ 2 - 1 ∧ (2 * t ^ 2 - 1) ^ 2 % u ≠ 0 ∧
        (2 * t ^ 2 - 1 + u).Prime ∧ (2 * t ^ 2 - 1 + (2 * t ^ 2 - 1) ^ 2 / u).Prime := by
    by_cases h3 : 3 ∣ t
    · exact h1 t ht hodd h3
    · exact h2 t ht hodd h3
  obtain ⟨u, hu0, hus, hmod, hp, hq⟩ := hu_ex
  set s : ℕ := 2 * t ^ 2 - 1
  set v : ℕ := s ^ 2 / u
  have hdm : u * v + s ^ 2 % u = s ^ 2 := Nat.div_add_mod (s ^ 2) u
  have hrm : s ^ 2 % u < u := Nat.«mod_lt» (s ^ 2) hu0
  have hlo : u * v < s ^ 2 := by omega
  have hmul : u * (v + 1) = u * v + u := by ring
  have hhi : s ^ 2 < u * (v + 1) := by omega
  have huv : u < v := by
    by_contra hle
    have hvu : v ≤ u := by omega
    have h1' : u * (v + 1) ≤ u * (u + 1) := Nat.mul_le_mul_left u (by omega)
    have h2' : u * (u + 1) ≤ u * s := Nat.mul_le_mul_left u hus
    have h3' : u * s < s * s := Nat.mul_lt_mul_of_pos_right hus (by omega)
    have h4' : s ^ 2 = s * s := by ring
    omega
  exact ⟨u, v, hu0, huv, hp, hq, hlo, hhi⟩

end OMA.R_Erdos470_erdos_470_parts_i_R1_H2_R2
