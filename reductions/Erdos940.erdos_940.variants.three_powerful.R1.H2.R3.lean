import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R1

-- Reduction Erdos940.erdos_940.variants.three_powerful.R1.H2.R3 of Step H2 of Erdos Problem 940
-- Credit: @LiJiaHua1024

/-!
# Reduction of Erdos 940 (residue class 7 mod 8) to two 27-scaled ternary quadratic forms

Every sufficiently large integer `n` with `n % 8 = 7` is split according to divisibility by `3`:

* `H1`: if `¬ 3 ∣ n`, then `n = x ^ 2 + y ^ 2 + 27 * z ^ 2` for some `x y z : ℕ`.
* `H2`: if `3 ∣ n`, then `n = x ^ 2 + 8 * y ^ 2 + 27 * z ^ 2` for some `x y z : ℕ`.

Both forms are locally universal on their respective classes (`27 = 3 ^ 3 ≡ 3 (mod 8)` and
`x ^ 2 + 8 * y ^ 2 ≡ x ^ 2 - y ^ 2 (mod 9)` represents every residue mod `9` primitively),
and every summand `x ^ 2`, `y ^ 2`, `8 * y ^ 2`, and `27 * z ^ 2` is `2`-full.
-/

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R1_H2_R3

open Filter

private lemma full_27_mul_sq (z : ℕ) : Nat.Full 2 (27 * z ^ 2) := by
  intro p hp
  have h := Nat.mem_primeFactors.«mp» hp
  rcases h.1.dvd_mul.«mp» h.2.1 with hd | hd
  · have h27 : (27 : ℕ) = 3 ^ 3 := by norm_num
    rw [h27] at hd
    have hp3 : p = 3 := (Nat.«prime_dvd_prime_iff_eq» h.1 Nat.«prime_three»).«mp» (h.1.dvd_of_dvd_pow hd)
    rw [hp3]
    exact dvd_mul_of_dvd_left (by norm_num) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow hd) 2) _

/-- All sufficiently large `n ≡ 7 (mod 8)` not divisible by `3` are represented by
`x ^ 2 + y ^ 2 + 27 * z ^ 2`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 8 = 7 → ¬ 3 ∣ n →
    ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + 27 * z ^ 2

/-- All sufficiently large `n ≡ 7 (mod 8)` divisible by `3` are represented by
`x ^ 2 + 8 * y ^ 2 + 27 * z ^ 2`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 8 = 7 → 3 ∣ n →
    ∃ x y z : ℕ, n = x ^ 2 + 8 * y ^ 2 + 27 * z ^ 2

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_variants_three_powerful_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2 hmod
  by_cases h3 : 3 ∣ n
  · rcases hn2 hmod h3 with ⟨x, y, z, hxyz⟩
    exact ⟨x ^ 2, 8 * y ^ 2, 27 * z ^ 2,
      OMA.R_Erdos940_erdos_940_variants_three_powerful_R1.sq_full x,
      OMA.R_Erdos940_erdos_940_variants_three_powerful_R1.eight_sq_full y,
      full_27_mul_sq z, hxyz⟩
  · rcases hn1 hmod h3 with ⟨x, y, z, hxyz⟩
    exact ⟨x ^ 2, y ^ 2, 27 * z ^ 2,
      OMA.R_Erdos940_erdos_940_variants_three_powerful_R1.sq_full x,
      OMA.R_Erdos940_erdos_940_variants_three_powerful_R1.sq_full y,
      full_27_mul_sq z, hxyz⟩

end OMA.R_Erdos940_erdos_940_variants_three_powerful_R1_H2_R3
