import OMAReductions.R_Erdos1107_erdos_1107_R1

-- Credit: @LiJiaHua1024

/-!
# Reduction Erdos1107 erdos_1107 R1 H2 R1

Multiplicative `p^r`-adic descent for `r`-powerful representations (`r ≥ 3`).
Since `Nat.Full r` is closed under multiplication and contains `(2 ^ r) ^ a` and `(3 ^ r) ^ b`,
`Erdos1107.SumOfRPowerful r` is closed under multiplication by any `r`-full number.
For any `n ≥ N₁ * N₂` (with `N₁, N₂ ≥ 1` the thresholds of `H1` and `H2`), factoring out the
maximal powers `(2 ^ r) ^ a` and `(3 ^ r) ^ b` dividing `n` writes
`n = (2 ^ r) ^ a * n₁ = (3 ^ r) ^ b * n₂` with `¬ (2 ^ r ∣ n₁)` and `¬ (3 ^ r ∣ n₂)`.
Coprimality of `(2 ^ r) ^ a` and `(3 ^ r) ^ b` gives `n₁ * n₂ ≥ n ≥ N₁ * N₂`, so either
`n₁ ≥ N₁` or `n₂ ≥ N₂`, and scaling back yields `Erdos1107.SumOfRPowerful r n`.
-/

namespace OMA.R_Erdos1107_erdos_1107_R1_H2_R1

open Filter

/-- Every sufficiently large integer not divisible by `2 ^ r` is a sum of at most `r + 1`
many `r`-full numbers (for `r ≥ 3`). -/
def H1 : Prop :=
  ∀ r ≥ 3, ∀ᶠ n in atTop, ¬ (2 ^ r ∣ n) → Erdos1107.SumOfRPowerful r n

/-- Every sufficiently large integer not divisible by `3 ^ r` is a sum of at most `r + 1`
many `r`-full numbers (for `r ≥ 3`). -/
def H2 : Prop :=
  ∀ r ≥ 3, ∀ᶠ n in atTop, ¬ (3 ^ r ∣ n) → Erdos1107.SumOfRPowerful r n

lemma full_mul {r a b : ℕ} (ha : Nat.Full r a) (hb : Nat.Full r b) :
    Nat.Full r (a * b) := by
  by_cases ha0 : a = 0
  · subst ha0
    simpa using Nat.Full.«zero_right» r
  by_cases hb0 : b = 0
  · subst hb0
    simpa using Nat.Full.«zero_right» r
  intro p hp
  rw [Nat.«primeFactors_mul» ha0 hb0, Finset.mem_union] at hp
  rcases hp with hpa | hpb
  · exact dvd_mul_of_dvd_left (ha p hpa) b
  · exact dvd_mul_of_dvd_right (hb p hpb) a

lemma full_pow_self (r b : ℕ) : Nat.Full r (b ^ r) := by
  by_cases hb0 : b = 0
  · subst hb0
    by_cases hr0 : r = 0
    · subst hr0
      simpa using Nat.Full.«one_right» 0
    · rw [zero_pow hr0]
      exact Nat.Full.«zero_right» r
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  have hp_dvd_b : p ∣ b := hp.1.dvd_of_dvd_pow hp.2.1
  exact pow_dvd_pow_of_dvd hp_dvd_b r

lemma full_pow_mul (r b a : ℕ) : Nat.Full r ((b ^ r) ^ a) := by
  induction a with
  | zero =>
    simpa using Nat.Full.«one_right» r
  | succ k ih =>
    rw [pow_succ]
    exact full_mul ih (full_pow_self r b)

lemma sumOfRPowerful_mul {r d n : ℕ} (hd : Nat.Full r d)
    (hn : Erdos1107.SumOfRPowerful r n) : Erdos1107.SumOfRPowerful r (d * n) := by
  rcases hn with ⟨s, hlen, hfull, hsum⟩
  refine ⟨s.«map» (d * ·), ?_, ?_, ?_⟩
  · simpa using hlen
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact full_mul hd (hfull y hy)
  · rw [← hsum]
    clear hlen hfull hsum
    induction s with
    | nil => simp
    | cons a t ih =>
      simp [List.«sum_cons», mul_add, ih]

lemma factor_out_pow {d : ℕ} (hd : 2 ≤ d) :
    ∀ n : ℕ, 0 < n → ∃ a m : ℕ, n = d ^ a * m ∧ ¬ (d ∣ m) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hdiv : d ∣ n
    · rcases hdiv with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this
        omega
      have hq_lt : q < n := by
        have : 2 * q ≤ d * q := Nat.«mul_le_mul_right» q hd
        omega
      rcases ih q hq_lt hq_pos with ⟨a, m, hqm, hndiv⟩
      refine ⟨a + 1, m, ?_, hndiv⟩
      rw [hq, hqm, pow_succ']
      ring
    · exact ⟨0, n, by simp, hdiv⟩

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_R1.H2 := by
  intro h1 h2 r hr
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.«mp» (h1 r hr)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.«mp» (h2 r hr)
  rw [eventually_atTop]
  refine ⟨max 1 (N₁ * N₂), fun n hn => ?_⟩
  have hn_pos : 0 < n := by
    have : 1 ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hn_prod : N₁ * N₂ ≤ n := le_trans (le_max_right _ _) hn
  have h2r : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.«pow_le_pow_right» (by decide) (by omega)
    simpa using this
  have h3r : 2 ≤ 3 ^ r := by
    have : 3 ^ 1 ≤ 3 ^ r := Nat.«pow_le_pow_right» (by decide) (by omega)
    omega
  rcases factor_out_pow h2r n hn_pos with ⟨a, n₁, hn₁_eq, hndiv₁⟩
  rcases factor_out_pow h3r n hn_pos with ⟨b, n₂, hn₂_eq, hndiv₂⟩
  have hcop : Nat.Coprime ((2 ^ r) ^ a) ((3 ^ r) ^ b) :=
    ((Nat.coprime_two_left.mpr (by decide : Odd 3)).«pow» r r).«pow» a b
  have hdvd1 : (2 ^ r) ^ a ∣ n := ⟨n₁, hn₁_eq⟩
  have hdvd2 : (3 ^ r) ^ b ∣ n := ⟨n₂, hn₂_eq⟩
  have hdvd12 : (2 ^ r) ^ a * (3 ^ r) ^ b ∣ n := hcop.«mul_dvd_of_dvd_of_dvd» hdvd1 hdvd2
  rcases hdvd12 with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    simp at hm
    omega
  have hprod_eq : n₁ * n₂ = n * m := by
    have h2pos : 0 < (2 ^ r) ^ a := pow_pos (pow_pos (by decide) r) a
    have h3pos : 0 < (3 ^ r) ^ b := pow_pos (pow_pos (by decide) r) b
    have h12pos : 0 < (2 ^ r) ^ a * (3 ^ r) ^ b := Nat.«mul_pos» h2pos h3pos
    apply Nat.«eq_of_mul_eq_mul_left» h12pos
    calc ((2 ^ r) ^ a * (3 ^ r) ^ b) * (n₁ * n₂)
        = ((2 ^ r) ^ a * n₁) * ((3 ^ r) ^ b * n₂) := by ring
      _ = n * n := by rw [← hn₁_eq, ← hn₂_eq]
      _ = ((2 ^ r) ^ a * (3 ^ r) ^ b * m) * n := by rw [← hm]
      _ = ((2 ^ r) ^ a * (3 ^ r) ^ b) * (n * m) := by ring
  have hprod_ge : N₁ * N₂ ≤ n₁ * n₂ := by
    calc N₁ * N₂ ≤ n := hn_prod
      _ = n * 1 := (Nat.«mul_one» n).symm
      _ ≤ n * m := Nat.«mul_le_mul_left» n hm_pos
      _ = n₁ * n₂ := hprod_eq.symm
  have hor : N₁ ≤ n₁ ∨ N₂ ≤ n₂ := by
    by_contra hnot
    push Not at hnot
    have hlt : n₁ * n₂ < N₁ * N₂ := Nat.«mul_lt_mul_of_lt_of_lt» hnot.1 hnot.2
    omega
  rcases hor with hge1 | hge2
  · rw [hn₁_eq]
    exact sumOfRPowerful_mul (full_pow_mul r 2 a) (hN₁ n₁ hge1 hndiv₁)
  · rw [hn₂_eq]
    exact sumOfRPowerful_mul (full_pow_mul r 3 b) (hN₂ n₂ hge2 hndiv₂)

end OMA.R_Erdos1107_erdos_1107_R1_H2_R1
