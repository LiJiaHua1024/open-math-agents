import OMAReductions.R_mse_2730611_R1

-- Reduction mse-2730611.R1.H2.R2 of Step H2 of A congruence involving Fibonacci polynomials
-- Credit: @LiJiaHua1024

/-!
# Local finite-field CRT reduction and prime-factor-count split for MSE 2730611

Any integer `n ≥ 2` satisfying `∑_{k < n} F_n(k) ≡ -1 (mod n)` must be squarefree, and if even
must equal `2`. For every prime divisor `p ∣ n`, splitting the range `0..n-1` into `n / p`
complete blocks modulo `p` yields the local congruence

  `(n / p : ZMod p) * ∑_{k < p} F_n(k) = -1` in `ZMod p`.

If `n` is composite, it is therefore a product of at least two distinct odd primes, splitting into:
* `H1`: no semiprime `n = p * q` (`p < q` odd primes) satisfies the pair of local congruences at
  `p` and `q`;
* `H2`: no odd squarefree `n` with at least `3` distinct prime factors satisfies the local
  congruence at every prime `p ∣ n`.
-/

namespace OMA.R_mse_2730611_R1_H2_R2

open Polynomial OMA.S_mse_2730611

private theorem fib_sign {R : Type*} [CommRing R] (a : ℤ →+* R) (z : R) (n : ℕ) :
    (fibPoly (2 * n)).eval₂ a (-z) = -(fibPoly (2 * n)).eval₂ a z ∧
    (fibPoly (2 * n + 1)).eval₂ a (-z) = (fibPoly (2 * n + 1)).eval₂ a z := by
  induction n with
  | zero => simp [fibPoly]
  | succ n ih =>
    have hEven : (fibPoly (2 * n + 2)).eval₂ a (-z) = -(fibPoly (2 * n + 2)).eval₂ a z := by
      rw [fibPoly]
      simp only [eval₂_add, eval₂_mul, eval₂_X, ih.1, ih.2]
      ring
    have hOdd : (fibPoly ((2 * n + 1) + 2)).eval₂ a (-z) = (fibPoly ((2 * n + 1) + 2)).eval₂ a z := by
      rw [fibPoly, fibPoly]
      simp only [eval₂_add, eval₂_mul, eval₂_X, ih.1, ih.2]
      ring
    exact ⟨by simpa only [show 2 * (n + 1) = 2 * n + 2 by omega] using hEven,
      by simpa only [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega] using hOdd⟩

private theorem sum_blocks (d k : ℕ) (f : ZMod d → ZMod d) :
    (∑ i ∈ Finset.range (d * k), f i) = (k : ZMod d) * ∑ i ∈ Finset.range d, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.«mul_succ», Finset.«sum_range_add», ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.«sum_congr» rfl
    intro i _
    simp

private theorem sum_cancels (d : ℕ) (f : ZMod d → ZMod d)
    (hf : ∀ z, f (-z) = -f z) :
    (2 : ZMod d) * ∑ i ∈ Finset.range d, f i = 0 := by
  cases d with
  | zero => simp
  | succ d =>
    have hshift :
        (∑ i ∈ Finset.range (d + 1), f i) = ∑ i ∈ Finset.range (d + 1), f ((i : ZMod (d + 1)) + 1) := by
      have hh := Finset.«sum_range_succ» (fun i : ℕ => f i) (d + 1)
      rw [Finset.«sum_range_succ'»] at hh
      simpa [add_comm] using hh.symm
    have hrev : (∑ i ∈ Finset.range (d + 1), f ((i : ZMod (d + 1)) + 1)) =
        -(∑ i ∈ Finset.range (d + 1), f i) := by
      rw [← Finset.«sum_range_reflect» (fun i : ℕ => f ((i : ZMod (d + 1)) + 1)), ← Finset.«sum_neg_distrib»]
      apply Finset.«sum_congr» rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← hf]
      congr 1
      have ht : (d + 1 - 1 - i) + 1 + i = d + 1 := by omega
      rw [← add_eq_zero_iff_eq_neg]
      have hz := congrArg (fun j : ℕ => (j : ZMod (d + 1))) ht
      simpa [Nat.cast_add] using hz
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr (hshift.trans hrev)

private theorem cast_sum_poly (d n : ℕ) (P : ℤ[X]) :
    ((∑ i ∈ Finset.range n, P.eval (i : ℤ) : ℤ) : ZMod d) =
      ∑ i ∈ Finset.range n, P.eval₂ (Int.castRingHom (ZMod d)) (i : ZMod d) := by
  rw [Int.cast_sum]
  apply Finset.«sum_congr» rfl
  intro i _
  simpa using (eval₂_at_apply (p := P) (Int.castRingHom (ZMod d)) (i : ℤ)).symm

private theorem congruence_cast {d n : ℕ} (hdiv : d ∣ n)
    (h : Int.ModEq (n : ℤ) (∑ i ∈ Finset.range n, (fibPoly n).eval (i : ℤ)) (-1)) :
    (∑ i ∈ Finset.range n, (fibPoly n).eval₂ (Int.castRingHom (ZMod d)) (i : ZMod d)) = -1 := by
  rw [← cast_sum_poly]
  have hm : Int.ModEq (d : ℤ) _ (-1) := h.«of_dvd» (by exact_mod_cast hdiv)
  have hcast := (ZMod.«intCast_eq_intCast_iff» _ _ d).mpr hm
  simp only [Int.cast_neg, Int.cast_one] at hcast
  exact hcast

private theorem local_congruence {n p : ℕ} (hdiv : p ∣ n)
    (h : Int.ModEq (n : ℤ) (∑ i ∈ Finset.range n, (fibPoly n).eval (i : ℤ)) (-1)) :
    ((n / p : ℕ) : ZMod p) *
      ∑ k ∈ Finset.range p, (fibPoly n).eval₂ (Int.castRingHom (ZMod p)) (k : ZMod p) = -1 := by
  have he := congruence_cast hdiv h
  nth_rw 1 [show n = p * (n / p) from (Nat.«mul_div_cancel'» hdiv).symm] at he
  rw [sum_blocks p (n / p) (fun z => (fibPoly n).eval₂ (Int.castRingHom (ZMod p)) z)] at he
  exact he

private theorem force_squarefree (n : ℕ)
    (h : Int.ModEq (n : ℤ) (∑ i ∈ Finset.range n, (fibPoly n).eval (i : ℤ)) (-1)) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  obtain ⟨k, hk⟩ := hsq
  have hpdiv : p ∣ n := ⟨p * k, by rw [hk]; ring⟩
  have he := congruence_cast hpdiv h
  nth_rw 1 [show n = p * (p * k) by rw [hk]; ring] at he
  rw [sum_blocks p (p * k) (fun z => (fibPoly n).eval₂ (Int.castRingHom _) z)] at he
  have hp0 : (p : ZMod p) = 0 := ZMod.«natCast_self» p
  have : Fact p.Prime := ⟨hp⟩
  have hz : (0 : ZMod p) = -1 := by simpa [Nat.cast_mul, hp0] using he
  exact (show (0 : ZMod p) ≠ 1 from zero_ne_one) (by simpa using congrArg Neg.«neg» hz)

private theorem force_two (d : ℕ)
    (h : Int.ModEq ((2 * d : ℕ) : ℤ)
      (∑ i ∈ Finset.range (2 * d), (fibPoly (2 * d)).eval (i : ℤ)) (-1)) :
    d ∣ 1 := by
  have he := congruence_cast (dvd_mul_left d 2) h
  nth_rw 1 [mul_comm 2 d] at he
  rw [sum_blocks d 2 (fun z => (fibPoly (2 * d)).eval₂ (Int.castRingHom _) z)] at he
  have hz := sum_cancels d (fun z => (fibPoly (2 * d)).eval₂ (Int.castRingHom _) z)
    (fun z => (fib_sign (Int.castRingHom (ZMod d)) z d).1)
  norm_num only [Nat.cast_ofNat] at he
  rw [hz] at he
  have h1 : (1 : ZMod d) = 0 := by
    have hneg := congrArg Neg.«neg» he
    simp at hneg
    exact hneg.symm
  exact (ZMod.«natCast_eq_zero_iff» 1 d).«mp» (by simpa using h1)

private theorem sqfree_eq_prod_primeFactors {n : ℕ} (hsq : Squarefree n) :
    n = ∏ p ∈ n.«primeFactors», p := by
  exact (Nat.«prod_primeFactors_of_squarefree» hsq).symm

/-- No product `p * q` of two distinct odd primes satisfies the local congruences at `p` and `q`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q →
    ((q : ZMod p) * ∑ k ∈ Finset.range p,
        (fibPoly (p * q)).eval₂ (Int.castRingHom (ZMod p)) (k : ZMod p) = -1) →
    ((p : ZMod q) * ∑ k ∈ Finset.range q,
        (fibPoly (p * q)).eval₂ (Int.castRingHom (ZMod q)) (k : ZMod q) = -1) →
    False

/-- No odd squarefree integer with at least `3` distinct prime factors satisfies the local
congruence at every prime divisor `p ∣ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 3 ≤ n.«primeFactors».card →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((n / p : ℕ) : ZMod p) * ∑ k ∈ Finset.range p,
        (fibPoly n).eval₂ (Int.castRingHom (ZMod p)) (k : ZMod p) = -1) →
    False

theorem main : H1 → H2 → OMA.R_mse_2730611_R1.H2 := by
  intro h1 h2 n hn h
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨d, hd⟩ := he
    rw [← two_mul] at hd
    subst n
    have hd1 := Nat.dvd_one.«mp» (force_two d h)
    simpa [hd1] using Nat.«prime_two»
  · by_contra hnp
    have hsq : Squarefree n := force_squarefree n h
    have hloc : ∀ p : ℕ, p.Prime → p ∣ n →
        ((n / p : ℕ) : ZMod p) * ∑ k ∈ Finset.range p,
          (fibPoly n).eval₂ (Int.castRingHom (ZMod p)) (k : ZMod p) = -1 :=
      fun p _ hdiv => local_congruence hdiv h
    have hprod : n = ∏ p ∈ n.«primeFactors», p := sqfree_eq_prod_primeFactors hsq
    have hcard_ge : 2 ≤ n.«primeFactors».card := by
      by_contra hlt
      have hlt' : n.«primeFactors».card < 2 := Nat.«lt_of_not_le» hlt
      interval_cases hc : n.«primeFactors».card
      · have hempty : n.«primeFactors» = ∅ := Finset.card_eq_zero.«mp» hc
        rw [hempty, Finset.«prod_empty»] at hprod
        omega
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.«mp» hc
        have hpmem : p ∈ n.«primeFactors» := by rw [hp]; exact Finset.mem_singleton_self p
        have hp_prime : p.Prime := (Nat.mem_primeFactors.«mp» hpmem).1
        rw [hp, Finset.«prod_singleton»] at hprod
        rw [hprod] at hnp
        exact hnp hp_prime
    by_cases hcard2 : n.«primeFactors».card = 2
    · obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.«mp» hcard2
      have hamem : a ∈ n.«primeFactors» := by rw [hset]; simp
      have hbmem : b ∈ n.«primeFactors» := by rw [hset]; simp
      have ha_prime : a.Prime := (Nat.mem_primeFactors.«mp» hamem).1
      have hb_prime : b.Prime := (Nat.mem_primeFactors.«mp» hbmem).1
      have ha_dvd : a ∣ n := (Nat.mem_primeFactors.«mp» hamem).2.1
      have hb_dvd : b ∣ n := (Nat.mem_primeFactors.«mp» hbmem).2.1
      have ha_odd : Odd a := ho.«of_dvd_nat» ha_dvd
      have hb_odd : Odd b := ho.«of_dvd_nat» hb_dvd
      have hnab : n = a * b := by
        rw [hprod, hset, Finset.«prod_pair» hab]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hloc_a := hloc a ha_prime ha_dvd
        have hloc_b := hloc b hb_prime hb_dvd
        rw [hnab, Nat.«mul_div_cancel_left» b ha_prime.pos] at hloc_a
        rw [hnab, Nat.«mul_div_cancel» a hb_prime.pos] at hloc_b
        exact h1 a b ha_prime hb_prime ha_odd hb_odd hlt hloc_a hloc_b
      · have hnba : n = b * a := by rw [hnab, mul_comm]
        have hloc_b := hloc b hb_prime hb_dvd
        have hloc_a := hloc a ha_prime ha_dvd
        rw [hnba, Nat.«mul_div_cancel_left» a hb_prime.pos] at hloc_b
        rw [hnba, Nat.«mul_div_cancel» b ha_prime.pos] at hloc_a
        exact h1 b a hb_prime ha_prime hb_odd ha_odd hgt hloc_b hloc_a
    · have hcard3 : 3 ≤ n.«primeFactors».card := by omega
      exact h2 n hsq ho hcard3 hloc

end OMA.R_mse_2730611_R1_H2_R2
