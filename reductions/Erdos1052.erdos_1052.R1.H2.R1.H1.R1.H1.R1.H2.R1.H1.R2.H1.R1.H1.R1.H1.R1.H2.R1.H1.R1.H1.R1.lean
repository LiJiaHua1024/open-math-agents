import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# Splitting binary valuation bounds along the ordinary successor tree by residue mod 3

Every prime vertex t > 3 in the ordinary successor tree of q satisfies t % 3 = 1 (zero ternary
charge, 3 does not divide t + 1) or t % 3 = 2 (positive ternary charge, 3 divides t + 1, bounded
in count by v_3(2n) = 11). Bounding the 2-adic valuation of t + 1 separately on these two
classes (H1 and H2) yields a uniform bound max B1 B2 across the entire tree.
-- Credit: @LiJiaHua1024
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-- Uniform binary valuation bound on zero-charge (t % 3 = 1) vertices in the successor tree. -/
def H1 : Prop :=
  ∃ H : ℕ, ∀ n a S r q : ℕ,
    a = padicValNat 2 n → a.Prime → 1000^6 < a →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 3*S = 2^a+1 →
    (∀ t : ℕ, t.Prime → t ∣ S → t % 3 = 1) →
    (∀ t : ℕ, t.Prime → t ∣ S → t ∣ n ∧ ¬t*t ∣ S ∧ 2*a ∣ t-1) →
    (∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s*t ∣ S) →
    r.Prime → r ∣ S → r % 24 = 19 →
    Squarefree ((r+1)/4) → q.Prime → q ∣ (r+1)/4 →
    ¬q ∣ S → q ∣ n → q+1 ∣ 2*n → q % 3 = 1 → ∀ t : ℕ,
      Relation.ReflTransGen (fun p v : ℕ => v∈(p+1).«primeFactors».filter (3<·)) q t →
      t % 3 = 1 → (t+1).factorization 2 ≤ H

/-- Uniform binary valuation bound on ternary-charge (t % 3 = 2) vertices in the successor tree. -/
def H2 : Prop :=
  ∃ H : ℕ, ∀ n a S r q : ℕ,
    a = padicValNat 2 n → a.Prime → 1000^6 < a →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 3*S = 2^a+1 →
    (∀ t : ℕ, t.Prime → t ∣ S → t % 3 = 1) →
    (∀ t : ℕ, t.Prime → t ∣ S → t ∣ n ∧ ¬t*t ∣ S ∧ 2*a ∣ t-1) →
    (∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s*t ∣ S) →
    r.Prime → r ∣ S → r % 24 = 19 →
    Squarefree ((r+1)/4) → q.Prime → q ∣ (r+1)/4 →
    ¬q ∣ S → q ∣ n → q+1 ∣ 2*n → q % 3 = 1 → ∀ t : ℕ,
      Relation.ReflTransGen (fun p v : ℕ => v∈(p+1).«primeFactors».filter (3<·)) q t →
      t % 3 = 2 → (t+1).factorization 2 ≤ H

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨max B1 B2, fun n a S r q ha hap habig hup hker hn3 h5 hS hS3 hSdiv hS2 hrp hrS hr24 hsq hqp hqd hqnS hqn hq1 hq3 t hrt => ?_⟩
  have ht_props : t.Prime ∧ 3 < t := by
    induction hrt with
    | refl =>
      have hq2 : 2 ≤ q := hqp.two_le
      exact ⟨hqp, by omega⟩
    | tail _ hedge _ =>
      have hm := Finset.mem_filter.«mp» hedge
      exact ⟨Nat.«prime_of_mem_primeFactors» hm.1, hm.2⟩
  have ht_mod : t % 3 = 1 ∨ t % 3 = 2 := by
    have hne0 : t % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ t := Nat.dvd_of_mod_eq_zero h0
      rcases ht_props.1.«eq_one_or_self_of_dvd» 3 hdvd with h31 | h3t
      · omega
      · omega
    omega
  rcases ht_mod with ht1 | ht2
  · exact le_trans (h1 n a S r q ha hap habig hup hker hn3 h5 hS hS3 hSdiv hS2 hrp hrS hr24 hsq hqp hqd hqnS hqn hq1 hq3 t hrt ht1) (le_max_left B1 B2)
  · exact le_trans (h2 n a S r q ha hap habig hup hker hn3 h5 hS hS3 hSdiv hS2 hrp hrS hr24 hsq hqp hqd hqnS hqn hq1 hq3 t hrt ht2) (le_max_right B1 B2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
