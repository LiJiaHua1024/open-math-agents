import OMAStatements.S_mo_101362

-- Problem: Possible dual distances of odd-length 8-divisible binary linear codes (mo-101362)
-- Credit: @LiJiaHua1024

namespace Mo101362Proof

open OMA.S_mo_101362

abbrev Cube (m : ℕ) := Fin m → Bool
abbrev Space (m : ℕ) := Cube m → ZMod 2

def bit (z : ZMod 2) : ℕ := if z ≠ 0 then 1 else 0

lemma bit_zero : bit 0 = 0 := rfl

lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z; decide

lemma zmod2_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

lemma bit_add_mul (a b : ZMod 2) : bit (a + b) + 2 * bit (a * b) = bit a + bit b := by
  revert a b; decide

lemma zmod2_mul_decomp (a b c e : ZMod 2) :
    a * c + b * e = a * (c + e) + (a + b) * c + (a + b) * (c + e) := by
  revert a b c e; decide

lemma weight_eq_sum_bit {n : ℕ} (w : Word n) : weight w = ∑ i : Fin n, bit (w i) := by
  unfold weight bit
  rw [Finset.card_filter]

lemma weight_pos_of_ne_zero {n : ℕ} {w : Word n} (hw : w ≠ 0) : 0 < weight w := by
  have ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    exact hw (funext fun j => Decidable.«byContradiction» fun hj => h ⟨j, hj⟩)
  rw [weight_eq_sum_bit]
  have h1 : 1 ≤ bit (w i) := by simp [bit, hi]
  have h2 : bit (w i) ≤ ∑ j : Fin n, bit (w j) :=
    Finset.single_le_sum (f := fun j => bit (w j)) (fun _ _ => Nat.«zero_le» _) (Finset.mem_univ i)
  omega

lemma weight_add_le {n : ℕ} (u v : Word n) : weight (u + v) ≤ weight u + weight v := by
  have h : weight (u + v) + 2 * weight (u * v) = weight u + weight v := by
    simp only [weight_eq_sum_bit, Pi.add_apply, Pi.mul_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => bit_add_mul (u i) (v i)
  omega

def wt {m : ℕ} (f : Space m) : ℕ := ∑ x : Cube m, bit (f x)

def dot {m : ℕ} (f g : Space m) : ZMod 2 := ∑ x : Cube m, f x * g x

lemma wt_zero (m : ℕ) : wt (0 : Space m) = 0 := by
  simp [wt, bit_zero]

lemma wt_pos_of_ne_zero {m : ℕ} {f : Space m} (hf : f ≠ 0) : 0 < wt f := by
  have ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra h
    exact hf (funext fun y => Decidable.«byContradiction» fun hy => h ⟨y, hy⟩)
  have h1 : 1 ≤ bit (f x) := by simp [bit, hx]
  have h2 : bit (f x) ≤ ∑ y : Cube m, bit (f y) :=
    Finset.single_le_sum (f := fun y => bit (f y)) (fun _ _ => Nat.«zero_le» _) (Finset.mem_univ x)
  exact Nat.«lt_of_lt_of_le» Nat.«zero_lt_one» (le_trans h1 h2)

lemma wt_add_mul {m : ℕ} (u v : Space m) : wt (u + v) + 2 * wt (u * v) = wt u + wt v := by
  unfold wt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => bit_add_mul (u x) (v x)

lemma wt_add_le {m : ℕ} (u v : Space m) : wt (u + v) ≤ wt u + wt v := by
  have h := wt_add_mul u v
  omega

def leftF {m : ℕ} (f : Space (m + 1)) : Space m := fun y => f (Fin.cons false y)
def rightF {m : ℕ} (f : Space (m + 1)) : Space m := fun y => f (Fin.cons true y)
def pairF {m : ℕ} (u v : Space m) : Space (m + 1) := fun x => cond (x 0) (v (Fin.tail x)) (u (Fin.tail x))

@[simp] lemma leftF_pairF {m : ℕ} (u v : Space m) : leftF (pairF u v) = u := by
  ext y; simp [leftF, pairF]

@[simp] lemma rightF_pairF {m : ℕ} (u v : Space m) : rightF (pairF u v) = v := by
  ext y; simp [rightF, pairF]

@[simp] lemma leftF_add {m : ℕ} (f g : Space (m + 1)) : leftF (f + g) = leftF f + leftF g := rfl
@[simp] lemma rightF_add {m : ℕ} (f g : Space (m + 1)) : rightF (f + g) = rightF f + rightF g := rfl
@[simp] lemma leftF_zero (m : ℕ) : leftF (0 : Space (m + 1)) = 0 := rfl
@[simp] lemma rightF_zero (m : ℕ) : rightF (0 : Space (m + 1)) = 0 := rfl
@[simp] lemma leftF_smul {m : ℕ} (a : ZMod 2) (f : Space (m + 1)) : leftF (a • f) = a • leftF f := rfl
@[simp] lemma rightF_smul {m : ℕ} (a : ZMod 2) (f : Space (m + 1)) : rightF (a • f) = a • rightF f := rfl

def cubeEquiv (m : ℕ) : Bool × Cube m ≃ Cube (m + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := by simp

lemma wt_succ {m : ℕ} (f : Space (m + 1)) : wt f = wt (leftF f) + wt (rightF f) := by
  unfold wt
  rw [← Equiv.sum_comp (cubeEquiv m)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [cubeEquiv, leftF, rightF, add_comm]

lemma dot_succ {m : ℕ} (f g : Space (m + 1)) :
    dot f g = dot (leftF f) (leftF g) + dot (rightF f) (rightF g) := by
  unfold dot
  rw [← Equiv.sum_comp (cubeEquiv m)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [cubeEquiv, leftF, rightF, add_comm]

lemma dot_add_left {m : ℕ} (f₁ f₂ g : Space m) : dot (f₁ + f₂) g = dot f₁ g + dot f₂ g := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

def RM : ℕ → (m : ℕ) → Submodule (ZMod 2) (Space m)
  | 0, _ =>
    { carrier := {f | f = 0}
      add_mem' := by intro a b ha hb; subst ha hb; simp
      zero_mem' := rfl
      smul_mem' := by intro c a ha; subst ha; simp }
  | _ + 1, 0 =>
    { carrier := Set.univ
      add_mem' := fun _ _ => trivial
      zero_mem' := trivial
      smul_mem' := fun _ _ _ => trivial }
  | d + 1, m + 1 =>
    { carrier := {f | leftF f ∈ RM (d + 1) m ∧ leftF f + rightF f ∈ RM d m}
      add_mem' := by
        intro f g hf hg
        refine ⟨(RM (d + 1) m).add_mem hf.1 hg.1, ?_⟩
        have heq : leftF (f + g) + rightF (f + g) = (leftF f + rightF f) + (leftF g + rightF g) := by
          ext y; simp only [leftF_add, rightF_add, Pi.add_apply]; ring
        rw [heq]
        exact (RM d m).add_mem hf.2 hg.2
      zero_mem' := ⟨(RM (d + 1) m).zero_mem, by simp⟩
      smul_mem' := by
        intro a f hf
        refine ⟨(RM (d + 1) m).smul_mem a hf.1, ?_⟩
        have heq : leftF (a • f) + rightF (a • f) = a • (leftF f + rightF f) := by
          ext y; simp only [leftF_smul, rightF_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
        rw [heq]
        exact (RM d m).smul_mem a hf.2 }

lemma mem_rm_zero {m : ℕ} {f : Space m} (h : f ∈ RM 0 m) : f = 0 := by unfold RM at h; exact h

lemma mem_rm_zero_cube {d : ℕ} (f : Space 0) : f ∈ RM (d + 1) 0 := trivial

lemma rm_mono : ∀ {m d₁ d₂ : ℕ}, d₁ ≤ d₂ → RM d₁ m ≤ RM d₂ m
  | m, 0, d₂, _ => by intro f hf; rw [mem_rm_zero hf]; exact (RM d₂ m).zero_mem
  | 0, d₁ + 1, d₂, h => by
    obtain ⟨k, rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    intro f _; exact trivial
  | m + 1, d₁ + 1, d₂, h => by
    obtain ⟨d₂', rfl⟩ : ∃ k, d₂ = k + 1 := ⟨d₂ - 1, by omega⟩
    have hd : d₁ ≤ d₂' := by omega
    intro f hf
    exact ⟨rm_mono (by omega) hf.1, rm_mono hd hf.2⟩

lemma mem_rm_top : ∀ (m : ℕ) (f : Space m), f ∈ RM (m + 1) m
  | 0, _ => trivial
  | m + 1, f => ⟨rm_mono (by omega) (mem_rm_top m (leftF f)), mem_rm_top m (leftF f + rightF f)⟩

lemma const_one_mem_rm : ∀ m : ℕ, (fun _ : Cube m => (1 : ZMod 2)) ∈ RM 1 m
  | 0 => trivial
  | m + 1 => by
    refine ⟨const_one_mem_rm m, ?_⟩
    have hz : leftF (fun _ : Cube (m + 1) => (1 : ZMod 2)) + rightF (fun _ => 1) = 0 := by
      ext y; change (1 : ZMod 2) + 1 = 0; decide
    rw [hz]
    exact (RM 0 m).zero_mem

lemma rm_mul : ∀ m d₁ d₂ : ℕ, ∀ f g : Space m,
    f ∈ RM d₁ m → g ∈ RM d₂ m → f * g ∈ RM (d₁ + d₂ - 1) m
  | m, 0, d₂, f, g, hf, _ => by rw [mem_rm_zero hf]; simp
  | m, d₁ + 1, 0, f, g, _, hg => by rw [mem_rm_zero hg]; simp
  | 0, d₁ + 1, d₂ + 1, f, g, _, _ => by
    have heq : d₁ + 1 + (d₂ + 1) - 1 = (d₁ + d₂) + 1 := by omega
    rw [heq]; trivial
  | m + 1, d₁ + 1, d₂ + 1, f, g, hf, hg => by
    have heq : d₁ + 1 + (d₂ + 1) - 1 = (d₁ + d₂) + 1 := by omega
    rw [heq]
    refine ⟨?_, ?_⟩
    · have h1 := rm_mul m (d₁ + 1) (d₂ + 1) (leftF f) (leftF g) hf.1 hg.1
      have heq2 : d₁ + 1 + (d₂ + 1) - 1 = d₁ + d₂ + 1 := by omega
      rw [heq2] at h1
      exact h1
    · set u := leftF f
      set u' := leftF f + rightF f
      set v := leftF g
      set v' := leftF g + rightF g
      have hdecomp : leftF (f * g) + rightF (f * g) = u * v' + u' * v + u' * v' := by
        ext y
        exact zmod2_mul_decomp (f (Fin.cons false y)) (f (Fin.cons true y))
          (g (Fin.cons false y)) (g (Fin.cons true y))
      rw [hdecomp]
      have m1 : u * v' ∈ RM (d₁ + d₂) m := rm_mono (by omega) (rm_mul m (d₁ + 1) d₂ u v' hf.1 hg.2)
      have m2 : u' * v ∈ RM (d₁ + d₂) m := rm_mono (by omega) (rm_mul m d₁ (d₂ + 1) u' v hf.2 hg.1)
      have m3 : u' * v' ∈ RM (d₁ + d₂) m := rm_mono (by omega) (rm_mul m d₁ d₂ u' v' hf.2 hg.2)
      exact (RM (d₁ + d₂) m).add_mem ((RM (d₁ + d₂) m).add_mem m1 m2) m3

lemma wt_plotkin {m : ℕ} (f : Space (m + 1)) :
    wt f + 2 * wt (leftF f * (leftF f + rightF f)) = 2 * wt (leftF f) + wt (leftF f + rightF f) := by
  have hr : rightF f = leftF f + (leftF f + rightF f) := by
    ext y; simp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
  have hs := wt_succ f
  have hm := wt_add_mul (leftF f) (leftF f + rightF f)
  rw [← hr] at hm
  omega

lemma wt_dvd_two : ∀ m d : ℕ, ∀ f : Space m, d ≤ m → f ∈ RM d m → 2 ∣ wt f
  | _, 0, f, _, hf => by rw [mem_rm_zero hf, wt_zero]; exact dvd_zero 2
  | 0, _ + 1, _, hd, _ => by omega
  | m + 1, d + 1, f, hd, hf => by
    have hv := wt_dvd_two m d (leftF f + rightF f) (by omega) hf.2
    have hp := wt_plotkin f
    omega

lemma wt_dvd_four : ∀ m d : ℕ, ∀ f : Space m, d * d + 1 ≤ m → f ∈ RM d m → 4 ∣ wt f
  | _, 0, f, _, hf => by rw [mem_rm_zero hf, wt_zero]; exact dvd_zero 4
  | 0, _ + 1, _, hd, _ => by omega
  | m + 1, d + 1, f, hd, hf => by
    have hu : 2 ∣ wt (leftF f) := wt_dvd_two m (d + 1) (leftF f) (by nlinarith) hf.1
    have hv : 4 ∣ wt (leftF f + rightF f) := by
      rcases Nat.eq_zero_or_pos d with rfl | hdp
      · rw [mem_rm_zero hf.2, wt_zero]; exact dvd_zero 4
      · exact wt_dvd_four m d (leftF f + rightF f) (by nlinarith) hf.2
    have huv_mem : leftF f * (leftF f + rightF f) ∈ RM (2 * d) m :=
      rm_mono (by omega) (rm_mul m (d + 1) d (leftF f) (leftF f + rightF f) hf.1 hf.2)
    have huv : 2 ∣ wt (leftF f * (leftF f + rightF f)) :=
      wt_dvd_two m (2 * d) _ (by nlinarith) huv_mem
    have hp := wt_plotkin f
    omega

lemma wt_dvd_eight : ∀ m d : ℕ, ∀ f : Space m, 4 * d ^ 3 + 3 ≤ m → f ∈ RM d m → 8 ∣ wt f
  | _, 0, f, _, hf => by rw [mem_rm_zero hf, wt_zero]; exact dvd_zero 8
  | 0, _ + 1, _, hd, _ => by omega
  | m + 1, d + 1, f, hd, hf => by
    have hu : 4 ∣ wt (leftF f) := wt_dvd_four m (d + 1) (leftF f) (by nlinarith) hf.1
    have hv : 8 ∣ wt (leftF f + rightF f) := by
      rcases Nat.eq_zero_or_pos d with rfl | hdp
      · rw [mem_rm_zero hf.2, wt_zero]; exact dvd_zero 8
      · exact wt_dvd_eight m d (leftF f + rightF f) (by nlinarith) hf.2
    have huv_mem : leftF f * (leftF f + rightF f) ∈ RM (2 * d) m :=
      rm_mono (by omega) (rm_mul m (d + 1) d (leftF f) (leftF f + rightF f) hf.1 hf.2)
    have huv : 4 ∣ wt (leftF f * (leftF f + rightF f)) :=
      wt_dvd_four m (2 * d) _ (by nlinarith) huv_mem
    have hp := wt_plotkin f
    omega

lemma rm_min_wt : ∀ m d : ℕ, ∀ g : Space m, d ≤ m + 1 → g ∈ RM d m → g ≠ 0 → 2 ^ (m + 1 - d) ≤ wt g
  | m, 0, g, _, hg, hne => absurd (mem_rm_zero hg) hne
  | 0, d + 1, g, _, _, hne => by
    have heq : 0 + 1 - (d + 1) = 0 := by omega
    rw [heq]; exact wt_pos_of_ne_zero hne
  | m + 1, d + 1, g, hd, hg, hne => by
    by_cases hdm : d ≤ m
    · by_cases hv : leftF g + rightF g = 0
      · have hlr : rightF g = leftF g := by
          ext y
          exact (zmod2_eq_of_add_eq_zero (congrFun hv y)).symm
        have hlne : leftF g ≠ 0 := by
          intro hl0
          apply hne
          ext x
          cases hx : x 0
          · have : x = Fin.cons false (Fin.tail x) := by
              conv_lhs => rw [← Fin.cons_self_tail x, hx]
            rw [this]; exact congrFun hl0 (Fin.tail x)
          · have : x = Fin.cons true (Fin.tail x) := by
              conv_lhs => rw [← Fin.cons_self_tail x, hx]
            rw [this]; change rightF g (Fin.tail x) = 0
            rw [hlr]; exact congrFun hl0 (Fin.tail x)
        have hih := rm_min_wt m (d + 1) (leftF g) (by omega) hg.1 hlne
        rw [wt_succ, hlr]
        have hexp : m + 1 + 1 - (d + 1) = (m + 1 - (d + 1)) + 1 := by omega
        rw [hexp, pow_succ]
        omega
      · have hih := rm_min_wt m d (leftF g + rightF g) (by omega) hg.2 hv
        have htri := wt_add_le (leftF g) (rightF g)
        rw [wt_succ]
        have hexp : m + 1 + 1 - (d + 1) = m + 1 - d := by omega
        rw [hexp]
        omega
    · have hexp : m + 1 + 1 - (d + 1) = 0 := by omega
      rw [hexp]
      exact wt_pos_of_ne_zero hne

lemma dot_ortho_all_zero {m : ℕ} {w : Space m} (hw : ∀ f : Space m, dot w f = 0) : w = 0 := by
  ext x
  have h := hw (fun y => if y = x then 1 else 0)
  simpa [dot] using h

lemma dot_ortho_imp_rm : ∀ m d : ℕ, ∀ w : Space m,
    d ≤ m + 1 → (∀ f ∈ RM d m, dot w f = 0) → w ∈ RM (m + 1 - d) m
  | m, 0, w, _, _ => by
    simp only [Nat.sub_zero]; exact mem_rm_top m w
  | 0, 1, w, _, hw => by
    have hw0 : w = 0 := dot_ortho_all_zero fun f => hw f (mem_rm_zero_cube f)
    rw [hw0]; exact (RM 0 0).zero_mem
  | 0, d + 2, _, hd, _ => by omega
  | m + 1, d + 1, w, hd, hw => by
    by_cases hdm : d ≤ m
    · have hexp : m + 1 + 1 - (d + 1) = (m - d) + 1 := by omega
      rw [hexp]
      have hsum_mem : leftF w + rightF w ∈ RM (m + 1 - (d + 1)) m := by
        refine dot_ortho_imp_rm m (d + 1) (leftF w + rightF w) (by omega) fun u hu => ?_
        have hpair : pairF u u ∈ RM (d + 1) (m + 1) := by
          refine ⟨by simpa using hu, ?_⟩
          have hz : leftF (pairF u u) + rightF (pairF u u) = 0 := by
            ext y; simp [zmod2_add_self]
          rw [hz]; exact (RM d m).zero_mem
        have h0 := hw (pairF u u) hpair
        rw [dot_succ, leftF_pairF, rightF_pairF, ← dot_add_left] at h0
        exact h0
      have hright_mem : rightF w ∈ RM (m + 1 - d) m := by
        refine dot_ortho_imp_rm m d (rightF w) (by omega) fun v hv => ?_
        have hpair : pairF 0 v ∈ RM (d + 1) (m + 1) := ⟨by simp, by simpa using hv⟩
        have h0 := hw (pairF 0 v) hpair
        rw [dot_succ, leftF_pairF, rightF_pairF] at h0
        have hz : dot (leftF w) 0 = 0 := by simp [dot]
        rw [hz, zero_add] at h0
        exact h0
      have hexp2 : m + 1 - (d + 1) = m - d := by omega
      rw [hexp2] at hsum_mem
      have hexp3 : m + 1 - d = m - d + 1 := by omega
      rw [hexp3] at hright_mem
      have hleft_mem : leftF w ∈ RM (m - d + 1) m := by
        have hl : leftF w = (leftF w + rightF w) + rightF w := by
          ext y; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
        rw [hl]
        exact (RM (m - d + 1) m).add_mem (rm_mono (by omega) hsum_mem) hright_mem
      exact ⟨hleft_mem, hsum_mem⟩
    · have hd_eq : d + 1 = m + 2 := by omega
      have hw0 : w = 0 := dot_ortho_all_zero fun f => hw f (by rw [hd_eq]; exact mem_rm_top (m + 1) f)
      rw [hw0]; exact (RM _ _).zero_mem

def zeroCube (m : ℕ) : Cube m := fun _ => false

abbrev NonzeroCube (m : ℕ) := {x : Cube m // x ≠ zeroCube m}

def optCubeEquiv (m : ℕ) : Option (NonzeroCube m) ≃ Cube m where
  toFun
    | none => zeroCube m
    | some u => u.1
  invFun x := if hx : x = zeroCube m then none else some ⟨x, hx⟩
  left_inv
    | none => by simp
    | some u => by simp [u.2]
  right_inv x := by by_cases hx : x = zeroCube m <;> simp [hx]

lemma card_nonzeroCube (m : ℕ) : Fintype.card (NonzeroCube m) + 1 = 2 ^ m := by
  have h1 : Fintype.card (Option (NonzeroCube m)) = Fintype.card (Cube m) :=
    Fintype.card_congr (optCubeEquiv m)
  rw [Fintype.card_option] at h1
  have h2 : Fintype.card (Cube m) = 2 ^ m := by simp [Cube]
  omega

lemma odd_card_nonzeroCube {m : ℕ} (hm : 1 ≤ m) : Odd (Fintype.card (NonzeroCube m)) := by
  have hc := card_nonzeroCube m
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨2 ^ k - 1, ?_⟩
  have hp : 1 ≤ 2 ^ k := Nat.«one_le_pow» k 2 (by decide)
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

lemma two_pow_succ_ge (d : ℕ) : d + 2 ≤ 2 ^ (d + 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have h : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
    omega

lemma exists_block_code_aux (d m₀ : ℕ) (hd : 0 < d) (hm : 4 * (d + 1) ^ 3 + 3 ≤ m₀ + 1) :
    ∃ (N : ℕ) (C : Submodule (ZMod 2) (Word N)) (p : Fin N) (c₀ : Word N),
      Odd N ∧
      c₀ ∈ C ∧
      c₀ p = 1 ∧
      (∀ c ∈ C, 8 ∣ weight c) ∧
      (∀ w : Word N, w ≠ 0 → (∀ c ∈ C, (∑ i, w i * c i) = 0) → d + 1 ≤ weight w ∧ 3 ≤ weight w) := by
  let N := Fintype.card (NonzeroCube (m₀ + 1))
  let e : Fin N ≃ NonzeroCube (m₀ + 1) := (Fintype.equivFin (NonzeroCube (m₀ + 1))).symm
  let punct (f : Space (m₀ + 1)) : Word N := fun i => f (e i).1
  let C : Submodule (ZMod 2) (Word N) :=
    { carrier := {c | ∃ f ∈ RM (d + 1) (m₀ + 1), f (zeroCube (m₀ + 1)) = 0 ∧ c = punct f}
      add_mem' := by
        rintro _ _ ⟨f, hf, hfz, rfl⟩ ⟨g, hg, hgz, rfl⟩
        exact ⟨f + g, (RM (d + 1) (m₀ + 1)).add_mem hf hg, by simp [hfz, hgz], rfl⟩
      zero_mem' := ⟨0, (RM (d + 1) (m₀ + 1)).zero_mem, rfl, rfl⟩
      smul_mem' := by
        rintro a _ ⟨f, hf, hfz, rfl⟩
        exact ⟨a • f, (RM (d + 1) (m₀ + 1)).smul_mem a hf, by simp [hfz], rfl⟩ }
  let x₁ : Cube (m₀ + 1) := Fin.cons true (zeroCube m₀)
  have hx₁ : x₁ ≠ zeroCube (m₀ + 1) := by
    intro h
    have h0 := congrFun h 0
    simp [x₁, zeroCube] at h0
  let p : Fin N := e.symm ⟨x₁, hx₁⟩
  let f₀ : Space (m₀ + 1) := pairF 0 (fun _ => 1)
  have hf₀_rm : f₀ ∈ RM (d + 1) (m₀ + 1) := by
    refine ⟨by simp [f₀], ?_⟩
    have h1 : leftF f₀ + rightF f₀ = (fun _ => 1) := by ext y; simp [f₀]
    rw [h1]
    exact rm_mono (by omega) (const_one_mem_rm m₀)
  have hf₀_zero : f₀ (zeroCube (m₀ + 1)) = 0 := by
    simp [f₀, pairF, zeroCube]
  let c₀ : Word N := punct f₀
  have hc₀_mem : c₀ ∈ C := ⟨f₀, hf₀_rm, hf₀_zero, rfl⟩
  have hc₀_p : c₀ p = 1 := by
    change f₀ (e (e.symm ⟨x₁, hx₁⟩)).1 = 1
    rw [Equiv.apply_symm_apply]
    simp [f₀, pairF, x₁]
  have hsum_nat : ∀ g : Cube (m₀ + 1) → ℕ,
      ∑ x : Cube (m₀ + 1), g x = g (zeroCube (m₀ + 1)) + ∑ i : Fin N, g (e i).1 := by
    intro g
    rw [← Equiv.sum_comp (optCubeEquiv (m₀ + 1)), Fintype.sum_option, ← Equiv.sum_comp e]
    rfl
  have hsum_zmod : ∀ g : Space (m₀ + 1),
      ∑ x : Cube (m₀ + 1), g x = g (zeroCube (m₀ + 1)) + ∑ i : Fin N, g (e i).1 := by
    intro g
    rw [← Equiv.sum_comp (optCubeEquiv (m₀ + 1)), Fintype.sum_option, ← Equiv.sum_comp e]
    rfl
  refine ⟨N, C, p, c₀, odd_card_nonzeroCube (by omega), hc₀_mem, hc₀_p, ?_, ?_⟩
  · rintro _ ⟨f, hf_rm, hf_z, rfl⟩
    have hwt : weight (punct f) = wt f := by
      rw [weight_eq_sum_bit, wt, hsum_nat (fun x => bit (f x)), hf_z, bit_zero, zero_add]
    rw [hwt]
    exact wt_dvd_eight (m₀ + 1) (d + 1) f hm hf_rm
  · intro w hw_ne hw_ortho
    let wExt : Space (m₀ + 1) := fun x =>
      if hx : x = zeroCube (m₀ + 1) then ∑ i : Fin N, w i else w (e.symm ⟨x, hx⟩)
    have hwExt_e : ∀ i : Fin N, wExt (e i).1 = w i := by
      intro i
      have hne : (e i).1 ≠ zeroCube (m₀ + 1) := (e i).2
      simp [wExt, hne]
    have hwExt_sum : ∑ x : Cube (m₀ + 1), wExt x = 0 := by
      rw [hsum_zmod wExt]
      simp only [wExt, dif_pos]
      have h2 : (∑ i : Fin N, wExt (e i).1) = ∑ i : Fin N, w i :=
        Finset.sum_congr rfl fun i _ => hwExt_e i
      rw [h2, zmod2_add_self]
    have hwExt_ortho : ∀ g ∈ RM (d + 1) (m₀ + 1), dot wExt g = 0 := by
      intro g hg
      let f : Space (m₀ + 1) := g + g (zeroCube (m₀ + 1)) • (fun _ => (1 : ZMod 2))
      have hf_rm : f ∈ RM (d + 1) (m₀ + 1) :=
        (RM (d + 1) (m₀ + 1)).add_mem hg
          ((RM (d + 1) (m₀ + 1)).smul_mem _ (rm_mono (by omega) (const_one_mem_rm (m₀ + 1))))
      have hf_z : f (zeroCube (m₀ + 1)) = 0 := by
        simp [f, smul_eq_mul, zmod2_add_self]
      have hortho_f := hw_ortho (punct f) ⟨f, hf_rm, hf_z, rfl⟩
      have hdot_f : dot wExt f = 0 := by
        unfold dot
        rw [hsum_zmod (fun x => wExt x * f x), hf_z, mul_zero, zero_add]
        have heq : (∑ i : Fin N, wExt (e i).1 * f (e i).1) = ∑ i : Fin N, w i * (punct f) i :=
          Finset.sum_congr rfl fun i _ => by rw [hwExt_e i]
        rw [heq]
        exact hortho_f
      have hdot_rel : dot wExt f = dot wExt g + g (zeroCube (m₀ + 1)) * (∑ x : Cube (m₀ + 1), wExt x) := by
        unfold dot
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hwExt_sum, mul_zero, add_zero] at hdot_rel
      exact hdot_rel.symm.trans hdot_f
    have hd_le : d + 1 ≤ m₀ + 2 := by have hp : d + 1 ≤ (d + 1) ^ 3 := Nat.le_self_pow (by decide) _; omega
    have hwExt_rm : wExt ∈ RM (m₀ + 2 - (d + 1)) (m₀ + 1) :=
      dot_ortho_imp_rm (m₀ + 1) (d + 1) wExt hd_le hwExt_ortho
    have hwExt_ne : wExt ≠ 0 := by
      intro hz
      apply hw_ne
      ext i
      rw [← hwExt_e i, hz]
      rfl
    have hmin := rm_min_wt (m₀ + 1) (m₀ + 2 - (d + 1)) wExt (by omega) hwExt_rm hwExt_ne
    have hexp : m₀ + 2 - (m₀ + 2 - (d + 1)) = d + 1 := by omega
    rw [hexp] at hmin
    have hwt_rel : wt wExt = bit (wExt (zeroCube (m₀ + 1))) + weight w := by
      rw [wt, hsum_nat (fun x => bit (wExt x)), weight_eq_sum_bit]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hwExt_e i]
    have hbit_le : bit (wExt (zeroCube (m₀ + 1))) ≤ 1 := by
      unfold bit; split_ifs <;> omega
    have hpow := two_pow_succ_ge d
    have hd3 : 4 ≤ 2 ^ (d + 1) := by
      have := two_pow_succ_ge (d - 1)
      have heq : d - 1 + 1 = d := by omega
      rw [heq] at this
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    omega

lemma sum_fin_lt_eq {K d : ℕ} (hdK : d ≤ K) :
    (∑ j : Fin K, if j.1 < d then (1 : ℕ) else 0) = d := by
  rw [← Finset.card_filter]
  have hbij : (Finset.univ.filter fun j : Fin K => j.1 < d).card = (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_bij (fun (j : Fin K) (hj : j ∈ Finset.univ.filter fun j : Fin K => j.1 < d) =>
      (⟨j.1, (Finset.mem_filter.«mp» hj).2⟩ : Fin d)) ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ h
      exact Fin.ext (Fin.«mk».inj h)
    · intro b _
      exact ⟨⟨b.1, Nat.«lt_of_lt_of_le» b.2 hdK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
  simpa using hbij

def blk {K N : ℕ} (W : Word (K * N)) (j : Fin K) : Word N :=
  fun i => W (finProdFinEquiv (j, i))

def mkW {K N : ℕ} (B : Fin K → Word N) : Word (K * N) :=
  fun idx => B (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

@[simp] lemma blk_mkW {K N : ℕ} (B : Fin K → Word N) (j : Fin K) : blk (mkW B) j = B j := by
  ext i; simp [blk, mkW]

lemma weight_blk {K N : ℕ} (W : Word (K * N)) : weight W = ∑ j : Fin K, weight (blk W j) := by
  rw [weight_eq_sum_bit, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (weight_eq_sum_bit (blk W j)).symm

lemma dot_blk {K N : ℕ} (W₁ W₂ : Word (K * N)) :
    (∑ idx, W₁ idx * W₂ idx) = ∑ j : Fin K, ∑ i : Fin N, blk W₁ j i * blk W₂ j i := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rfl

lemma sum_two_fin {K : ℕ} {M : Type*} [AddCommMonoid M] (a b : Fin K) (hab : a ≠ b) (f : Fin K → M) :
    (∑ j : Fin K, if j = a ∨ j = b then f j else 0) = f a + f b := by
  rw [← Finset.sum_filter]
  have hpair : (Finset.univ.filter fun j : Fin K => j = a ∨ j = b) = {a, b} := by
    ext j; simp
  rw [hpair, Finset.sum_pair hab]

end Mo101362Proof

open Mo101362Proof OMA.S_mo_101362

theorem OMA.solution : type_of% @OMA.S_mo_101362.main := by
  intro d hd
  obtain ⟨N, C, p, c₀, hOddN, hc₀_mem, hc₀_p, hC_wt, hC_dual⟩ :=
    exists_block_code_aux d (4 * (d + 1) ^ 3 + 2) hd (le_refl _)
  let K : ℕ := if Odd d then d else d + 1
  have hOddK : Odd K := by
    dsimp [K]
    split_ifs with hod
    · exact hod
    · rcases Nat.even_or_odd d with hev | hod'
      · exact hev.add_one
      · exact absurd hod' hod
  have hdK : d ≤ K := by dsimp [K]; split_ifs <;> omega
  have hKpos : 0 < K := by omega
  let Code : Submodule (ZMod 2) (Word (K * N)) :=
    { carrier := {W | (∀ j : Fin K, blk W j ∈ C) ∧ (∑ j : Fin K, if j.1 < d then blk W j p else 0) = 0}
      add_mem' := by
        intro W₁ W₂ h₁ h₂
        refine ⟨fun j => C.add_mem (h₁.1 j) (h₂.1 j), ?_⟩
        have hsum : (∑ j : Fin K, if j.1 < d then (blk W₁ j p + blk W₂ j p) else 0) =
            (∑ j : Fin K, if j.1 < d then blk W₁ j p else 0) +
            (∑ j : Fin K, if j.1 < d then blk W₂ j p else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        change (∑ j : Fin K, if j.1 < d then (blk W₁ j p + blk W₂ j p) else 0) = 0
        rw [hsum, h₁.2, h₂.2, add_zero]
      zero_mem' := ⟨fun _ => C.«zero_mem», by simp [blk]⟩
      smul_mem' := by
        intro a W hW
        refine ⟨fun j => C.smul_mem a (hW.1 j), ?_⟩
        have hsum : (∑ j : Fin K, if j.1 < d then a * blk W j p else 0) =
            a * (∑ j : Fin K, if j.1 < d then blk W j p else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        change (∑ j : Fin K, if j.1 < d then a * blk W j p else 0) = 0
        rw [hsum, hW.2, mul_zero] }
  refine ⟨K * N, Code, Odd.mul hOddK hOddN, ?_, ?_, ?_⟩
  · intro W hW
    rw [weight_blk W]
    exact Finset.dvd_sum fun j _ => hC_wt (blk W j) (hW.1 j)
  · let ep : Word N := fun i => if i = p then 1 else 0
    have hep_wt : weight ep = 1 := by
      rw [weight_eq_sum_bit]; simp [ep, bit]
    let wStar : Word (K * N) := mkW fun j => if j.1 < d then ep else 0
    have hwStar_wt : weight wStar = d := by
      rw [weight_blk wStar]
      have h1 : (∑ j : Fin K, weight (blk wStar j)) = ∑ j : Fin K, if j.1 < d then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [wStar]; rw [blk_mkW]
        split_ifs
        · exact hep_wt
        · simp [weight]
      rw [h1, sum_fin_lt_eq hdK]
    have hwStar_ne : wStar ≠ 0 := by
      intro hz
      rw [hz] at hwStar_wt
      simp [weight] at hwStar_wt
      omega
    refine ⟨wStar, hwStar_ne, ?_, hwStar_wt⟩
    intro W hW
    rw [dot_blk wStar W]
    have h1 : (∑ j : Fin K, ∑ i : Fin N, blk wStar j i * blk W j i) =
        ∑ j : Fin K, if j.1 < d then blk W j p else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [wStar]; rw [blk_mkW]
      split_ifs with hjd
      · simp [ep]
      · simp
    rw [h1, hW.2]
  · rintro _ ⟨W, hW_ne, hW_ortho, rfl⟩
    let singleBlk (j : Fin K) (u : Word N) : Word (K * N) :=
      mkW fun j' => if j' = j then u else 0
    have hdot_single : ∀ (j : Fin K) (u : Word N),
        (∑ idx, W idx * singleBlk j u idx) = ∑ i : Fin N, blk W j i * u i := by
      intro j u
      rw [dot_blk W (singleBlk j u)]
      have h1 : ∀ j' : Fin K, (∑ i : Fin N, blk W j' i * blk (singleBlk j u) j' i) =
          if j' = j then ∑ i : Fin N, blk W j i * u i else 0 := by
        intro j'
        dsimp only [singleBlk]; rw [blk_mkW]
        split_ifs with hjj
        · subst hjj; rfl
        · simp
      simp [h1]
    let j₀ : Fin K := ⟨0, hKpos⟩
    let α : ZMod 2 := ∑ i : Fin N, blk W j₀ i * c₀ i
    let ep : Word N := fun i => if i = p then 1 else 0
    have hep_wt : weight ep = 1 := by
      rw [weight_eq_sum_bit]; simp [ep, bit]
    have hblk_unconstrained : ∀ (j : Fin K), ¬ j.1 < d → ∀ c ∈ C, (∑ i : Fin N, blk W j i * c i) = 0 := by
      intro j hnj c hc
      have hmem : singleBlk j c ∈ Code := by
        refine ⟨fun j' => ?_, ?_⟩
        · dsimp only [singleBlk]; rw [blk_mkW]; split_ifs <;> [exact hc; exact C.«zero_mem»]
        · refine Finset.sum_eq_zero fun j' _ => ?_
          dsimp only [singleBlk]; rw [blk_mkW]
          split_ifs with hlt hjj
          · subst hjj; exact absurd hlt hnj
          · rfl
          · rfl
      rw [← hdot_single j c]
      exact hW_ortho _ hmem
    have hblk_c0 : ∀ (j : Fin K), j.1 < d → (∑ i : Fin N, blk W j i * c₀ i) = α := by
      intro j hjd
      by_cases hjj : j = j₀
      · subst hjj; rfl
      · let twoBlk : Word (K * N) := mkW fun j' => if j' = j₀ ∨ j' = j then c₀ else 0
        have hmem : twoBlk ∈ Code := by
          refine ⟨fun j' => ?_, ?_⟩
          · dsimp only [twoBlk]; rw [blk_mkW]; split_ifs <;> [exact hc₀_mem; exact C.«zero_mem»]
          · have hfilter : (∑ j' : Fin K, if j'.1 < d then blk twoBlk j' p else 0) =
                ∑ j' : Fin K, if j' = j₀ ∨ j' = j then (fun _ : Fin K => (1 : ZMod 2)) j' else 0 := by
              refine Finset.sum_congr rfl fun j' _ => ?_
              dsimp only [twoBlk]; rw [blk_mkW]
              by_cases hor : j' = j₀ ∨ j' = j
              · have hlt : j'.1 < d := by
                  rcases hor with rfl | rfl
                  · exact hd
                  · exact hjd
                simp [hor, hlt, hc₀_p]
              · simp [hor]
            rw [hfilter, sum_two_fin j₀ j (Ne.symm hjj)]
            decide
        have hortho := hW_ortho twoBlk hmem
        rw [dot_blk W twoBlk] at hortho
        have hsum2 : (∑ j' : Fin K, ∑ i : Fin N, blk W j' i * blk twoBlk j' i) =
            ∑ j' : Fin K, if j' = j₀ ∨ j' = j then (∑ i : Fin N, blk W j' i * c₀ i) else 0 := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          dsimp only [twoBlk]; rw [blk_mkW]
          split_ifs <;> simp
        rw [hsum2, sum_two_fin j₀ j (Ne.symm hjj)] at hortho
        exact (zmod2_eq_of_add_eq_zero hortho).symm
    have hblk_coupled : ∀ (j : Fin K), j.1 < d → ∀ c ∈ C,
        (∑ i : Fin N, (blk W j i + α * ep i) * c i) = 0 := by
      intro j hjd c hc
      let u : Word N := c + c p • c₀
      have hu_mem : u ∈ C := C.add_mem hc (C.smul_mem (c p) hc₀_mem)
      have hu_p : u p = 0 := by
        simp [u, hc₀_p, smul_eq_mul, zmod2_add_self]
      have hsingle_mem : singleBlk j u ∈ Code := by
        refine ⟨fun j' => ?_, ?_⟩
        · dsimp only [singleBlk]; rw [blk_mkW]; split_ifs <;> [exact hu_mem; exact C.«zero_mem»]
        · refine Finset.sum_eq_zero fun j' _ => ?_
          dsimp only [singleBlk]; rw [blk_mkW]
          split_ifs with hlt hjj
          · subst hjj; exact hu_p
          · rfl
          · rfl
      have h0 := hW_ortho (singleBlk j u) hsingle_mem
      rw [hdot_single j u] at h0
      have hexpand : (∑ i : Fin N, blk W j i * u i) =
          (∑ i : Fin N, blk W j i * c i) + c p * (∑ i : Fin N, blk W j i * c₀ i) := by
        simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hexpand, hblk_c0 j hjd] at h0
      have hgoal : (∑ i : Fin N, (blk W j i + α * ep i) * c i) =
          (∑ i : Fin N, blk W j i * c i) + α * c p := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        simp [ep]
      rw [hgoal, mul_comm α (c p)]
      exact h0
    rcases zmod2_zero_or_one α with hα | hα
    · have hall : ∀ j : Fin K, ∀ c ∈ C, (∑ i : Fin N, blk W j i * c i) = 0 := by
        intro j c hc
        by_cases hjd : j.1 < d
        · have h := hblk_coupled j hjd c hc
          rw [hα] at h
          simpa using h
        · exact hblk_unconstrained j hjd c hc
      have ⟨j, hj_ne⟩ : ∃ j : Fin K, blk W j ≠ 0 := by
        by_contra h
        apply hW_ne
        ext idx
        have hj0 : blk W (finProdFinEquiv.symm idx).1 = 0 :=
          Decidable.«byContradiction» fun hne => h ⟨(finProdFinEquiv.symm idx).1, hne⟩
        have hv := congrFun hj0 (finProdFinEquiv.symm idx).2
        dsimp [blk] at hv; rwa [Prod.eta, Equiv.apply_symm_apply] at hv
      have hbd := (hC_dual (blk W j) hj_ne (hall j)).1
      have hle : weight (blk W j) ≤ weight W := by
        rw [weight_blk W]
        exact Finset.single_le_sum (f := fun j' => weight (blk W j'))
          (fun _ _ => Nat.«zero_le» _) (Finset.mem_univ j)
      omega
    · have hpos_each : ∀ j : Fin K, (if j.1 < d then 1 else 0) ≤ weight (blk W j) := by
        intro j
        split_ifs with hjd
        · let uj : Word N := blk W j + ep
          by_cases huj : uj = 0
          · have hwp : blk W j p = 1 := by
              have h0 : blk W j p + ep p = 0 := congrFun huj p
              have hep1 : ep p = 1 := by simp [ep]
              rw [hep1] at h0
              exact zmod2_eq_of_add_eq_zero h0
            have hne : blk W j ≠ 0 := by
              intro hz; rw [hz] at hwp; change (0 : ZMod 2) = 1 at hwp; exact absurd hwp (by decide)
            exact weight_pos_of_ne_zero hne
          · have hortho_u : ∀ c ∈ C, (∑ i : Fin N, uj i * c i) = 0 := by
              intro c hc
              have h := hblk_coupled j hjd c hc
              rw [hα] at h
              simpa [uj] using h
            have h3 := (hC_dual uj huj hortho_u).2
            have htri : weight uj ≤ weight (blk W j) + weight ep := weight_add_le (blk W j) ep
            rw [hep_wt] at htri
            omega
        · exact Nat.«zero_le» _
      rw [weight_blk W, ← sum_fin_lt_eq hdK]
      exact Finset.sum_le_sum fun j _ => hpos_each j
