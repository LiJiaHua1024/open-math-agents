import OMAReductions.R_Green14_W_3_19_R1

-- Reduction of Green14.W_3_19.R1.H3
-- Credit: @LiJiaHua1024

namespace OMA.R_Green14_W_3_19_R1_H3_R1

/-- Symmetric nearest-red branch for j in 6 through 9, with forced outer blue guards at 174 minus 3j and 174 plus 3j. -/
def H1 : Prop :=
  ∀ r : Fin 349 → Bool, ∀ j : Fin 10, 6 ≤ j.«val» → j.«val» ≤ 9 →
    r (Fin.«ofNat» 349 (174 - j.«val»)) = true →
    r (Fin.«ofNat» 349 (174 + j.«val»)) = true →
    r (Fin.«ofNat» 349 (174 - 3 * j.«val»)) = false →
    r (Fin.«ofNat» 349 (174 + 3 * j.«val»)) = false →
    (∀ i : Fin 349, 174 - j.«val» < i.«val» → i.«val» < 174 + j.«val» → r i = false) →
    ∃ (b : Bool) (a d : Fin 349), 0 < d.«val» ∧ a.«val» + (if b then 2 else 18) * d.«val» < 349 ∧
      ∀ t : Fin 19, t.«val» ≤ (if b then 2 else 18) → r (Fin.«ofNat» 349 (a.«val» + t.«val» * d.«val»)) = b

/-- Asymmetric nearest-red branch for j in 6 through 8 with extended central blue window. -/
def H2 : Prop :=
  ∀ r : Fin 349 → Bool, ∀ j : Fin 10, 6 ≤ j.«val» → j.«val» ≤ 8 →
    r (Fin.«ofNat» 349 (174 - j.«val»)) = true →
    (∀ i : Fin 349, 174 - j.«val» < i.«val» → i.«val» ≤ 174 + j.«val» → r i = false) →
    ∃ (b : Bool) (a d : Fin 349), 0 < d.«val» ∧ a.«val» + (if b then 2 else 18) * d.«val» < 349 ∧
      ∀ t : Fin 19, t.«val» ≤ (if b then 2 else 18) → r (Fin.«ofNat» 349 (a.«val» + t.«val» * d.«val»)) = b

/-- Asymmetric j = 9 branch with forced red endpoint 184 and forced blue guards 146 and 203. -/
def H3 : Prop :=
  ∀ r : Fin 349 → Bool,
    r (Fin.«ofNat» 349 165) = true →
    r (Fin.«ofNat» 349 184) = true →
    r (Fin.«ofNat» 349 146) = false →
    r (Fin.«ofNat» 349 203) = false →
    (∀ i : Fin 349, 165 < i.«val» → i.«val» < 184 → r i = false) →
    ∃ (b : Bool) (a d : Fin 349), 0 < d.«val» ∧ a.«val» + (if b then 2 else 18) * d.«val» < 349 ∧
      ∀ t : Fin 19, t.«val» ≤ (if b then 2 else 18) → r (Fin.«ofNat» 349 (a.«val» + t.«val» * d.«val»)) = b

section Helpers

private lemma idx_val (i : ℕ) (hi : i < 349) : (Fin.«ofNat» 349 i).«val» = i :=
  Nat.«mod_eq_of_lt» hi

private lemma red_ap3 (r : Fin 349 → Bool) (a d : ℕ) (hd : 0 < d) (hbound : a + 2 * d < 349)
    (h0 : r (Fin.«ofNat» 349 a) = true)
    (h1 : r (Fin.«ofNat» 349 (a + d)) = true)
    (h2 : r (Fin.«ofNat» 349 (a + 2 * d)) = true) :
    ∃ (b : Bool) (a₀ d₀ : Fin 349), 0 < d₀.val ∧ a₀.val + (if b then 2 else 18) * d₀.val < 349 ∧
      ∀ t : Fin 19, t.«val» ≤ (if b then 2 else 18) → r (Fin.«ofNat» 349 (a₀.val + t.«val» * d₀.val)) = b := by
  refine ⟨true, ⟨a, by omega⟩, ⟨d, by omega⟩, hd, by simpa using hbound, ?_⟩
  intro t ht
  simp only [if_true] at ht
  change r (Fin.«ofNat» 349 (a + t.«val» * d)) = true
  have hcases : t.«val» = 0 ∨ t.«val» = 1 ∨ t.«val» = 2 := by omega
  rcases hcases with ht0 | ht1 | ht2
  · simpa [ht0] using h0
  · simpa [ht1] using h1
  · simpa [ht2] using h2

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_19_R1.H3 := by
  intro h₁ h₂ h₃ r j hj6 hj9 hleft hmid
  cases hright : r (Fin.«ofNat» 349 (174 + j.«val»))
  · have hwin : ∀ i : Fin 349, 174 - j.«val» < i.«val» → i.«val» ≤ 174 + j.«val» → r i = false := by
      intro i hi1 hi2
      rcases Nat.«lt_or_eq_of_le» hi2 with hlt | heq
      · exact hmid i hi1 hlt
      · have hi_eq : i = Fin.«ofNat» 349 (174 + j.«val») :=
          Fin.ext (heq.trans (idx_val _ (by omega)).symm)
        rw [hi_eq]
        exact hright
    by_cases hj8 : j.«val» ≤ 8
    · exact h₂ r j hj6 hj8 hleft hwin
    · have hj_eq : j.«val» = 9 := by omega
      have h165 : r (Fin.«ofNat» 349 165) = true := by
        have hsub : 174 - j.«val» = 165 := by omega
        rwa [hsub] at hleft
      have hwin9 : ∀ i : Fin 349, 165 < i.«val» → i.«val» < 184 → r i = false := by
        intro i hi1 hi2
        exact hwin i (by omega) (by omega)
      cases h184 : r (Fin.«ofNat» 349 184)
      · refine ⟨false, ⟨166, by omega⟩, ⟨1, by omega⟩, by omega, by decide, ?_⟩
        intro t ht
        have hlt : 166 + t.«val» * 1 < 184 ∨ 166 + t.«val» * 1 = 184 := by
          simp only [Bool.false_eq_true, if_false] at ht
          omega
        change r (Fin.«ofNat» 349 (166 + t.«val» * 1)) = false
        rcases hlt with hlt | heq
        · exact hwin9 (Fin.«ofNat» 349 (166 + t.«val» * 1))
            (by rw [idx_val _ (by omega)]; omega)
            (by rw [idx_val _ (by omega)]; omega)
        · rw [heq]
          exact h184
      · cases h146 : r (Fin.«ofNat» 349 146)
        · cases h203 : r (Fin.«ofNat» 349 203)
          · exact h₃ r h165 h184 h146 h203 hwin9
          · exact red_ap3 r 165 19 (by omega) (by omega) h165 h184 h203
        · exact red_ap3 r 146 19 (by omega) (by omega) h146 h165 h184
  · cases houtL : r (Fin.«ofNat» 349 (174 - 3 * j.«val»))
    · cases houtR : r (Fin.«ofNat» 349 (174 + 3 * j.«val»))
      · exact h₁ r j hj6 hj9 hleft hright houtL houtR hmid
      · refine red_ap3 r (174 - j.«val») (2 * j.«val») (by omega) (by omega) hleft ?_ ?_
        · have h1 : 174 - j.«val» + 2 * j.«val» = 174 + j.«val» := by omega
          rwa [h1]
        · have h2 : 174 - j.«val» + 2 * (2 * j.«val») = 174 + 3 * j.«val» := by omega
          rwa [h2]
    · refine red_ap3 r (174 - 3 * j.«val») (2 * j.«val») (by omega) (by omega) houtL ?_ ?_
      · have h1 : 174 - 3 * j.«val» + 2 * j.«val» = 174 - j.«val» := by omega
        rwa [h1]
      · have h2 : 174 - 3 * j.«val» + 2 * (2 * j.«val») = 174 + j.«val» := by omega
        rwa [h2]

end OMA.R_Green14_W_3_19_R1_H3_R1
