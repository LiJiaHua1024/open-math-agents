import OMAReductions.R_Erdos89_erdos_89_R2

-- Reduction of Erdos89.erdos_89.R2.H2
-- Credit: @LiJiaHua1024
open Finset EuclideanGeometry

namespace OMA.R_Erdos89_erdos_89_R2_H2_R2

/-- Size bound for a subset lying on a non-constant plane algebraic conic in terms of ambient distinct distances. -/
def H1 : Prop :=
  ∀ (P T : Finset ℝ²) (a b c d e f : ℝ), T ⊆ P →
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) →
    (∀ x ∈ T, a*x 0^2+b*x 0*x 1+c*x 1^2+d*x 0+e*x 1+f=0) →
    T.card ≤ 4*distinctDistances P+1

/-- Remaining packing estimate when every k algebraic conic pieces cover less than half the union. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (k : ℕ) (F : Finset (Finset ℝ²)), 0 < k →
    (F : Set (Finset ℝ²)).PairwiseDisjoint id →
    (∀ T ∈ F, T.card = k ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ T, a*p 0+b*p 1=c) →
    ((F.«biUnion» id).card : ℝ) ≤ Real.«exp» ((k : ℝ)^2) →
    (∀ G : Finset (Finset ℝ²), G.card ≤ k →
      (∀ T ∈ G, T ⊆ F.«biUnion» id ∧ (Collinear ℝ (T : Set ℝ²) ∨ Cospherical (T : Set ℝ²))) →
      2*(G.«biUnion» id).card < (F.«biUnion» id).card) →
    (∀ G : Finset (Finset ℝ²), G.card ≤ k →
      (∀ T ∈ G, T ⊆ F.«biUnion» id ∧ ∃ a b c d e f : ℝ, (a≠0∨b≠0∨c≠0∨d≠0∨e≠0) ∧
        ∀ x ∈ T, a*x 0^2+b*x 0*x 1+c*x 1^2+d*x 0+e*x 1+f=0) →
      2*(G.«biUnion» id).card < (F.«biUnion» id).card) →
    (∀ T ∈ F, ∀ p ∈ T,
      let G := F.erase T
      ∀ B ⊆ G.«biUnion» id, (G.«biUnion» id).card ≤ 2*B.card →
      k*B.card < ∑ U ∈ G, ∑ x ∈ U.filter (· ∈ B),
        let s := (B.filter fun y => dist p y = dist p x).card
        let t := ((B \ U).filter fun y => dist p y = dist p x).card
        t*(t-1)/(s-2)) →
    (let S := F.«biUnion» id
      let W := fun x y : ℝ² => S.filter fun p => dist p y = dist p x
      ∀ G : ℝ² → Finset ℝ², (∀ x ∈ S, G x ⊆ S.erase x) →
        (∀ r ∈ S.«offDiag», (∑ x ∈ S, ((G x).filter fun y => r ∈ (W x y).«offDiag»).card) ≤ k^2) →
        ∀ H : ℝ² → Finset ℝ², (∀ x ∈ S, H x ⊆ S.erase x \ G x) →
          (∀ x ∈ S, ∃ J : Finset (Finset ℝ²), J.card ≤ k ∧ H x ⊆ J.«biUnion» id ∧
            ∀ T ∈ J, Collinear ℝ (insert x (T : Set ℝ²))) →
          2*k*S.card^2 < ∑ x ∈ S, ∑ y ∈ (S.erase x \ G x) \ H x, if k < (W x y).card then (W x y).card else 0) →
    (let S := F.«biUnion» id
      let z := fun p : ℝ² => Complex.«mk» (p 0) (p 1)
      let E := S.«offDiag»
      let f := fun e t : ℝ² × ℝ² => (z t.2-z t.1)/(z e.2-z e.1)
      ∀ A : Finset ℂ, A.card ≤ k → k*S.card^3 <
        ∑ e ∈ E, (E.filter fun t => dist t.1 t.2 = dist e.1 e.2 ∧ f e t ∉ A).card) →
    F.card ≤ C * (distinctDistances (F.«biUnion» id)+1)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R2.H2 := by
  classical
  rintro piece ⟨C, hard⟩
  refine ⟨max C 8, ?_⟩
  intro k F hk hdis blocks size spread pins bisectors rotations
  by_cases small : (∀ G : Finset (Finset ℝ²), G.card ≤ k →
      (∀ T ∈ G, T ⊆ F.«biUnion» id ∧ ∃ a b c d e f : ℝ, (a≠0∨b≠0∨c≠0∨d≠0∨e≠0) ∧
        ∀ x ∈ T, a*x 0^2+b*x 0*x 1+c*x 1^2+d*x 0+e*x 1+f=0) →
      2*(G.«biUnion» id).card < (F.«biUnion» id).card)
  · exact (hard k F hk hdis blocks size spread small pins bisectors rotations).trans
      (Nat.«mul_le_mul_right» _ (le_max_left C 8))
  push Not at small
  obtain ⟨G, hG, hpieces, hhalf⟩ := small
  let S := F.«biUnion» id
  let D := distinctDistances S
  have hcover : (G.«biUnion» id).card ≤ k*(4*D+1) := calc
    _ ≤ ∑ T ∈ G, T.card := card_biUnion_le
    _ ≤ ∑ _T ∈ G, (4*D+1) := by
      apply sum_le_sum
      intro T hT
      obtain ⟨hsub, a, b, c, d, e, f, hne, hconic⟩ := hpieces T hT
      exact piece S T a b c d e f hsub hne hconic
    _ ≤ _ := by simpa using Nat.«mul_le_mul_right» (4*D+1) hG
  have hs : S.card = F.card*k := by
    dsimp [S]
    rw [card_biUnion hdis]
    calc
      _ = ∑ _T ∈ F, k := sum_congr rfl fun T hT => (blocks T hT).1
      _ = _ := by simp
  have hb : F.card ≤ 8*D+2 := by
    apply Nat.«le_of_mul_le_mul_right» _ hk
    calc
      _ = S.card := hs.symm
      _ ≤ 2*(G.«biUnion» id).card := hhalf
      _ ≤ 2*(k*(4*D+1)) := Nat.«mul_le_mul_left» _ hcover
      _ = _ := by ring
  exact hb.trans ((by omega : 8*D+2 ≤ 8*(D+1)).trans (Nat.«mul_le_mul_right» _ (le_max_right C 8)))

end OMA.R_Erdos89_erdos_89_R2_H2_R2
