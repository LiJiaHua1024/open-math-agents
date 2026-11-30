import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

-- Reduction RamseyNumbers.ramsey_number_three_eight.R1.H2.R1.H1.R1
-- Credit: @LiJiaHua1024
/-!
Edge-count stratification of the census of edge-maximal triangle-free Ramsey (3,8;27)-graphs.

Every triangle-free (3,8;27)-graph has maximum degree at most 7 (each vertex neighborhood is an
independent set, hence has size at most 7), so by the handshaking lemma it has at most 94 edges.
Splitting the 21798 isomorphism classes into four edge-count strata matching Brendan McKay's
catalogue (at most 91 edges: 4 + 546 = 550; 92 edges: 5628; 93 edges: 10874; 94 edges: 4746)
reduces the global census bound to four independent stratum bounds.
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H1_R1

private lemma degree_le_seven (G : SimpleGraph (Fin 27))
    (htri : G.CliqueFree 3) (hind : Gᶜ.CliqueFree 8) (v : Fin 27) :
    G.«degree» v ≤ 7 := by
  by_contra h
  have h8 : 8 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h8
  apply hind S
  refine ⟨?_, hScard⟩
  intro x hx y hy hxy
  refine (compl_adj G x y).mpr ⟨hxy, fun hadj => ?_⟩
  have hxv : G.Adj v x := (G.mem_neighborFinset v x).«mp» (hSsub hx)
  have hyv : G.Adj v y := (G.mem_neighborFinset v y).«mp» (hSsub hy)
  exact htri {v, x, y} ((is3Clique_triple_iff).mpr ⟨hxv, hyv, hadj⟩)

private lemma card_edgeFinset_le_94 (G : SimpleGraph (Fin 27))
    (htri : G.CliqueFree 3) (hind : Gᶜ.CliqueFree 8) :
    G.edgeFinset.card ≤ 94 := by
  have hsum : ∑ v : Fin 27, G.«degree» v = 2 * G.edgeFinset.card :=
    G.«sum_degrees_eq_twice_card_edges»
  have hle : ∑ v : Fin 27, G.«degree» v ≤ ∑ _v : Fin 27, (7 : ℕ) :=
    Finset.«sum_le_sum» fun v _ => degree_le_seven G htri hind v
  have hconst : ∑ _v : Fin 27, (7 : ℕ) = 27 * 7 := by
    simp [Finset.«sum_const»]
  omega

private lemma length_le_four_filters {α : Type*} (L : List α)
    (p1 p2 p3 p4 : α → Bool)
    (hcov : ∀ x ∈ L, p1 x = true ∨ p2 x = true ∨ p3 x = true ∨ p4 x = true) :
    L.length ≤ (L.filter p1).length + (L.filter p2).length +
      (L.filter p3).length + (L.filter p4).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hta : ∀ x ∈ t, p1 x = true ∨ p2 x = true ∨ p3 x = true ∨ p4 x = true :=
      fun x hx => hcov x (List.mem_cons.mpr (.inr hx))
    have ht := ih hta
    have ha := hcov a (List.mem_cons.mpr (.inl rfl))
    simp only [List.length_cons, List.filter_cons]
    cases hp1 : p1 a <;> cases hp2 : p2 a <;> cases hp3 : p3 a <;> cases hp4 : p4 a <;>
      simp_all <;> omega

/-- Stratum 1: at most 550 isomorphism classes of edge-maximal triangle-free (3,8;27)-graphs
    have at most 91 edges (0 with fewer than 90, 4 with 90, and 546 with 91). -/
def H1 : Prop :=
  ∀ L : List (SimpleGraph (Fin 27)),
    (∀ G ∈ L, G.CliqueFree 3 ∧ Gᶜ.CliqueFree 8 ∧
      (∀ J : SimpleGraph (Fin 27), G ≤ J → J.CliqueFree 3 → J ≤ G) ∧
      G.edgeFinset.card ≤ 91) →
    L.Pairwise (fun G J => ¬Nonempty (G ≃g J)) → L.length ≤ 550

/-- Stratum 2: at most 5628 isomorphism classes of edge-maximal triangle-free (3,8;27)-graphs
    have exactly 92 edges. -/
def H2 : Prop :=
  ∀ L : List (SimpleGraph (Fin 27)),
    (∀ G ∈ L, G.CliqueFree 3 ∧ Gᶜ.CliqueFree 8 ∧
      (∀ J : SimpleGraph (Fin 27), G ≤ J → J.CliqueFree 3 → J ≤ G) ∧
      G.edgeFinset.card = 92) →
    L.Pairwise (fun G J => ¬Nonempty (G ≃g J)) → L.length ≤ 5628

/-- Stratum 3: at most 10874 isomorphism classes of edge-maximal triangle-free (3,8;27)-graphs
    have exactly 93 edges. -/
def H3 : Prop :=
  ∀ L : List (SimpleGraph (Fin 27)),
    (∀ G ∈ L, G.CliqueFree 3 ∧ Gᶜ.CliqueFree 8 ∧
      (∀ J : SimpleGraph (Fin 27), G ≤ J → J.CliqueFree 3 → J ≤ G) ∧
      G.edgeFinset.card = 93) →
    L.Pairwise (fun G J => ¬Nonempty (G ≃g J)) → L.length ≤ 10874

/-- Stratum 4: at most 4746 isomorphism classes of edge-maximal triangle-free (3,8;27)-graphs
    have exactly 94 edges. -/
def H4 : Prop :=
  ∀ L : List (SimpleGraph (Fin 27)),
    (∀ G ∈ L, G.CliqueFree 3 ∧ Gᶜ.CliqueFree 8 ∧
      (∀ J : SimpleGraph (Fin 27), G ≤ J → J.CliqueFree 3 → J ≤ G) ∧
      G.edgeFinset.card = 94) →
    L.Pairwise (fun G J => ¬Nonempty (G ≃g J)) → L.length ≤ 4746

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 L hqual hpair
  let p1 : SimpleGraph (Fin 27) → Bool := fun G => decide (G.edgeFinset.card ≤ 91)
  let p2 : SimpleGraph (Fin 27) → Bool := fun G => decide (G.edgeFinset.card = 92)
  let p3 : SimpleGraph (Fin 27) → Bool := fun G => decide (G.edgeFinset.card = 93)
  let p4 : SimpleGraph (Fin 27) → Bool := fun G => decide (G.edgeFinset.card = 94)
  have hcov : ∀ G ∈ L, p1 G = true ∨ p2 G = true ∨ p3 G = true ∨ p4 G = true := by
    intro G hG
    obtain ⟨htri, hind, _⟩ := hqual G hG
    have he := card_edgeFinset_le_94 G htri hind
    simp only [p1, p2, p3, p4, decide_eq_true_eq]
    omega
  have hb1 : (L.filter p1).length ≤ 550 := by
    apply h1 (L.filter p1)
    · intro G hG
      obtain ⟨hGL, hp⟩ := List.mem_filter.«mp» hG
      obtain ⟨htri, hind, hmx⟩ := hqual G hGL
      exact ⟨htri, hind, hmx, of_decide_eq_true hp⟩
    · exact hpair.filter p1
  have hb2 : (L.filter p2).length ≤ 5628 := by
    apply h2 (L.filter p2)
    · intro G hG
      obtain ⟨hGL, hp⟩ := List.mem_filter.«mp» hG
      obtain ⟨htri, hind, hmx⟩ := hqual G hGL
      exact ⟨htri, hind, hmx, of_decide_eq_true hp⟩
    · exact hpair.filter p2
  have hb3 : (L.filter p3).length ≤ 10874 := by
    apply h3 (L.filter p3)
    · intro G hG
      obtain ⟨hGL, hp⟩ := List.mem_filter.«mp» hG
      obtain ⟨htri, hind, hmx⟩ := hqual G hGL
      exact ⟨htri, hind, hmx, of_decide_eq_true hp⟩
    · exact hpair.filter p3
  have hb4 : (L.filter p4).length ≤ 4746 := by
    apply h4 (L.filter p4)
    · intro G hG
      obtain ⟨hGL, hp⟩ := List.mem_filter.«mp» hG
      obtain ⟨htri, hind, hmx⟩ := hqual G hGL
      exact ⟨htri, hind, hmx, of_decide_eq_true hp⟩
    · exact hpair.filter p4
  have hlen := length_le_four_filters L p1 p2 p3 p4 hcov
  omega

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H1_R1
