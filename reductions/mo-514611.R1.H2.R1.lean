import OMAReductions.R_mo_514611_R1

-- Reduction mo-514611.R1.H2.R1 of step mo-514611.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the existence of a transposition in the Galois group of `f_p` into:
1. Existence of a prime `q` modulo which `f_p` factors into an irreducible quadratic
   and an irreducible factor of degree `p - 2` for every odd prime `p`.
2. Dedekind cycle-type lifting from a `(2, p - 2)` factorization mod `q` to a
   transposition in the Galois action on the roots of `f_p`.
The base case `p = 2` is proved directly from irreducibility of `f_2`.
-/

namespace OMA.R_mo_514611_R1_H2_R1

open Polynomial OMA.S_mo_514611 OMA.R_mo_514611_R1
open scoped Classical

/-- For every odd prime `p`, there exists a prime `q` modulo which `f_p` factors into
an irreducible quadratic and an irreducible polynomial of degree `p - 2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∃ q : ℕ, q.Prime ∧
      ∃ g h : (ZMod q)[X],
        Irreducible g ∧ g.«natDegree» = 2 ∧
        Irreducible h ∧ h.«natDegree» = p - 2 ∧
        ((∏ i ∈ Finset.range p, (X - C (i : ZMod q))) + 1 : (ZMod q)[X]) = g * h

/-- Dedekind cycle-type lift: if `f_p` reduced modulo `q` splits into irreducible factors
of degrees `2` and `p - 2` for an odd prime `p`, then the Galois action on the roots of
`f_p` contains a transposition. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ q : ℕ, q.Prime →
      (∃ g h : (ZMod q)[X],
        Irreducible g ∧ g.«natDegree» = 2 ∧
        Irreducible h ∧ h.«natDegree» = p - 2 ∧
        ((∏ i ∈ Finset.range p, (X - C (i : ZMod q))) + 1 : (ZMod q)[X]) = g * h) →
      letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
        ⟨SplittingField.splits (f p)⟩
      ∃ σ : (f p).Gal, (Gal.«galActionHom» (f p) (f p).SplittingField σ).IsSwap

theorem main : H1 → H2 → OMA.R_mo_514611_R1.H2 := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2
    classical
    let P := f 2
    let E := P.SplittingField
    have : Fact ((P.«map» (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits P⟩
    let ρ := Gal.«galActionHom» P E
    have hfaithful : Function.Injective ρ := Gal.«galActionHom_injective» P E
    have hdegree : P.«natDegree» = 2 := f_degree hp.pos
    have hirr : Irreducible P := f_irreducible 2 hp
    have hcard : Fintype.card (P.rootSet E) = 2 :=
      (card_rootSet_eq_natDegree hirr.separable (SplittingField.splits P)).trans hdegree
    have hdiv : 2 ∣ Nat.card P.Gal := by
      rw [← hdegree]
      exact Gal.«prime_degree_dvd_card» hirr (hdegree ▸ hp)
    let _ : Fintype P.Gal := Fintype.«ofFinite» P.Gal
    have hcard_gal : Fintype.card P.Gal = Nat.card P.Gal := Fintype.card_eq_nat_card
    have hpos : 0 < Fintype.card P.Gal := Fintype.card_pos_iff.mpr ⟨1⟩
    have hdiv' : 2 ∣ Fintype.card P.Gal := hcard_gal.symm ▸ hdiv
    have hge2 : 2 ≤ Fintype.card P.Gal := Nat.«le_of_dvd» hpos hdiv'
    have hex : ∃ σ : P.Gal, σ ≠ 1 := by
      by_contra h
      push_neg at h
      have hle1 : Fintype.card P.Gal ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨σ, hσ1⟩ := hex
    have hρ1 : ρ σ ≠ 1 := fun h => hσ1 (hfaithful (h.trans (map_one ρ).symm))
    let e : P.rootSet E ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
    let x : P.rootSet E := e.symm ⟨0, by decide⟩
    let y : P.rootSet E := e.symm ⟨1, by decide⟩
    have hxy : x ≠ y := e.symm.injective.«ne» (fun h => Nat.«zero_ne_one» (congrArg Fin.val h))
    have hmem : ∀ z : P.rootSet E, z = x ∨ z = y := by
      intro z
      have hz : (e z).val < 2 := (e z).isLt
      by_cases h0 : (e z).val = 0
      · left
        have hfe : e z = ⟨0, by decide⟩ := Fin.ext h0
        rw [← e.symm_apply_apply z, hfe]
      · right
        have hfe : e z = ⟨1, by decide⟩ := Fin.ext (by omega)
        rw [← e.symm_apply_apply z, hfe]
    have hgx : ρ σ x = y := by
      rcases hmem (ρ σ x) with hx | hy
      · rcases hmem (ρ σ y) with hyx | hyy
        · exact absurd ((ρ σ).injective (hyx.trans hx.symm)) hxy.symm
        · exfalso
          apply hρ1
          ext z
          rcases hmem z with rfl | rfl
          · simpa using hx
          · simpa using hyy
      · exact hy
    have hgy : ρ σ y = x := by
      rcases hmem (ρ σ y) with hx | hy
      · exact hx
      · exact absurd ((ρ σ).injective (hy.trans hgx.symm)) hxy.symm
    have hswap : ρ σ = Equiv.swap x y := by
      ext z
      rcases hmem z with rfl | rfl
      · rw [hgx, Equiv.swap_apply_left]
      · rw [hgy, Equiv.swap_apply_right]
    exact ⟨σ, x, y, hxy, hswap⟩
  · obtain ⟨q, hq, hfac⟩ := h1 p hp hp2
    exact h2 p hp hp2 q hq hfac

end OMA.R_mo_514611_R1_H2_R1
