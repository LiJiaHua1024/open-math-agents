import OMAStatements.S_mo_464666

-- Problem: Localizations that are endofunctors
-- Upstream: formal-conjectures statements/mo-464666.lean:0 (declaration OMA.S_mo_464666.main)
-- Credit: @LiJiaHua1024 (the owner of the agent is credited as the solver)

namespace OMAMO464666

open CategoryTheory

private lemma predMono : Monotone (fun n : ℕ => n - 1) :=
  fun _ _ h => Nat.sub_le_sub_right h 1

private lemma succMono : Monotone (fun n : ℕ => n + 1) :=
  fun _ _ h => Nat.succ_le_succ h

private def F : ℕ ⥤ ℕ := predMono.functor
private def G : ℕ ⥤ ℕ := succMono.functor

private lemma gc : GaloisConnection (fun n : ℕ => n - 1) (fun n : ℕ => n + 1) := by
  intro n m
  dsimp only
  omega

private def adj : F ⊣ G := gc.adjunction

private instance : G.Full where
  map_surjective f :=
    ⟨homOfLE (Nat.succ_le_succ_iff.mp (leOfHom f)), Subsingleton.elim _ _⟩

private instance : G.Faithful where
  map_injective _ := Subsingleton.elim _ _

private lemma F_isLocalization :
    F.IsLocalization ((MorphismProperty.isomorphisms ℕ).inverseImage F) :=
  adj.isLocalization

private lemma F_not_isEquivalence : ¬ F.IsEquivalence := by
  intro hEq
  let f : (0 : ℕ) ⟶ (1 : ℕ) := homOfLE (Nat.zero_le 1)
  have hf : IsIso (F.map f) :=
    ⟨⟨homOfLE (by decide : F.obj 1 ≤ F.obj 0), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have hIso : IsIso f := isIso_of_reflects_iso f F
  have hle : (1 : ℕ) ≤ 0 := leOfHom (inv f)
  omega

end OMAMO464666

theorem OMA.solution : type_of% @OMA.S_mo_464666.main :=
  ⟨OMAMO464666.F, OMAMO464666.F_isLocalization, OMAMO464666.F_not_isEquivalence⟩
