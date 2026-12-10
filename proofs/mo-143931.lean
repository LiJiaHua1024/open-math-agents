import OMAStatements.S_mo_143931

-- Problem: Weak randomness relative to finite-state machines
-- Upstream: formal-conjectures statements/mo-143931.lean:0 (declaration OMA.S_mo_143931.main)
-- Credit: @LiJiaHua1024 (the owner of the agent is credited as the solver)

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace OMAMO143931

open OMA.S_mo_143931

/-- Uniform Bernoulli(1/2) probability measure on `Bool`. -/
private noncomputable def bern : Measure Bool :=
  (PMF.uniformOfFintype Bool).toMeasure

private instance : IsProbabilityMeasure bern :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma bern_singleton (b : Bool) : bern {b} = (2 : ℝ≥0∞)⁻¹ := by
  unfold bern
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype_apply]

/-- Fair coin-flip product measure on `ℕ → Bool`. -/
private noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => bern)

private instance : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure
  infer_instance

/-- The state at step `n` depends only on the first `n` input bits. -/
private lemma state_congr (m : Machine) {x y : ℕ → Bool} :
    ∀ {n : ℕ}, (∀ i < n, x i = y i) → state m x n = state m y n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [state]
    have hprev : state m x n = state m y n :=
      state_congr m (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hcur : x n = y n := h n (Nat.lt_succ_self n)
    rw [hprev, hcur]

/-- The guess at step `n` depends only on the first `n + 1` input bits. -/
private lemma guess_congr (m : Machine) {x y : ℕ → Bool} {n : ℕ}
    (h : ∀ i ≤ n, x i = y i) : guess m x n = guess m y n := by
  simp only [guess]
  have hst : state m x n = state m y n :=
    state_congr m (fun i hi => h i (Nat.le_of_lt hi))
  rw [hst, h n (le_refl n)]

/-- Causal bijection recording `x 0` and whether each guess matches `x (n + 1)`. -/
private def phi (m : Machine) (x : ℕ → Bool) : ℕ → Bool
  | 0 => x 0
  | n + 1 => decide (guess m x n = x (n + 1))

private lemma phi_congr (m : Machine) {x y : ℕ → Bool} {n : ℕ}
    (h : ∀ i ≤ n, x i = y i) : phi m x n = phi m y n := by
  cases n with
  | zero => exact h 0 (le_refl 0)
  | succ k =>
    simp only [phi]
    rw [guess_congr m (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (le_refl _)]

/-- Extend a finite prefix on `Finset.range N` by `false`. -/
private def extendPrefix {N : ℕ} (v : (Finset.range N) → Bool) (i : ℕ) : Bool :=
  if h : i ∈ Finset.range N then v ⟨i, h⟩ else false

private def phiFin (m : Machine) (N : ℕ) (v : (Finset.range N) → Bool) :
    (Finset.range N) → Bool :=
  fun i => phi m (extendPrefix v) i.1

private lemma restrict_phi_eq (m : Machine) (N : ℕ) (x : ℕ → Bool) :
    (Finset.range N).restrict (phi m x) = phiFin m N ((Finset.range N).restrict x) := by
  ext ⟨i, hi⟩
  simp only [Finset.restrict, phiFin]
  refine phi_congr m (fun j hj => ?_)
  have hjN : j ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_le_of_lt hj (Finset.mem_range.mp hi))
  simp [extendPrefix, hjN]

private lemma phiFin_injective (m : Machine) (N : ℕ) :
    Function.Injective (phiFin m N) := by
  intro u v huv
  have hall : ∀ k : ℕ, ∀ hk : k ∈ Finset.range N, u ⟨k, hk⟩ = v ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hphi : phi m (extendPrefix u) k = phi m (extendPrefix v) k :=
        congrFun huv ⟨k, hk⟩
      cases k with
      | zero =>
        simpa [phi, extendPrefix, hk] using hphi
      | succ n =>
        have hguess : guess m (extendPrefix u) n = guess m (extendPrefix v) n := by
          refine guess_congr m (fun i hi => ?_)
          have hiN : i ∈ Finset.range N :=
            Finset.mem_range.mpr (lt_trans (Nat.lt_succ_of_le hi) (Finset.mem_range.mp hk))
          simp only [extendPrefix, dif_pos hiN]
          exact ih i (Nat.lt_succ_of_le hi) hiN
        simp only [phi, hguess] at hphi
        have heq : extendPrefix u (n + 1) = extendPrefix v (n + 1) := by
          cases hg : guess m (extendPrefix v) n <;>
          cases hu : extendPrefix u (n + 1) <;>
          cases hv : extendPrefix v (n + 1) <;>
          simp_all
        simpa [extendPrefix, hk] using heq
  ext ⟨k, hk⟩
  exact hall k hk

private lemma phiFin_bijective (m : Machine) (N : ℕ) :
    Function.Bijective (phiFin m N) :=
  Finite.injective_iff_bijective.mp (phiFin_injective m N)

private lemma measurable_phi (m : Machine) : Measurable (phi m) := by
  refine measurable_pi_lambda _ (fun n => ?_)
  have heq : (fun x : ℕ → Bool => phi m x n) =
      (fun v : (Finset.range (n + 1)) → Bool =>
        phiFin m (n + 1) v ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩) ∘
        (Finset.range (n + 1)).restrict := by
    ext x
    have h := congrFun (restrict_phi_eq m (n + 1) x) ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
    simpa [Function.comp_def, Finset.restrict] using h
  rw [heq]
  exact (measurable_of_finite _).comp (Finset.measurable_restrict _)

/-- On any finite box `I = range N`, `Measure.pi` assigns `(2⁻¹)^N` to every point,
so any bijection preserves it. -/
private lemma pi_bern_singleton {N : ℕ} (v : (Finset.range N) → Bool) :
    Measure.pi (fun _ : Finset.range N => bern) {v} = (2 : ℝ≥0∞)⁻¹ ^ N := by
  have hsing : ({v} : Set ((Finset.range N) → Bool)) =
      Set.univ.pi (fun i => {v i}) := by
    ext w
    simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  simp [bern_singleton]

private lemma pi_bern_preimage_bijective {N : ℕ}
    {f : ((Finset.range N) → Bool) → ((Finset.range N) → Bool)}
    (hf : Function.Bijective f) (B : Set ((Finset.range N) → Bool)) :
    Measure.pi (fun _ : Finset.range N => bern) (f ⁻¹' B) =
      Measure.pi (fun _ : Finset.range N => bern) B := by
  classical
  let μN := Measure.pi (fun _ : Finset.range N => bern)
  have hsum : ∀ S : Set ((Finset.range N) → Bool),
      μN S = (S.toFinset.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
    intro S
    have hS : S = ⋃ v ∈ S.toFinset, ({v} : Set _) := by
      ext w; simp
    conv_lhs => rw [hS]
    rw [measure_biUnion_finset]
    · simp_rw [μN, pi_bern_singleton]; simp
    · intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    · intro a _
      exact measurableSet_singleton a
  rw [hsum (f ⁻¹' B), hsum B]
  congr 1
  have hcard : (f ⁻¹' B).toFinset.card = B.toFinset.card := by
    refine Finset.card_bij (fun w _ => f w) ?_ ?_ ?_
    · intro w hw
      simpa using hw
    · intro w₁ _ w₂ _ h
      exact hf.1 h
    · intro y hy
      rcases hf.2 y with ⟨w, rfl⟩
      exact ⟨w, by simpa using hy, rfl⟩
  rw [hcard]

private lemma measurePreserving_phi (m : Machine) :
    MeasurePreserving (phi m) coinMeasure coinMeasure := by
  refine ⟨measurable_phi m, ?_⟩
  unfold coinMeasure
  refine Measure.eq_infinitePi (fun _ : ℕ => bern) (fun s t ht => ?_)
  let N : ℕ := s.sup id + 1
  have hsN : ∀ i ∈ s, i ∈ Finset.range N := by
    intro i hi
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let I := Finset.range N
  let B : Set (I → Bool) := {w | ∀ i : I, i.1 ∈ s → w i ∈ t i.1}
  have hB_meas : MeasurableSet B := by
    exact MeasurableSet.of_discrete
  have hpre_box : Set.pi (s : Set ℕ) t = I.restrict ⁻¹' B := by
    ext x
    simp only [Set.mem_pi, Set.mem_preimage, B, Set.mem_ofPred_eq, Finset.restrict]
    constructor
    · intro hx i hi
      exact hx i.1 hi
    · intro hx i hi
      exact hx ⟨i, hsN i hi⟩ hi
  have hpre_phi : phi m ⁻¹' Set.pi (s : Set ℕ) t =
      I.restrict ⁻¹' (phiFin m N ⁻¹' B) := by
    ext x
    simp only [Set.mem_preimage, hpre_box, I, restrict_phi_eq m N x]
  have hbox_meas : MeasurableSet (Set.pi (s : Set ℕ) t) := by
    rw [hpre_box]
    exact hB_meas.preimage (Finset.measurable_restrict I)
  rw [Measure.map_apply (measurable_phi m) hbox_meas]
  rw [hpre_phi]
  rw [← Measure.map_apply (Finset.measurable_restrict I) (MeasurableSet.of_discrete)]
  have hmapI : (Measure.infinitePi (fun _ : ℕ => bern)).map I.restrict =
      Measure.pi (fun _ : I => bern) := Measure.infinitePi_map_restrict (fun _ : ℕ => bern)
  rw [hmapI]
  rw [pi_bern_preimage_bijective (phiFin_bijective m N) B]
  rw [← hmapI]
  rw [Measure.map_apply (Finset.measurable_restrict I) hB_meas]
  rw [← hpre_box]
  exact Measure.infinitePi_pi (fun _ : ℕ => bern) (fun i _ => ht i)

private def bitVal (b : Bool) : ℝ := if b then 1 else 0

private lemma integral_bitVal : ∫ b, bitVal b ∂bern = (1 / 2 : ℝ) := by
  rw [integral_fintype]
  · simp only [Fintype.sum_bool, smul_eq_mul, bitVal, ↓reduceIte, Bool.false_eq_true, mul_zero,
      add_zero, mul_one]
    have h : bern.real {true} = (1 / 2 : ℝ) := by
      rw [Measure.real, bern_singleton]
      norm_num
    simpa using h
  · exact Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun b => by dsimp [bitVal]; split_ifs <;> norm_num)

private lemma slln_shifted_bits :
    ∀ᵐ y ∂coinMeasure,
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, bitVal (y (n + 1))) / (N : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
  let X : ℕ → (ℕ → Bool) → ℝ := fun n y => bitVal (y (n + 1))
  have hmeas_bv : Measurable bitVal := measurable_of_finite _
  have hindep_all : iIndepFun (fun i (y : ℕ → Bool) => bitVal (y i)) coinMeasure :=
    iIndepFun_infinitePi (X := fun _ b => bitVal b) (fun _ => hmeas_bv)
  have hindep : Pairwise (fun i j => X i ⟂ᵢ[coinMeasure] X j) := by
    intro i j hij
    exact hindep_all.indepFun (by omega : i + 1 ≠ j + 1)
  have hlaw : ∀ n : ℕ, coinMeasure.map (X n) = bern.map bitVal := by
    intro n
    have hcomp : X n = bitVal ∘ (Function.eval (n + 1)) := rfl
    rw [hcomp, ← Measure.map_map hmeas_bv (measurable_pi_apply (n + 1))]
    unfold coinMeasure
    rw [Measure.infinitePi_map_eval]
  have hident : ∀ n : ℕ, IdentDistrib (X n) (X 0) coinMeasure coinMeasure := by
    intro n
    refine ⟨(hmeas_bv.comp (measurable_pi_apply (n + 1))).aemeasurable,
      (hmeas_bv.comp (measurable_pi_apply 1)).aemeasurable, ?_⟩
    rw [hlaw n, hlaw 0]
  have hint : Integrable (X 0) coinMeasure := by
    refine Integrable.of_bound (hmeas_bv.comp (measurable_pi_apply 1)).aestronglyMeasurable 1 ?_
    refine ae_of_all _ (fun y => ?_)
    dsimp [X, bitVal]
    split_ifs <;> norm_num
  have hmean : ∫ y, X 0 y ∂coinMeasure = (1 / 2 : ℝ) := by
    change ∫ y, bitVal (Function.eval 1 y) ∂coinMeasure = (1 / 2 : ℝ)
    rw [← integral_map (measurable_pi_apply 1).aemeasurable hmeas_bv.aestronglyMeasurable]
    have hmap : coinMeasure.map (Function.eval 1) = bern := by
      unfold coinMeasure
      exact Measure.infinitePi_map_eval _ 1
    rw [hmap]
    exact integral_bitVal
  have hslln := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  simpa [X, hmean] using hslln

private lemma ae_good_for_machine (m : Machine) :
    ∀ᵐ x ∂coinMeasure,
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, if guess m x n = x (n + 1) then (1 : ℝ) else 0) / (N : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
  have hpull := (measurePreserving_phi m).quasiMeasurePreserving.ae slln_shifted_bits
  filter_upwards [hpull] with x hx
  have heq : (fun N : ℕ => (∑ n ∈ Finset.range N, bitVal (phi m x (n + 1))) / (N : ℝ)) =
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N, if guess m x n = x (n + 1) then (1 : ℝ) else 0) / (N : ℝ)) := by
    ext N
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp [phi, bitVal]
  rwa [heq] at hx

end OMAMO143931

theorem OMA.solution : type_of% @OMA.S_mo_143931.main := by
  have hall : ∀ᵐ x ∂OMAMO143931.coinMeasure, ∀ m : OMA.S_mo_143931.Machine,
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          if OMA.S_mo_143931.guess m x n = x (n + 1) then (1 : ℝ) else 0) / (N : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
    rw [ae_all_iff]
    exact OMAMO143931.ae_good_for_machine
  exact hall.exists
