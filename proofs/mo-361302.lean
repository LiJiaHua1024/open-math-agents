import OMAStatements.S_mo_361302

-- Problem: Conditions for absolute continuity in the Bochner-Schwartz theorem
-- Upstream: formal-conjectures statements/mo-361302.lean:0 (declaration OMA.S_mo_361302.main)
-- Credit: @LiJiaHua1024 (the owner of the agent is credited as the solver)

namespace OMAMO361302

open MeasureTheory FourierTransform
open scoped SchwartzMap RealInnerProductSpace

abbrev E (n : ℕ) := OMA.S_mo_361302.E n

private noncomputable def kernel {n : ℕ} (y x : E n) : ℂ :=
  (Real.fourierChar (-⟪y, x⟫) : ℂ)

private lemma continuous_kernel {n : ℕ} :
    Continuous (fun p : E n × E n => kernel p.1 p.2) := by
  unfold kernel
  have h1 : Continuous (fun p : E n × E n => -⟪p.1, p.2⟫) :=
    continuous_inner.neg
  have h2 : Continuous (fun t : ℝ => (Real.fourierChar t : ℂ)) :=
    continuous_subtype_val.comp Real.continuous_fourierChar
  exact h2.comp h1

private lemma norm_kernel {n : ℕ} (y x : E n) : ‖kernel y x‖ = 1 := by
  unfold kernel
  exact Circle.norm_coe _

private noncomputable def density {n : ℕ} (ν : Measure (E n)) (y : E n) : ℂ :=
  ∫ x, kernel y x ∂ν

private lemma continuous_density {n : ℕ} (ν : Measure (E n)) [IsFiniteMeasure ν] :
    Continuous (density ν) := by
  refine MeasureTheory.continuous_of_dominated
    (F := fun y x => kernel y x) (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro y
    exact (continuous_kernel.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro y
    exact ae_of_all _ (fun x => by rw [norm_kernel])
  · exact integrable_const (1 : ℝ)
  · refine ae_of_all _ (fun x => ?_)
    have h1 : Continuous (fun y : E n => -⟪y, x⟫) := (continuous_id.inner continuous_const).neg
    have h2 : Continuous (fun t : ℝ => (Real.fourierChar t : ℂ)) :=
      continuous_subtype_val.comp Real.continuous_fourierChar
    exact h2.comp h1

private lemma norm_density_le {n : ℕ} (ν : Measure (E n)) [IsFiniteMeasure ν] (y : E n) :
    ‖density ν y‖ ≤ ν.real Set.univ := by
  unfold density
  calc ‖∫ x, kernel y x ∂ν‖
    _ ≤ ∫ x, ‖kernel y x‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ _x, (1 : ℝ) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun x => norm_kernel y x)
    _ = ν.real Set.univ := by simp

private lemma fourier_integral_eq {n : ℕ} (ν : Measure (E n)) [IsFiniteMeasure ν]
    (φ : SchwartzMap (E n) ℂ) :
    (∫ x, (𝓕 φ) x ∂ν) = ∫ y, φ y * density ν y := by
  have hF : ∀ x : E n, (𝓕 φ) x = ∫ y, kernel y x * φ y := by
    intro x
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    rfl
  simp_rw [hF]
  have hint : Integrable (Function.uncurry (fun x y : E n => kernel y x * φ y))
      (ν.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry (fun x y : E n => kernel y x * φ y)) (ν.prod volume) := by
      have hc : Continuous (fun p : E n × E n => kernel p.2 p.1 * φ p.2) :=
        (continuous_kernel.comp continuous_swap).mul (φ.continuous.comp continuous_snd)
      exact hc.aestronglyMeasurable
    have hdom : Integrable (fun p : E n × E n => (1 : ℝ) * ‖φ p.2‖) (ν.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod φ.integrable.norm
    refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
    simp [Function.uncurry, norm_kernel]
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  calc ∫ x, kernel y x * φ y ∂ν
    _ = ∫ x, φ y * kernel y x ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    _ = φ y * ∫ x, kernel y x ∂ν := integral_const_mul _ _
    _ = φ y * density ν y := rfl

end OMAMO361302

theorem OMA.solution : type_of% @OMA.S_mo_361302.main := by
  intro n _ ν _
  exact ⟨OMAMO361302.density ν, OMAMO361302.continuous_density ν,
    OMAMO361302.norm_density_le ν, OMAMO361302.fourier_integral_eq ν⟩
