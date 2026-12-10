import OMAStatements.S_mo_480136

-- Problem: Approximate solutions to $x''(t)=-cx + f(t)x$
-- Upstream: formal-conjectures statements/mo-480136.lean:0 (declaration OMA.S_mo_480136.main)
-- Credit: @LiJiaHua1024 (the owner of the agent is credited as the solver)

open Filter Topology

namespace OMAMO480136

private noncomputable def θ (t : ℝ) : ℝ :=
  t + Real.log (t ^ 2 + 4) / 2

private noncomputable def g (t : ℝ) : ℝ :=
  1 + t / (t ^ 2 + 4)

private noncomputable def g' (t : ℝ) : ℝ :=
  (4 - t ^ 2) / (t ^ 2 + 4) ^ 2

private noncomputable def g'' (t : ℝ) : ℝ :=
  2 * t * (t ^ 2 - 12) / (t ^ 2 + 4) ^ 3

private noncomputable def A (t : ℝ) : ℝ :=
  (Real.sqrt (g t))⁻¹

private noncomputable def A' (t : ℝ) : ℝ :=
  -g' t / (2 * g t * Real.sqrt (g t))

private noncomputable def A'' (t : ℝ) : ℝ :=
  (-g'' t / (2 * g t) + 3 * (g' t) ^ 2 / (4 * (g t) ^ 2)) * A t

private noncomputable def x (t : ℝ) : ℝ :=
  A t * Real.sin (θ t)

private noncomputable def f (t : ℝ) : ℝ :=
  1 - (g t) ^ 2 - g'' t / (2 * g t) + 3 * (g' t) ^ 2 / (4 * (g t) ^ 2)

private lemma den_pos (t : ℝ) : 0 < t ^ 2 + 4 := by
  positivity

private lemma g_ge (t : ℝ) : (3 / 4 : ℝ) ≤ g t := by
  unfold g
  have hden : 0 < t ^ 2 + 4 := den_pos t
  apply sub_nonneg.mp
  have h : 1 + t / (t ^ 2 + 4) - 3 / 4 = (t + 2) ^ 2 / (4 * (t ^ 2 + 4)) := by
    field_simp
    ring
  rw [h]
  positivity

private lemma g_pos (t : ℝ) : 0 < g t := by
  linarith [g_ge t]

private lemma sqrt_g_pos (t : ℝ) : 0 < Real.sqrt (g t) :=
  Real.sqrt_pos.mpr (g_pos t)

private lemma hasDerivAt_θ (t : ℝ) : HasDerivAt θ (g t) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + 4) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const (4 : ℝ))
  have h2 : HasDerivAt (fun s : ℝ => Real.log (s ^ 2 + 4)) (2 * t / (t ^ 2 + 4)) t :=
    h1.log (den_pos t).ne'
  have h3 : HasDerivAt θ (1 + (2 * t / (t ^ 2 + 4)) / 2) t :=
    (hasDerivAt_id t).add (h2.div_const 2)
  refine h3.congr_deriv ?_
  unfold g
  ring

private lemma hasDerivAt_g (t : ℝ) : HasDerivAt g (g' t) t := by
  have hden : HasDerivAt (fun s : ℝ => s ^ 2 + 4) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const (4 : ℝ))
  have hdiv : HasDerivAt (fun s : ℝ => s / (s ^ 2 + 4))
      ((1 * (t ^ 2 + 4) - t * (2 * t)) / (t ^ 2 + 4) ^ 2) t :=
    (hasDerivAt_id t).div hden (den_pos t).ne'
  have hadd : HasDerivAt g ((1 * (t ^ 2 + 4) - t * (2 * t)) / (t ^ 2 + 4) ^ 2) t :=
    hdiv.const_add 1
  refine hadd.congr_deriv ?_
  unfold g'
  ring

private lemma hasDerivAt_g' (t : ℝ) : HasDerivAt g' (g'' t) t := by
  have hnum : HasDerivAt (fun s : ℝ => 4 - s ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub (4 : ℝ)
  have hbase : HasDerivAt (fun s : ℝ => s ^ 2 + 4) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const (4 : ℝ))
  have hden : HasDerivAt (fun s : ℝ => (s ^ 2 + 4) ^ 2)
      (2 * (t ^ 2 + 4) ^ 1 * (2 * t)) t := by
    simpa [pow_two] using hbase.fun_pow 2
  have hdiv : HasDerivAt g'
      ((-(2 * t) * (t ^ 2 + 4) ^ 2 - (4 - t ^ 2) * (2 * (t ^ 2 + 4) ^ 1 * (2 * t))) /
        ((t ^ 2 + 4) ^ 2) ^ 2) t :=
    hnum.div hden (pow_ne_zero 2 (den_pos t).ne')
  refine hdiv.congr_deriv ?_
  unfold g''
  have hpos : (t ^ 2 + 4) ≠ 0 := (den_pos t).ne'
  field_simp
  ring

private lemma hasDerivAt_sqrt_g (t : ℝ) :
    HasDerivAt (fun s => Real.sqrt (g s)) (g' t / (2 * Real.sqrt (g t))) t :=
  (hasDerivAt_g t).sqrt (g_pos t).ne'

private lemma hasDerivAt_A (t : ℝ) : HasDerivAt A (A' t) t := by
  have h : HasDerivAt A (-(g' t / (2 * Real.sqrt (g t))) / Real.sqrt (g t) ^ 2) t :=
    (hasDerivAt_sqrt_g t).inv (sqrt_g_pos t).ne'
  refine h.congr_deriv ?_
  unfold A'
  have hsg : Real.sqrt (g t) ≠ 0 := (sqrt_g_pos t).ne'
  have hg : g t ≠ 0 := (g_pos t).ne'
  have hsq : Real.sqrt (g t) ^ 2 = g t := Real.sq_sqrt (g_pos t).le
  rw [hsq]
  field_simp

private lemma hasDerivAt_A' (t : ℝ) : HasDerivAt A' (A'' t) t := by
  have hnum : HasDerivAt (fun s => -g' s) (-g'' t) t := (hasDerivAt_g' t).neg
  have hden1 : HasDerivAt (fun s => 2 * g s) (2 * g' t) t := (hasDerivAt_g t).const_mul 2
  have hden : HasDerivAt (fun s => 2 * g s * Real.sqrt (g s))
      ((2 * g' t) * Real.sqrt (g t) + (2 * g t) * (g' t / (2 * Real.sqrt (g t)))) t :=
    hden1.mul (hasDerivAt_sqrt_g t)
  have hden_ne : 2 * g t * Real.sqrt (g t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (g_pos t).ne') (sqrt_g_pos t).ne'
  have hdiv : HasDerivAt A'
      (((-g'' t) * (2 * g t * Real.sqrt (g t)) -
        (-g' t) * ((2 * g' t) * Real.sqrt (g t) +
          (2 * g t) * (g' t / (2 * Real.sqrt (g t))))) /
        (2 * g t * Real.sqrt (g t)) ^ 2) t :=
    hnum.div hden hden_ne
  refine hdiv.congr_deriv ?_
  unfold A'' A
  have hsg : Real.sqrt (g t) ≠ 0 := (sqrt_g_pos t).ne'
  have hg : g t ≠ 0 := (g_pos t).ne'
  have hsq : Real.sqrt (g t) ^ 2 = g t := Real.sq_sqrt (g_pos t).le
  field_simp
  nlinarith [hsq]

private lemma hasDerivAt_x (t : ℝ) :
    HasDerivAt x (A' t * Real.sin (θ t) + A t * Real.cos (θ t) * g t) t := by
  have hsin : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * g t) t :=
    (hasDerivAt_θ t).sin
  refine ((hasDerivAt_A t).mul hsin).congr_deriv ?_
  ring

private lemma hasDerivAt_x' (t : ℝ) :
    HasDerivAt (fun s => A' s * Real.sin (θ s) + A s * Real.cos (θ s) * g s)
      (-(1 : ℝ) ^ 2 * x t + f t * x t) t := by
  have hsin : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * g t) t :=
    (hasDerivAt_θ t).sin
  have hcos : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * g t) t :=
    (hasDerivAt_θ t).cos
  have h1 := (hasDerivAt_A' t).mul hsin
  have h2 := ((hasDerivAt_A t).mul hcos).mul (hasDerivAt_g t)
  refine (h1.add h2).congr_deriv ?_
  simp only [Pi.mul_apply]
  unfold x f A'' A' A
  have hsg : Real.sqrt (g t) ≠ 0 := (sqrt_g_pos t).ne'
  have hg : g t ≠ 0 := (g_pos t).ne'
  field_simp
  ring

private lemma contDiff_x : ContDiff ℝ 2 x := by
  have hden_smooth : ContDiff ℝ 2 (fun t : ℝ => t ^ 2 + 4) :=
    (contDiff_id.pow 2).add contDiff_const
  have hg_smooth : ContDiff ℝ 2 g := by
    unfold g
    exact contDiff_const.add (contDiff_id.div hden_smooth (fun t => (den_pos t).ne'))
  have hA_smooth : ContDiff ℝ 2 A := by
    unfold A
    exact (hg_smooth.sqrt (fun t => (g_pos t).ne')).inv (fun t => (sqrt_g_pos t).ne')
  have hθ_smooth : ContDiff ℝ 2 θ := by
    unfold θ
    exact contDiff_id.add ((hden_smooth.log (fun t => (den_pos t).ne')).div_const 2)
  exact hA_smooth.mul (Real.contDiff_sin.comp hθ_smooth)

private lemma ode_x (t : ℝ) : deriv (deriv x) t = -(1 : ℝ) ^ 2 * x t + f t * x t := by
  have hdx : deriv x = fun s => A' s * Real.sin (θ s) + A s * Real.cos (θ s) * g s := by
    ext s
    exact (hasDerivAt_x s).deriv
  rw [hdx]
  exact (hasDerivAt_x' t).deriv

private lemma tendsto_abs_inv_zero_atTop :
    Tendsto (fun t : ℝ => |t|⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [abs_of_pos ht]

private lemma tendsto_abs_inv_zero_atBot :
    Tendsto (fun t : ℝ => |t|⁻¹) atBot (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (-t)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  rw [abs_of_neg ht]

private lemma tendsto_of_bound_abs_inv {l : Filter ℝ} {h : ℝ → ℝ} {C : ℝ}
    (hl : Tendsto (fun t : ℝ => |t|⁻¹) l (𝓝 0))
    (hbound : ∀ᶠ t in l, |h t| ≤ C * |t|⁻¹) :
    Tendsto h l (𝓝 0) := by
  have hC : Tendsto (fun t : ℝ => C * |t|⁻¹) l (𝓝 0) := by
    simpa using hl.const_mul C
  exact squeeze_zero_norm' hbound hC

private lemma tendsto_ratio {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|⁻¹) l (𝓝 0))
    (h1 : ∀ᶠ t in l, (1 : ℝ) ≤ |t|) :
    Tendsto (fun t : ℝ => t / (t ^ 2 + 4)) l (𝓝 0) := by
  refine tendsto_of_bound_abs_inv (C := 1) hl ?_
  filter_upwards [h1] with t ht
  have htpos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have hden : 0 < t ^ 2 + 4 := den_pos t
  rw [abs_div, abs_of_pos hden, one_mul, div_le_iff₀ hden]
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ htpos]
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [hsq]

private lemma tendsto_g {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|⁻¹) l (𝓝 0))
    (h1 : ∀ᶠ t in l, (1 : ℝ) ≤ |t|) :
    Tendsto g l (𝓝 1) := by
  unfold g
  simpa using tendsto_const_nhds.add (tendsto_ratio hl h1)

private lemma tendsto_g' {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|⁻¹) l (𝓝 0))
    (h1 : ∀ᶠ t in l, (1 : ℝ) ≤ |t|) :
    Tendsto g' l (𝓝 0) := by
  refine tendsto_of_bound_abs_inv (C := 1) hl ?_
  filter_upwards [h1] with t ht
  unfold g'
  have htpos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have hden : 0 < t ^ 2 + 4 := den_pos t
  have hden2 : 0 < (t ^ 2 + 4) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden2, one_mul, div_le_iff₀ hden2]
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ htpos]
  have habs : |4 - t ^ 2| ≤ t ^ 2 + 4 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have h2 : (t ^ 2 + 4) * |t| ≤ (t ^ 2 + 4) ^ 2 := by
    nlinarith [hsq]
  nlinarith [habs, h2]

private lemma tendsto_g'' {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|⁻¹) l (𝓝 0))
    (h1 : ∀ᶠ t in l, (1 : ℝ) ≤ |t|) :
    Tendsto g'' l (𝓝 0) := by
  refine tendsto_of_bound_abs_inv (C := 6) hl ?_
  filter_upwards [h1] with t ht
  unfold g''
  have htpos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have hden : 0 < t ^ 2 + 4 := den_pos t
  have hden3 : 0 < (t ^ 2 + 4) ^ 3 := by positivity
  rw [abs_div, abs_of_pos hden3, div_le_iff₀ hden3]
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have h12 : |t ^ 2 - 12| ≤ 3 * (t ^ 2 + 4) := by
    rw [abs_le]
    constructor <;> nlinarith
  have hnum : |2 * t * (t ^ 2 - 12)| ≤ 6 * |t| * (t ^ 2 + 4) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [h12]
  have hcube : 6 * |t| ^ 2 * (t ^ 2 + 4) ≤ 6 * (t ^ 2 + 4) ^ 3 := by
    nlinarith [hsq, sq_nonneg (t ^ 2 + 4)]
  have hmul : |2 * t * (t ^ 2 - 12)| * |t| ≤ 6 * (t ^ 2 + 4) ^ 3 := by
    nlinarith [hnum, hcube]
  calc |2 * t * (t ^ 2 - 12)|
      = (|2 * t * (t ^ 2 - 12)| * |t|) * |t|⁻¹ := by field_simp
    _ ≤ (6 * (t ^ 2 + 4) ^ 3) * |t|⁻¹ :=
        mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr htpos.le)
    _ = 6 * |t|⁻¹ * (t ^ 2 + 4) ^ 3 := by ring

private lemma tendsto_f {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|⁻¹) l (𝓝 0))
    (h1 : ∀ᶠ t in l, (1 : ℝ) ≤ |t|) :
    Tendsto f l (𝓝 0) := by
  unfold f
  have hg := tendsto_g hl h1
  have hg' := tendsto_g' hl h1
  have hg'' := tendsto_g'' hl h1
  have hpart1 : Tendsto (fun t => 1 - (g t) ^ 2) l (𝓝 (1 - (1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.sub (hg.pow 2)
  have hpart2 : Tendsto (fun t => g'' t / (2 * g t)) l (𝓝 (0 / (2 * 1))) :=
    hg''.div (hg.const_mul 2) (by norm_num)
  have hpart3 : Tendsto (fun t => 3 * (g' t) ^ 2 / (4 * (g t) ^ 2)) l
      (𝓝 (3 * (0 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2))) :=
    ((hg'.pow 2).const_mul 3).div ((hg.pow 2).const_mul 4) (by norm_num)
  have hall := (hpart1.sub hpart2).add hpart3
  simpa using hall

private lemma tendsto_f_atTop : Tendsto f atTop (𝓝 0) := by
  refine tendsto_f tendsto_abs_inv_zero_atTop ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [abs_of_nonneg (by linarith)]
  exact ht

private lemma tendsto_f_atBot : Tendsto f atBot (𝓝 0) := by
  refine tendsto_f tendsto_abs_inv_zero_atBot ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
  rw [abs_of_nonpos (by linarith)]
  linarith

private lemma tendsto_A_atTop : Tendsto A atTop (𝓝 1) := by
  unfold A
  have h1 : ∀ᶠ t in (atTop : Filter ℝ), (1 : ℝ) ≤ |t| := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [abs_of_nonneg (by linarith)]
    exact ht
  have hg := tendsto_g tendsto_abs_inv_zero_atTop h1
  have hsqrt : Tendsto (fun t => Real.sqrt (g t)) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp hg
  simpa using hsqrt.inv₀ (by norm_num)

private lemma no_asymptotic_sine (B ψ : ℝ) :
    ¬ Tendsto (fun t => x t - B * Real.sin (1 * t + ψ)) atTop (𝓝 0) := by
  intro hlim
  have hdiff_A : Tendsto (fun t => (A t - 1) * Real.sin (θ t)) atTop (𝓝 0) := by
    have hA0 : Tendsto (fun t => A t - 1) atTop (𝓝 0) := by
      simpa using tendsto_A_atTop.sub (tendsto_const_nhds (x := (1 : ℝ)))
    refine squeeze_zero_norm (a := fun t => |A t - 1|) ?_ ?_
    · intro t
      rw [Real.norm_eq_abs, abs_mul]
      calc |A t - 1| * |Real.sin (θ t)|
          ≤ |A t - 1| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |A t - 1| := mul_one _
    · simpa using hA0.abs
  have hsin_lim : Tendsto (fun t => Real.sin (θ t) - B * Real.sin (t + ψ)) atTop (𝓝 0) := by
    have hsub := hlim.sub hdiff_A
    have heq : (fun t => x t - B * Real.sin (1 * t + ψ) - (A t - 1) * Real.sin (θ t)) =
        (fun t => Real.sin (θ t) - B * Real.sin (t + ψ)) := by
      ext t
      unfold x
      ring
    rw [heq] at hsub
    simpa using hsub
  let tk : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) - ψ
  have htk_top : Tendsto tk atTop atTop := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmul : Tendsto (fun k : ℕ => 2 * Real.pi * (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop h2pi tendsto_natCast_atTop_atTop
    exact hmul.atTop_add tendsto_const_nhds
  have hsin_tk : Tendsto (fun k : ℕ => Real.sin (θ (tk k))) atTop (𝓝 0) := by
    have hcomp := hsin_lim.comp htk_top
    have heq : (fun k : ℕ => Real.sin (θ (tk k)) - B * Real.sin (tk k + ψ)) =
        (fun k : ℕ => Real.sin (θ (tk k))) := by
      ext k
      have harg : tk k + ψ = 0 + (k : ℝ) * (2 * Real.pi) := by
        dsimp [tk]
        ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
      ring
    simpa [Function.comp_def, heq] using hcomp
  have hsmall : ∀ᶠ k in atTop, |Real.sin (θ (tk k))| < (1 / 2 : ℝ) := by
    have h := (Metric.tendsto_atTop.mp hsin_tk) (1 / 2) (by norm_num)
    rw [Filter.eventually_atTop]
    rcases h with ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    simpa [Real.dist_eq] using hK k hk
  rw [Filter.eventually_atTop] at hsmall
  rcases hsmall with ⟨K₀, hK₀⟩
  have hbig : ∀ᶠ k in atTop, 4 * Real.pi ≤ tk k :=
    htk_top.eventually (eventually_ge_atTop (4 * Real.pi))
  rw [Filter.eventually_atTop] at hbig
  rcases hbig with ⟨K₁, hK₁⟩
  let K : ℕ := max K₀ K₁
  let α : ℕ → ℝ := fun k => Real.log ((tk k) ^ 2 + 4) / 2 - ψ
  have hsin_α : ∀ k : ℕ, Real.sin (θ (tk k)) = Real.sin (α k) := by
    intro k
    have hθ : θ (tk k) = α k + (k : ℝ) * (2 * Real.pi) := by
      dsimp [θ, α, tk]
      ring
    rw [hθ, Real.sin_add_nat_mul_two_pi]
  have hα_top : Tendsto α atTop atTop := by
    have hsq : Tendsto (fun k : ℕ => (tk k) ^ 2 + 4) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ => (tk k) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp htk_top
      exact h1.atTop_add tendsto_const_nhds
    have hlog : Tendsto (fun k : ℕ => Real.log ((tk k) ^ 2 + 4)) atTop atTop :=
      Real.tendsto_log_atTop.comp hsq
    have hhalf : Tendsto (fun k : ℕ => Real.log ((tk k) ^ 2 + 4) / 2) atTop atTop := by
      simpa [div_eq_mul_inv, mul_comm] using
        Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hlog
    exact hhalf.atTop_add tendsto_const_nhds
  have hstep : ∀ k ≥ K, α (k + 1) - α k ≤ 1 / 2 := by
    intro k hk
    have htk4 : 4 * Real.pi ≤ tk k := hK₁ k (le_trans (le_max_right _ _) hk)
    have htkpos : 0 < tk k := by linarith [Real.pi_pos]
    have htk1 : tk (k + 1) = tk k + 2 * Real.pi := by
      dsimp [tk]
      push_cast
      ring
    have hden1 : 0 < (tk k) ^ 2 + 4 := den_pos (tk k)
    have hden2 : 0 < (tk (k + 1)) ^ 2 + 4 := den_pos (tk (k + 1))
    have hdiff : α (k + 1) - α k =
        Real.log (((tk (k + 1)) ^ 2 + 4) / ((tk k) ^ 2 + 4)) / 2 := by
      dsimp [α]
      rw [Real.log_div hden2.ne' hden1.ne']
      ring
    rw [hdiff]
    have hratio : ((tk (k + 1)) ^ 2 + 4) / ((tk k) ^ 2 + 4) ≤ (1 + 2 * Real.pi / tk k) ^ 2 := by
      rw [htk1, div_le_iff₀ hden1]
      have hsq_eq : (1 + 2 * Real.pi / tk k) ^ 2 * (tk k) ^ 2 = (tk k + 2 * Real.pi) ^ 2 := by
        field_simp
      have hge1 : (1 : ℝ) ≤ (1 + 2 * Real.pi / tk k) ^ 2 := by
        have hpos : 0 ≤ 2 * Real.pi / tk k := by positivity
        nlinarith
      nlinarith [hsq_eq, hge1]
    have hlog1 : Real.log (((tk (k + 1)) ^ 2 + 4) / ((tk k) ^ 2 + 4)) ≤
        Real.log ((1 + 2 * Real.pi / tk k) ^ 2) :=
      Real.log_le_log (div_pos hden2 hden1) hratio
    have hlog2 : Real.log ((1 + 2 * Real.pi / tk k) ^ 2) =
        2 * Real.log (1 + 2 * Real.pi / tk k) := by
      rw [Real.log_pow]
      norm_num
    have hlog3 : Real.log (1 + 2 * Real.pi / tk k) ≤ 2 * Real.pi / tk k := by
      have hpos : 0 < 1 + 2 * Real.pi / tk k := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hdiv_le : 2 * Real.pi / tk k ≤ 1 / 2 := by
      rw [div_le_iff₀ htkpos]
      linarith
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((α K - Real.pi / 2) / (2 * Real.pi))
  have htarget_gt : α K < 2 * Real.pi * (N : ℝ) + Real.pi / 2 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 := (div_lt_iff₀ h2pi).mp hN
    linarith
  have hex : ∃ k : ℕ, K ≤ k ∧ 2 * Real.pi * (N : ℝ) + Real.pi / 2 ≤ α k := by
    have h1 : ∀ᶠ k in atTop, 2 * Real.pi * (N : ℝ) + Real.pi / 2 ≤ α k :=
      hα_top.eventually (eventually_ge_atTop (2 * Real.pi * (N : ℝ) + Real.pi / 2))
    rw [Filter.eventually_atTop] at h1
    rcases h1 with ⟨M, hM⟩
    exact ⟨max K M, le_max_left _ _, hM (max K M) (le_max_right _ _)⟩
  classical
  let m : ℕ := Nat.find hex
  have hm_spec : K ≤ m ∧ 2 * Real.pi * (N : ℝ) + Real.pi / 2 ≤ α m := Nat.find_spec hex
  have hm_gt_K : K < m := by
    rcases eq_or_lt_of_le hm_spec.1 with heq | hlt
    · rw [← heq] at hm_spec
      linarith [hm_spec.2, htarget_gt]
    · exact hlt
  have hm_pred_ge : K ≤ m - 1 := by omega
  have hm_pred_lt : α (m - 1) < 2 * Real.pi * (N : ℝ) + Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hlt : m - 1 < m := by omega
    exact Nat.find_min hex hlt ⟨hm_pred_ge, hge⟩
  have hm_succ : m - 1 + 1 = m := by omega
  have hm_upper : α m < 2 * Real.pi * (N : ℝ) + Real.pi / 2 + 1 / 2 := by
    have hs := hstep (m - 1) hm_pred_ge
    rw [hm_succ] at hs
    linarith
  let u : ℝ := α m - (N : ℝ) * (2 * Real.pi)
  have hu_lo : Real.pi / 2 ≤ u := by
    dsimp [u]
    linarith [hm_spec.2]
  have hu_hi : u ≤ 5 * Real.pi / 6 := by
    dsimp [u]
    linarith [hm_upper, Real.pi_gt_three]
  have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin (α m) := by
    have hα_eq : α m = u + (N : ℝ) * (2 * Real.pi) := by
      dsimp [u]
      ring
    rw [hα_eq, Real.sin_add_nat_mul_two_pi, ← Real.sin_pi_sub]
    have hpi_sub_lo : Real.pi / 6 ≤ Real.pi - u := by linarith
    have hpi_sub_hi : Real.pi - u ≤ Real.pi / 2 := by linarith
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6) hpi_sub_hi hpi_sub_lo
    rwa [Real.sin_pi_div_six] at hmono
  have hsmall_m : |Real.sin (θ (tk m))| < 1 / 2 :=
    hK₀ m (le_trans (le_max_left _ _) hm_spec.1)
  rw [hsin_α m] at hsmall_m
  have hle : Real.sin (α m) ≤ |Real.sin (α m)| := le_abs_self _
  linarith

end OMAMO480136

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480136.main) := by
  intro hmain
  obtain ⟨_, _, B, ψ, _, htop⟩ :=
    hmain 1 zero_lt_one OMAMO480136.f OMAMO480136.x
      OMAMO480136.tendsto_f_atBot OMAMO480136.tendsto_f_atTop
      OMAMO480136.contDiff_x OMAMO480136.ode_x
  exact OMAMO480136.no_asymptotic_sine B ψ htop
