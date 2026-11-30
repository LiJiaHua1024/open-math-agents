import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1
-- Credit: @LiJiaHua1024
--
-- Splits rapid decay of the degree-one exponential theta series near 0⁺ into:
-- H1: Large-argument exponential decay on [1, ∞) (provable from LFunction 0 = 0 and Hasse growth).
-- H2: Small-argument modular reciprocity bound relating θ(x) on (0, 1] to x^(-k) * θ(u / x).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2

open Asymptotics Filter
open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ y : ℝ, 1 ≤ y →
        ‖∑' n : ℕ, (E.LFunction n : ℂ) * (Real.«exp» (-(n * y)) : ℂ)‖ ≤
          C * Real.«exp» (-c * y)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ u A k : ℝ, 0 < u ∧ 0 ≤ A ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 →
        ‖∑' n : ℕ, (E.LFunction n : ℂ) * (Real.«exp» (-(n * x)) : ℂ)‖ ≤
          A * x ^ (-k) *
            ‖∑' n : ℕ, (E.LFunction n : ℂ) * (Real.«exp» (-(n * (u / x))) : ℂ)‖

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _ hd r
  obtain ⟨C, c, hC, hc, hdecay⟩ := h1 K E hd
  obtain ⟨u, A, k, hu, hA, hrec⟩ := h2 K E hd
  have hstep1 :
      (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.«exp» (-(n * x)) : ℂ))
        =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-k) * Real.«exp» (-(c * u) * x ^ (-(1 : ℝ)))) := by
    refine IsBigO.«of_bound» (A * C) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hu)] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2.«le».trans (min_le_left _ _)
    have hxu : x ≤ u := hx.2.«le».trans (min_le_right _ _)
    have hy : 1 ≤ u / x := (one_le_div hx0).mpr hxu
    have h1x := hrec x hx0 hx1
    have h2x := hdecay (u / x) hy
    have hpow_nonneg : 0 ≤ x ^ (-k) := Real.rpow_nonneg hx0.«le» (-k)
    have hexp_eq : -c * (u / x) = -(c * u) * x ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
      ring
    have hnorm : ‖x ^ (-k) * Real.«exp» (-(c * u) * x ^ (-(1 : ℝ)))‖ =
        x ^ (-k) * Real.«exp» (-(c * u) * x ^ (-(1 : ℝ))) := by
      rw [Real.norm_of_nonneg (mul_nonneg hpow_nonneg (Real.«exp_pos» _).«le»)]
    rw [hnorm, ← hexp_eq]
    calc
      ‖∑' n : ℕ, (E.LFunction n : ℂ) * (Real.«exp» (-(n * x)) : ℂ)‖
          ≤ A * x ^ (-k) *
              ‖∑' n : ℕ, (E.LFunction n : ℂ) * (Real.«exp» (-(n * (u / x))) : ℂ)‖ := h1x
      _ ≤ A * x ^ (-k) * (C * Real.«exp» (-c * (u / x))) := by
          exact mul_le_mul_of_nonneg_left h2x (mul_nonneg hA hpow_nonneg)
      _ = A * C * (x ^ (-k) * Real.«exp» (-c * (u / x))) := by ring
  have hstep2 :
      (fun x : ℝ ↦ x ^ (-k) * Real.«exp» (-(c * u) * x ^ (-(1 : ℝ))))
        =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-k) * x ^ (r + k)) :=
    (isBigO_refl (fun x : ℝ ↦ x ^ (-k)) (𝓝[>] 0)).«mul»
      (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2.«exp_neg_rpow_isBigO_rpow»
        (mul_pos hc hu) zero_lt_one (r + k))
  have hstep3 := hstep1.trans hstep2
  refine hstep3.congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ^ (-k) * x ^ (r + k) = x ^ r
  rw [← Real.rpow_add hx]
  congr 1
  ring

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2
