import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Reduces the vertical additive-kernel reflection identity at unit cusps to two analytic
ingredients via Hecke converse Mellin inversion on the strip `-1 < Re(s) < 3`:
- `H1`: absolute convergence of the Dirichlet series at abscissa `2`.
- `H2`: bounded analytic continuation of the completed additive L-function on the
  closed strip `-1 <= Re(s) <= 3` linking the right boundary `Re(s) = 3` at `-u^(-1) / q`
  to the reflected left boundary `Re(s) = -1` at `u / q`.
-/

open Complex Filter Set
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R3

/-- Absolute summability of the L-function Dirichlet series at abscissa `2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Summable fun n : ℕ ↦ ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ (2 : ℝ)

/-- Bounded analytic continuation on the strip `-1 < Re(s) < 3` connecting the completed
additive twist at `-u^(-1) / q` on `Re(s) = 3` to the reflected twist at `u / q` on
`Re(s) = -1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧ ∀ (q : ℕ) [NeZero q], N ∣ q →
      ∀ u : (ZMod q)ˣ,
        ∃ Λ : ℂ → ℂ,
          DiffContOnCl ℂ Λ (Complex.«re» ⁻¹' Set.Ioo (-1 : ℝ) 3) ∧
          (∃ M : ℝ, ∀ s : ℂ, s.«re» ∈ Set.Ioo (-1 : ℝ) 3 → ‖Λ s‖ ≤ M) ∧
          (∀ s : ℂ, s.«re» = 3 →
            Λ s = completedAdditiveL_ex.choose (fun n ↦ (E.LFunction n : ℂ))
              ((((-1 : (ZMod q)ˣ) * u⁻¹).val.val : ℝ) / q) s) ∧
          (∀ s : ℂ, s.«re» = -1 →
            Λ s = -(((q : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 - s) *
              completedAdditiveL_ex.choose (fun n ↦ (E.LFunction n : ℂ))
                ((u.val.val : ℝ) / q) (2 - s))

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 E _
  obtain ⟨N, hN, hcont⟩ := h2 E
  refine ⟨N, hN, ?_⟩
  intro q _ hq
  dsimp only
  intro u t ht
  obtain ⟨Λ, hdc, hbd, her, hel⟩ := hcont q hq u
  have ha0 : ((fun n : ℕ ↦ (E.LFunction n : ℂ)) 0) = 0 := by simp
  have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hqpos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have h23 : (2 : ℝ) - 3 = -1 := by norm_num
  rw [← h23] at hdc hbd hel
  exact additiveKernel_eq_reflectKernel_of_continuation
    (a := fun n ↦ (E.LFunction n : ℂ)) (b := (2 : ℝ))
    (q := (q : ℝ) ^ 2) (σ := (3 : ℝ))
    ha0 (by norm_num) le_rfl (h1 E) hqpos (by norm_num) (by norm_num)
    hdc hbd her hel ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R3
