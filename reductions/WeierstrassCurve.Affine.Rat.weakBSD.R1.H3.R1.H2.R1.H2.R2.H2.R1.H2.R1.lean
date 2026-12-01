import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the normalized vertical-ray `Γ₀(N)` weight-2 modularity transformation law for the
`q`-series of a rational elliptic curve into three disjoint reduction-type regimes by `E.«j»`:
- `H1`: extra-automorphism CM curves (`E.«j» = 0 ∨ E.«j» = 1728`).
- `H2`: everywhere potentially good reduction outside `j ∈ {0, 1728}` (`E.«j».den = 1`).
- `H3`: potentially multiplicative reduction at some prime (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-- Normalized vertical-ray modularity transformation law for extra-automorphism CM curves (`j = 0` or `j = 1728`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.«j» = 0 ∨ E.«j» = 1728) →
    ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ, 0 < c → N ∣ c → ∀ a d : ℕ, a < c → d < c → a * d ≡ 1 [MOD c] →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.«exp» (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((c : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.«exp» (2 * Real.pi * Complex.I * n * (((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))

/-- Normalized vertical-ray modularity transformation law for curves with everywhere potentially good reduction outside `j ∈ {0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.«j» ≠ 0 ∧ E.«j» ≠ 1728 ∧ E.«j».den = 1) →
    ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ, 0 < c → N ∣ c → ∀ a d : ℕ, a < c → d < c → a * d ≡ 1 [MOD c] →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.«exp» (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((c : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.«exp» (2 * Real.pi * Complex.I * n * (((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))

/-- Normalized vertical-ray modularity transformation law for curves with potentially multiplicative reduction (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ, 0 < c → N ∣ c → ∀ a d : ℕ, a < c → d < c → a * d ≡ 1 [MOD c] →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.«exp» (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((c : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.«exp» (2 * Real.pi * Complex.I * n * (((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro hcm hgood hmult E _
  by_cases hj0 : E.«j» = 0
  · exact hcm E (Or.inl hj0)
  · by_cases hj1728 : E.«j» = 1728
    · exact hcm E (Or.inr hj1728)
    · by_cases hden : E.«j».den = 1
      · exact hgood E ⟨hj0, hj1728, hden⟩
      · exact hmult E hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1
