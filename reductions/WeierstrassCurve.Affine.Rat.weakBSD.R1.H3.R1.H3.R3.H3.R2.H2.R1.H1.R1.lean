import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R2.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R2.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the geometric-limit statement for the `2 ^ n`-torsion cardinals of
`E.tateShafarevich` into two arithmetic inputs:
- `H1`: eventual stabilization of `Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}`
  for large `n`.
- `H2`: finiteness of `{x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}` for every `n`,
  which ensures the stabilized cardinal is strictly positive so the normalized ratio
  converges to a positive constant with base `l = 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H1_R1

open Filter
open scoped Topology

/-- Eventual stabilization of the `2 ^ n`-torsion cardinal of `E.tateShafarevich`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} =
        Nat.card {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0}

/-- Finiteness of the `2 ^ n`-torsion subset of `E.tateShafarevich` for every `n`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1.H1 := by
  intro hstab hfin E _
  dsimp only
  obtain ⟨N, hN⟩ := hstab E
  haveI : Finite {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} := hfin E N
  haveI : Nonempty {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} :=
    ⟨⟨0, smul_zero (2 ^ N : ℕ)⟩⟩
  have hpos : 0 < Nat.card {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} := Nat.card_pos
  refine ⟨1, (Nat.card {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} : ℝ),
    one_pos, Nat.cast_pos.mpr hpos, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [hN n hn, Nat.cast_one, one_pow, div_one]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H1_R1
