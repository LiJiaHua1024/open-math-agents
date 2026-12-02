import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1
-- Credit: @LiJiaHua1024

/-!
Splits the local Euler factor trichotomy for the Hasse-Weil L-function of an
elliptic curve over Q into the three classical residue-characteristic regimes:
- `H1`: characteristic `p = 2` (wild reduction, general Weierstrass equations).
- `H2`: characteristic `p = 3` (wild reduction, characteristic-3 models).
- `H3`: odd primes `p ≥ 5` (tame characteristic, minimal short Weierstrass models).
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1

/-- Local Euler factor trichotomy at the prime `p = 2`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (p : ℕ), p = 2 →
    (∃ (F : Type) (_ : Field F) (_ : Finite F) (W : WeierstrassCurve F),
      W.IsElliptic ∧ Nat.card F = p ∧
      E.LFunction p = (p : ℤ) + 1 - (Nat.card W.«toAffine».Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)) ∨
    ((∀ k : ℕ, E.LFunction (p ^ (k + 1)) = E.LFunction p * E.LFunction (p ^ k)) ∧
      |E.LFunction p| ≤ 1)

/-- Local Euler factor trichotomy at the prime `p = 3`. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (p : ℕ), p = 3 →
    (∃ (F : Type) (_ : Field F) (_ : Finite F) (W : WeierstrassCurve F),
      W.IsElliptic ∧ Nat.card F = p ∧
      E.LFunction p = (p : ℤ) + 1 - (Nat.card W.«toAffine».Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)) ∨
    ((∀ k : ℕ, E.LFunction (p ^ (k + 1)) = E.LFunction p * E.LFunction (p ^ k)) ∧
      |E.LFunction p| ≤ 1)

/-- Local Euler factor trichotomy at primes `p ≥ 5`. -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime → 5 ≤ p →
    (∃ (F : Type) (_ : Field F) (_ : Finite F) (W : WeierstrassCurve F),
      W.IsElliptic ∧ Nat.card F = p ∧
      E.LFunction p = (p : ℤ) + 1 - (Nat.card W.«toAffine».Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)) ∨
    ((∀ k : ℕ, E.LFunction (p ^ (k + 1)) = E.LFunction p * E.LFunction (p ^ k)) ∧
      |E.LFunction p| ≤ 1)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro h2 h3 h5 E _ p hp
  by_cases hp2 : p = 2
  · exact h2 E p hp2
  · by_cases hp3 : p = 3
    · exact h3 E p hp3
    · have hge2 : 2 ≤ p := hp.two_le
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      exact h5 E p hp (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1
