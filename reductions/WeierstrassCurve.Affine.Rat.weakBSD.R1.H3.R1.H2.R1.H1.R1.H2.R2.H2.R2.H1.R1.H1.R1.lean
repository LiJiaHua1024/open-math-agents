import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Reduces global invariance of `WeierstrassCurve.LFunction` under admissible rational changes
of variables to two local-global ingredients:
- `H1`: multiplicativity of `E.LFunction` as an arithmetic function on `ℕ`.
- `H2`: invariance of `E.LFunction` at every prime power `p ^ k` (`k > 0`) under any
  `C : VariableChange ℚ`.
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1

/-- The Hasse-Weil L-function of an elliptic curve over `ℚ` is multiplicative. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.LFunction.IsMultiplicative

/-- The Hasse-Weil L-function is invariant at prime powers under admissible rational
variable changes. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : VariableChange ℚ) (p k : ℕ),
    p.Prime → 0 < k → (C • E).LFunction (p ^ k) = E.LFunction (p ^ k)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1.H1 := by
  intro h1 h2 E _ C
  have hE : E.LFunction.IsMultiplicative := h1 E
  have hCE : (C • E).LFunction.IsMultiplicative := h1 (C • E)
  apply ArithmeticFunction.ext
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    rw [ArithmeticFunction.map_zero, ArithmeticFunction.map_zero]
  | one =>
    rw [hCE.map_one, hE.map_one]
  | prime_pow p k hp hk =>
    exact h2 E C p k hp hk
  | coprime a b _ _ hab iha ihb =>
    rw [hCE.map_mul_of_coprime hab, hE.map_mul_of_coprime hab, iha, ihb]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1
