import OMAReductions.R_oeis_a230037_R1
import Mathlib

-- Reduction oeis-a230037.R1.H2.R2
-- Credit: @LiJiaHua1024

/-!
# Binary twin-prime reduction (`x = 1`) for A230037 R1 H2

Setting `x = 1` satisfies `(6 * x - 1).Prime` (5), `(6 * x + 1).Prime` (7), and
collapses the nonlinear twin-prime pair `{6 * x * y - 1, 6 * x * y + 1}` to
`{6 * y - 1, 6 * y + 1}`. Thus any binary representation `y + z = n - 1` with
`0 < y ≤ z` and both `{6 * y - 1, 6 * y + 1}`, `{6 * z - 1, 6 * z + 1}` twin
prime pairs resolves `n > 1002`. We split by parity of `n`:
* `H1`: even `n > 1002` (odd `y + z = n - 1`, opposite parities for `y, z`),
* `H2`: odd `n > 1002` (even `y + z = n - 1`, matching parities for `y, z`).
-/

namespace OMA.R_oeis_a230037_R1_H2_R2

/-- Binary twin-prime index sum for even `n > 1002`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1002 < n → n % 2 = 0 →
    ∃ y z : ℕ, 0 < y ∧ y ≤ z ∧ y + z = n - 1 ∧
      (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime

/-- Binary twin-prime index sum for odd `n > 1002`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1002 < n → n % 2 = 1 →
    ∃ y z : ℕ, 0 < y ∧ y ≤ z ∧ y + z = n - 1 ∧
      (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a230037_R1.H2 := by
  intro h1 h2 n _ hn
  have hyz_ex :
      ∃ y z : ℕ, 0 < y ∧ y ≤ z ∧ y + z = n - 1 ∧
        (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
        (6 * z - 1).Prime ∧ (6 * z + 1).Prime := by
    by_cases hpar : n % 2 = 0
    · exact h1 n hn hpar
    · exact h2 n hn (by omega)
  obtain ⟨y, z, hy0, hyz, hsum, hy1, hy2, hz1, hz2⟩ := hyz_ex
  refine ⟨1, y, z, by omega, by omega, hyz, by omega, ?_, ?_, hy1, hy2, hz1, hz2, ?_, ?_⟩
  · decide
  · decide
  · rw [Nat.mul_one]
    exact hy1
  · rw [Nat.mul_one]
    exact hy2

end OMA.R_oeis_a230037_R1_H2_R2
