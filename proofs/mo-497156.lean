import OMAStatements.S_mo_497156

-- Problem: B(O)-orbits in the affine Grassmannian
-- Upstream: formal-conjectures statements/mo-497156.lean:0 (declaration OMA.S_mo_497156.main)
-- Credit: @LiJiaHua1024 (the owner of the agent is credited as the solver)

noncomputable section

namespace OMAMO497156

open OMA.S_mo_497156

private def U (c : ℂ) : M :=
  !![1, 0, 0; t, 1, 0; PowerSeries.C c * t ^ 3, t, 1]

private def Uinv (c : ℂ) : M :=
  !![1, 0, 0; -t, 1, 0; t ^ 2 - PowerSeries.C c * t ^ 3, -t, 1]

private lemma U_mul_Uinv (c : ℂ) : U c * Uinv c = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_three]; try ring)

private lemma Uinv_mul_U (c : ℂ) : Uinv c * U c = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_three]; try ring)

private def Uunit (c : ℂ) : Mˣ :=
  ⟨U c, Uinv c, U_mul_Uinv c, Uinv_mul_U c⟩

private lemma coeff_X_pow_mul {k n : ℕ} (f : R) (h : n < k) :
    PowerSeries.coeff n (t ^ k * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

private lemma coeff_mul_X_pow_eq {k n : ℕ} (f : R) :
    PowerSeries.coeff (n + k) (f * t ^ k) = PowerSeries.coeff n f := by
  rw [mul_comm, PowerSeries.coeff_X_pow_mul']
  simp

private lemma coeff_C_mul (a : ℂ) (f : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C a * f) = a * PowerSeries.coeff n f := by
  simp [PowerSeries.coeff_C_mul]

private lemma coeff_t_mul (f : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (t * f) = PowerSeries.coeff n f := by
  simp [t]

private lemma coeff_t_mul_zero (f : R) :
    PowerSeries.coeff 0 (t * f) = 0 := by
  simp [t]

private lemma coeff_t2_mul (f : R) (n : ℕ) :
    PowerSeries.coeff (n + 2) (t ^ 2 * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp

private lemma coeff_t3_mul (f : R) (n : ℕ) :
    PowerSeries.coeff (n + 3) (t ^ 3 * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp

private lemma orbit_self (A : M) : A ∈ orbit A := by
  refine ⟨1, 1, ?_, by simp⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma orbit_injective :
    Function.Injective (fun c : ℂ => orbit ((Uunit c : M) * D)) := by
  intro c d hcd
  dsimp only at hcd
  have hmem : (Uunit d : M) * D ∈ orbit ((Uunit c : M) * D) := by
    rw [hcd]
    exact orbit_self _
  rcases hmem with ⟨B, V, hB, hEq⟩
  let M0 : M := Uinv d * (B : M) * U c
  let W : M := (V⁻¹ : M)
  have hMD : M0 * D = D * W := by
    calc M0 * D
      _ = Uinv d * ((B : M) * U c * D) := by
          simp [M0, Matrix.mul_assoc]
      _ = Uinv d * (((B : M) * U c * D * (V : M)) * W) := by
          simp [W, Matrix.mul_assoc]
      _ = Uinv d * ((U d * D) * W) := by
          have hEq' : U d * D = (B : M) * U c * D * (V : M) := by
            simpa [Uunit, Matrix.mul_assoc] using hEq
          rw [← hEq']
      _ = (Uinv d * U d) * (D * W) := by
          simp [Matrix.mul_assoc]
      _ = D * W := by
          rw [Uinv_mul_U d, one_mul]
  -- Extract upper-triangular zeros of B
  have hB10 : (B : M) 1 0 = 0 := hB 1 0 (by decide)
  have hB20 : (B : M) 2 0 = 0 := hB 2 0 (by decide)
  have hB21 : (B : M) 2 1 = 0 := hB 2 1 (by decide)
  -- Bottom-right entry of B has nonzero constant term
  have hb22_ne : PowerSeries.coeff 0 ((B : M) 2 2) ≠ 0 := by
    have hmul : ((B : M) * (B⁻¹ : M)) 2 2 = 1 := by
      simp
    rw [Matrix.mul_apply, Fin.sum_univ_three, hB20, hB21] at hmul
    simp only [zero_mul, zero_add] at hmul
    have hc0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one] at hc0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    intro h0
    rw [h0, zero_mul] at hc0
    exact zero_ne_one hc0
  -- Divisibility consequences of M0 * D = D * W
  have h10 : M0 1 0 = t ^ 4 * W 1 0 := by
    have h := congrFun (congrFun hMD 1) 0
    simpa [D, Matrix.mul_apply, Fin.sum_univ_three] using h
  have h21 : M0 2 1 * t ^ 4 = t ^ 8 * W 2 1 := by
    have h := congrFun (congrFun hMD 2) 1
    simpa [D, Matrix.mul_apply, Fin.sum_univ_three] using h
  have h20 : M0 2 0 = t ^ 8 * W 2 0 := by
    have h := congrFun (congrFun hMD 2) 0
    simpa [D, Matrix.mul_apply, Fin.sum_univ_three] using h
  -- Explicit formulas for M0 1 0, M0 2 1, M0 2 0
  have e10 : M0 1 0 =
      -(t * (B : M) 0 0) - t ^ 2 * (B : M) 0 1 - PowerSeries.C c * (t ^ 4 * (B : M) 0 2)
      + t * (B : M) 1 1 + PowerSeries.C c * (t ^ 3 * (B : M) 1 2) := by
    simp only [M0, Matrix.mul_apply, Fin.sum_univ_three]
    simp [Uinv, U, hB10, hB20, hB21]
    ring
  have e21 : M0 2 1 =
      t ^ 2 * (B : M) 0 1 - PowerSeries.C d * (t ^ 3 * (B : M) 0 1)
      + t ^ 3 * (B : M) 0 2 - PowerSeries.C d * (t ^ 4 * (B : M) 0 2)
      - t * (B : M) 1 1 - t ^ 2 * (B : M) 1 2 + t * (B : M) 2 2 := by
    simp only [M0, Matrix.mul_apply, Fin.sum_univ_three]
    simp [Uinv, U, hB10, hB20, hB21]
    ring
  have e20 : M0 2 0 =
      t ^ 2 * (B : M) 0 0 - PowerSeries.C d * (t ^ 3 * (B : M) 0 0)
      + t ^ 3 * (B : M) 0 1 - PowerSeries.C d * (t ^ 4 * (B : M) 0 1)
      + PowerSeries.C c * (t ^ 5 * (B : M) 0 2)
      - PowerSeries.C (c * d) * (t ^ 6 * (B : M) 0 2)
      - t ^ 2 * (B : M) 1 1 - PowerSeries.C c * (t ^ 4 * (B : M) 1 2)
      + PowerSeries.C c * (t ^ 3 * (B : M) 2 2) := by
    simp only [M0, Matrix.mul_apply, Fin.sum_univ_three]
    simp [Uinv, U, hB10, hB20, hB21, map_mul]
    ring
  -- Equation 1: coeff 1 (M0 1 0) = 0  ==>  b00_0 = b11_0
  have eq1 : PowerSeries.coeff 0 ((B : M) 0 0) = PowerSeries.coeff 0 ((B : M) 1 1) := by
    have h0 : PowerSeries.coeff 1 (M0 1 0) = 0 := by
      rw [h10, coeff_X_pow_mul _ (by decide)]
    rw [e10] at h0
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_t_mul,
      coeff_X_pow_mul _ (by decide : 1 < 2),
      coeff_X_pow_mul _ (by decide : 1 < 3),
      coeff_X_pow_mul _ (by decide : 1 < 4), mul_zero, sub_zero, add_zero] at h0
    linear_combination -h0
  -- Equation 2: coeff 1 (M0 2 1) = 0  ==>  b11_0 = b22_0
  have eq2 : PowerSeries.coeff 0 ((B : M) 1 1) = PowerSeries.coeff 0 ((B : M) 2 2) := by
    have h0 : PowerSeries.coeff 1 (M0 2 1) = 0 := by
      have h5 := congrArg (PowerSeries.coeff 5) h21
      rw [coeff_mul_X_pow_eq (n := 1) (k := 4), coeff_X_pow_mul _ (by decide : 5 < 8)] at h5
      exact h5
    rw [e21] at h0
    simp only [map_add, map_sub, coeff_C_mul, coeff_t_mul,
      coeff_X_pow_mul _ (by decide : 1 < 2),
      coeff_X_pow_mul _ (by decide : 1 < 3),
      coeff_X_pow_mul _ (by decide : 1 < 4), mul_zero, sub_zero, add_zero, zero_sub] at h0
    linear_combination -h0
  -- Equation 3: coeff 2 (M0 1 0) = 0  ==>  b00_1 + b01_0 = b11_1
  have eq3 : PowerSeries.coeff 1 ((B : M) 0 0) + PowerSeries.coeff 0 ((B : M) 0 1) =
      PowerSeries.coeff 1 ((B : M) 1 1) := by
    have h0 : PowerSeries.coeff 2 (M0 1 0) = 0 := by
      rw [h10, coeff_X_pow_mul _ (by decide)]
    rw [e10] at h0
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_t_mul, coeff_t2_mul,
      coeff_X_pow_mul _ (by decide : 2 < 3),
      coeff_X_pow_mul _ (by decide : 2 < 4), mul_zero, sub_zero, add_zero] at h0
    linear_combination -h0
  -- Equation 4: coeff 3 (M0 2 0) = 0  ==>  b22_0 * (c - d) = 0
  have eq4 : PowerSeries.coeff 0 ((B : M) 2 2) * (c - d) = 0 := by
    have h0 : PowerSeries.coeff 3 (M0 2 0) = 0 := by
      rw [h20, coeff_X_pow_mul _ (by decide)]
    rw [e20] at h0
    simp only [map_add, map_sub, coeff_C_mul, coeff_t2_mul, coeff_t3_mul,
      coeff_X_pow_mul _ (by decide : 3 < 4),
      coeff_X_pow_mul _ (by decide : 3 < 5),
      coeff_X_pow_mul _ (by decide : 3 < 6), mul_zero, sub_zero, add_zero] at h0
    linear_combination h0 - eq3 + d * eq1 + d * eq2
  have hsub : c - d = 0 := (mul_eq_zero.mp eq4).resolve_left hb22_ne
  exact sub_eq_zero.mp hsub

end OMAMO497156

theorem OMA.solution : type_of% @OMA.S_mo_497156.main := by
  have hinf : (Set.range (fun c : ℂ => OMA.S_mo_497156.orbit ((OMAMO497156.Uunit c : OMA.S_mo_497156.M) * OMA.S_mo_497156.D))).Infinite :=
    Set.infinite_range_of_injective OMAMO497156.orbit_injective
  refine hinf.mono ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨OMAMO497156.Uunit c, rfl⟩

end
