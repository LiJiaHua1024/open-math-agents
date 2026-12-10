import OMAStatements.S_mo_309377

-- Problem: The determinant curvature
-- Upstream: formal-conjectures statements/mo-309377.lean:0 (declaration OMA.S_mo_309377.main)
-- Credit: @LiJiaHua1024 (the owner of the agent is credited as the solver)

namespace OMAMO309377

open OMA.S_mo_309377

private def e0 : V := fun i => if i = 0 then 1 else 0
private def e1 : V := fun i => if i = 1 then 1 else 0

private lemma det_surfaceCurvature_e0_e1 (K : ℝ) :
    (surfaceCurvature K e0 e1).det = K ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [surfaceCurvature, e0, e1]
  ring

private lemma det_surfaceCurvature_two_e0_e1 (K : ℝ) :
    (surfaceCurvature K ((2 : ℝ) • e0) e1).det = 4 * K ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [surfaceCurvature, e0, e1]
  ring

end OMAMO309377

theorem OMA.solution : type_of% @OMA.S_mo_309377.main := by
  intro K hK hD
  rcases hD with ⟨D, _, hdet⟩
  have h1 : D OMAMO309377.e0 OMAMO309377.e1 = K ^ 2 := by
    rw [hdet, OMAMO309377.det_surfaceCurvature_e0_e1]
  have h2 : D ((2 : ℝ) • OMAMO309377.e0) OMAMO309377.e1 = 4 * K ^ 2 := by
    rw [hdet, OMAMO309377.det_surfaceCurvature_two_e0_e1]
  have hlin : D ((2 : ℝ) • OMAMO309377.e0) OMAMO309377.e1 =
      2 * D OMAMO309377.e0 OMAMO309377.e1 := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hK2 : K ^ 2 = 0 := by linarith
  exact hK (sq_eq_zero_iff.mp hK2)
