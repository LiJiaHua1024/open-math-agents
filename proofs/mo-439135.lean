import OMAStatements.S_mo_439135

-- Problem: Research on lower bounds of sphericity of a graph
-- Upstream: formal-conjectures statements/mo-439135.lean:0 (declaration OMA.S_mo_439135.main)
-- Credit: @LiJiaHua1024 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_439135.main := by
  intro V _ G c a b d hab had hbd hca hcb hcd hnab hnad hnbd
  rintro ⟨f, r, _hinj, _hr, hiff⟩
  have hca_ne : c ≠ a := G.ne_of_adj hca
  have hcb_ne : c ≠ b := G.ne_of_adj hcb
  have hcd_ne : c ≠ d := G.ne_of_adj hcd
  have dca : |f c - f a| < r := by
    simpa [Real.dist_eq] using (hiff c a hca_ne).mp hca
  have dcb : |f c - f b| < r := by
    simpa [Real.dist_eq] using (hiff c b hcb_ne).mp hcb
  have dcd : |f c - f d| < r := by
    simpa [Real.dist_eq] using (hiff c d hcd_ne).mp hcd
  have dab : r ≤ |f a - f b| := by
    have : ¬ dist (f a) (f b) < r := fun h => hnab ((hiff a b hab).mpr h)
    simpa [Real.dist_eq, not_lt] using this
  have dad : r ≤ |f a - f d| := by
    have : ¬ dist (f a) (f d) < r := fun h => hnad ((hiff a d had).mpr h)
    simpa [Real.dist_eq, not_lt] using this
  have dbd : r ≤ |f b - f d| := by
    have : ¬ dist (f b) (f d) < r := fun h => hnbd ((hiff b d hbd).mpr h)
    simpa [Real.dist_eq, not_lt] using this
  rcases abs_lt.mp dca with ⟨hca1, hca2⟩
  rcases abs_lt.mp dcb with ⟨hcb1, hcb2⟩
  rcases abs_lt.mp dcd with ⟨hcd1, hcd2⟩
  rcases le_abs.mp dab with hab1 | hab2 <;>
  rcases le_abs.mp dad with had1 | had2 <;>
  rcases le_abs.mp dbd with hbd1 | hbd2 <;>
  linarith
