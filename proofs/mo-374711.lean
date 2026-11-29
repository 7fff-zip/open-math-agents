import OMAStatements.S_mo_374711

-- Scaling lemma q(c u) = c^2 q(u); forward direction takes u = x / sqrt(q_A x), and simp closes both goals
-- using q_B x = q_A x * q_A x; the converse is a direct simp.
open OMA.S_mo_374711 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_374711.main := fun n A B hA hB x => by
  have h M (c : ℝ) (u := x) : qform M (c • u) = c ^ 2 * qform M u := by simp [qform, mulVec_smul]; ring
  have hb y : 0 ≤ qform B y := hB.posSemidef.dotProduct_mulVec_nonneg y
  refine ⟨fun hx => (em _).imp_right fun h0 => ?_, by rintro (rfl | ⟨u, hu, rfl⟩); simp [qform]; simp [*]⟩
  have hs : 0 < qform A x := hA.dotProduct_mulVec_pos h0
  refine ⟨(√(qform A x))⁻¹ • x, ?_, ?_⟩ <;> simp [h, ← hx ▸ Real.mul_self_sqrt (hb x), hs.le, hs.ne']
