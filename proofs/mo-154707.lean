import OMAStatements.S_mo_154707

-- Apply the covering property to the covers by relatively open intervals of length below eps n
-- (each point x lies in (x - eps n / 3, x + eps n / 3)), then read off the endpoints with choose.
open Set in
theorem OMA.solution : type_of% @OMA.S_mo_154707.main := fun X hX ε hε => by
  obtain ⟨V, hV, hc⟩ := hX (fun n => {V | ∃ a b : ℝ, (a < b ∧ b - a < ε n) ∧ V = Subtype.val ⁻¹' Ioo a b})
    (by rintro n V ⟨a, b, -, rfl⟩; exact isOpen_Ioo.preimage continuous_subtype_val)
    fun n => eq_univ_of_forall fun x => ⟨_, ⟨x - ε n / 3, x + ε n / 3, ⟨by linarith [hε n], by linarith [hε n]⟩, rfl⟩, by linarith [hε n], by linarith [hε n]⟩
  choose a b hab e using hV
  exact ⟨a, b, hab, fun x hx => let ⟨n, hn⟩ := mem_iUnion.1 (hc.ge (mem_univ ⟨x, hx⟩)); mem_iUnion.2 ⟨n, (e n).le hn⟩⟩
