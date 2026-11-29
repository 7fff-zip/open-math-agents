import OMAStatements.S_mo_137501

open MulAction

theorem OMA.solution : type_of% @OMA.S_mo_137501.main := by
  intro n hn G hnil hprim
  haveI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  let x : Fin n := ⟨0, by omega⟩
  let H := stabilizer G x
  have hmax : IsCoatom H := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x
  have hnorm : H.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hmax
  have hbot : H = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall H).mpr
    intro g hg
    apply Subtype.ext
    apply Equiv.ext
    intro y
    obtain ⟨s, rfl⟩ := exists_smul_eq G x y
    change g ∈ stabilizer G (s • x)
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact (Subgroup.Normal.map_conj_eq H s).symm ▸ hg
  have hc := index_stabilizer_of_transitive G x
  change H.index = Nat.card (Fin n) at hc
  rw [hbot, Subgroup.index_bot, Nat.card_fin] at hc
  haveI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hc.symm ▸ hn)
  rw [hbot] at hmax
  haveI : IsSimpleGroup G := ⟨fun K _ => or_iff_not_imp_left.mpr fun h =>
    hmax.2 K (bot_lt_iff_ne_bot.mpr h)⟩
  exact ⟨hc ▸ IsSimpleGroup.prime_card (α := G), hc, inferInstance⟩
