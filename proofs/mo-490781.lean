import OMAStatements.S_mo_490781

open OMA.S_mo_490781

private def ad : Fin 5 → ℤ := ![3, 3, -2, -2, -2]

private def ac (i : Fin 5) : ℝ := ad i

private theorem ab : 0 ≤ ∑ i, ac i := by
  suffices h : (0 : ℤ) ≤ ∑ i, ad i by
    unfold ac
    rw [← Int.cast_sum]
    exact_mod_cast h
  decide +kernel

private theorem aa : cnt 5 3 ac = 3 := by
  unfold cnt
  have hfilter :
      ((Finset.univ : Finset (Finset (Fin 5))).filter
        (fun S => S.card = 3 ∧ 0 ≤ ∑ i ∈ S, ac i)) =
      ((Finset.univ : Finset (Finset (Fin 5))).filter
        (fun S => S.card = 3 ∧ 0 ≤ ∑ i ∈ S, ad i)) := by
    ext S
    simp only [Finset.mem_filter, ac, ← Int.cast_sum]
    norm_cast
  rw [hfilter]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490781.main) := by
  intro h
  have hle : A 5 3 ≤ cnt 5 3 ac := Nat.sInf_le ⟨ac, ab, rfl⟩
  rw [aa, h.2 5 3 (by decide) (by decide) (by decide) (by decide)] at hle
  exact (by decide : ¬ (5 - 5 / 3).choose 3 ≤ 3) hle