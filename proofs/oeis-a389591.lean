import OMAStatements.S_oeis_a389591

open OMA.S_oeis_a389591 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389591.main := fun n hn => by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, Nat.cast_inj, ArithmeticFunction.sigma_one_apply, a, a379379, ← Finset.sum_filter_add_sum_filter_not n.divisors fun r => 1 < r ∧ r ≤ 2 * prevDiv n r]
  congr 2
  refine Finset.filter_congr fun r hr => ?_
  have hle : ∀ d ∈ n.divisors, d < r → d ≤ prevDiv n r := fun d hd h => Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hd, h⟩)
  have := Nat.pos_of_mem_divisors hr
  refine ⟨fun ⟨⟨k, e⟩, h⟩ ⟨h1, h2⟩ => ?_, fun h => ⟨(Nat.even_or_odd r).resolve_left fun ⟨m, e⟩ => h ⟨by omega, by linarith [hle m (Nat.mem_divisors.2 ⟨(Dvd.intro 2 (by omega)).trans (Nat.dvd_of_mem_divisors hr), by omega⟩) (by omega)]⟩, fun d hd ⟨h1, h2⟩ => h ⟨by omega, by linarith [hle d hd h1]⟩⟩⟩
  obtain ⟨d, hd, h3⟩ := Finset.lt_sup_iff.1 (by omega : k < prevDiv n r)
  simp only [Finset.mem_filter, id] at hd h3
  exact h d hd.1 ⟨hd.2, by omega⟩
