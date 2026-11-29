import OMAStatements.S_oeis_a332886

open OMA.S_oeis_a332886

lemma partition_number_gt_one {n : ℕ} (hn : 1 < n) : 1 < p n := by
  let ones : Nat.Partition n :=
    ⟨Multiset.replicate n 1, fun hi => by rw [Multiset.eq_of_mem_replicate hi]; decide,
      by simp⟩
  apply Fintype.one_lt_card_iff.mpr
  refine ⟨Nat.Partition.indiscrete n, ones, ?_⟩
  intro heq
  have h := congrArg (fun q : Nat.Partition n => q.parts.card) heq
  have hn0 : n ≠ 0 := by omega
  apply (ne_of_lt hn)
  simpa [Nat.Partition.indiscrete_parts hn0, ones] using h

lemma divisor_count_gt_one {n : ℕ} (hn : 1 < n) : 1 < a n := by
  have hp := partition_number_gt_one hn
  unfold a
  apply (Set.one_lt_ncard _).mpr
  · exact ⟨1, ⟨⟨0, Fintype.card_unique.symm⟩, one_dvd _⟩,
      p n, ⟨⟨n, rfl⟩, dvd_refl _⟩, ne_of_lt hp⟩
  · apply (Set.finite_Iic (p n)).subset
    intro v hv
    exact Nat.le_of_dvd (by omega) hv.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332886.main) := by
  intro h
  apply h 1 le_rfl
  apply (Set.finite_Iic 1).subset
  intro n hn
  change a n = 1 at hn
  change n ≤ 1
  by_contra! hlarge
  exact (ne_of_gt (divisor_count_gt_one hlarge)) hn
