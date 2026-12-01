import OMAReductions.R_oeis_a372368_R1

namespace OMA_a372368_R1_H1

open OMA.S_oeis_a372368

theorem seqList_length (k : ℕ) : (seqList k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [seqList, ih]

/-- If every prime factor of `x` is `2`, then `rad x` is `1` or `2`, a primorial. -/
theorem primorial_of_small (x : ℕ) (h : ∀ p ∈ x.primeFactors, p = 2) :
    IsPrimorial (rad x) := by
  have hsub : x.primeFactors ⊆ {2} := fun p hp => by simp [h p hp]
  rcases Finset.subset_singleton_iff.mp hsub with h0 | h2
  · exact ⟨0, by simp [rad, h0]⟩
  · exact ⟨2, by simp [rad, h2]⟩

/-- When `rad x` is not a primorial, the greatest prime below `gpf x` is at least `2`. -/
theorem two_le_primeBelow (x : ℕ) (h : ¬ IsPrimorial (rad x)) :
    2 ≤ primeBelow (gpf x) := by
  have hex : ∃ q ∈ x.primeFactors, q ≠ 2 := by
    by_contra hc
    push Not at hc
    exact h (primorial_of_small x hc)
  obtain ⟨q, hq, hq2⟩ := hex
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  have hg : q ≤ gpf x := le_csSup (Finset.bddAbove _) (by exact_mod_cast hq)
  have h2mem : 2 ∈ {p : ℕ | Nat.Prime p ∧ p < gpf x} := ⟨Nat.prime_two, by omega⟩
  have hbdd : BddAbove {p : ℕ | Nat.Prime p ∧ p < gpf x} := ⟨gpf x, fun p hp => hp.2.le⟩
  exact le_csSup hbdd h2mem

/-- Every term of every prefix is positive. -/
theorem mem_pos (k : ℕ) : ∀ y ∈ seqList k, 1 ≤ y := by
  induction k with
  | zero =>
    intro y hy
    simp [seqList] at hy
    omega
  | succ k ih =>
    intro y hy
    rw [seqList, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact ih y hy
    · split_ifs with h
      · obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes ((seqList k).sum + 1)
        have hne : ({p : ℕ | Nat.Prime p ∧ p ∉ seqList k}).Nonempty :=
          ⟨p, hp2, fun hm => by have := List.le_sum_of_mem hm; omega⟩
        exact (Nat.sInf_mem hne).1.one_lt.le
      · have hpb := two_le_primeBelow _ h
        set b := primeBelow (gpf ((seqList k).getD ((seqList k).length - 1) 0)) with hb
        have hne : ({m : ℕ | 0 < m ∧ b ∣ m ∧ m ∉ seqList k}).Nonempty := by
          refine ⟨b * ((seqList k).sum + 1), Nat.mul_pos (by omega) (by omega),
            dvd_mul_right _ _, fun hm => ?_⟩
          have h1 := List.le_sum_of_mem hm
          have h2 : (seqList k).sum + 1 ≤ b * ((seqList k).sum + 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        exact (Nat.sInf_mem hne).1

end OMA_a372368_R1_H1

open OMA_a372368_R1_H1 OMA.S_oeis_a372368 in
theorem OMA.solution : OMA.R_oeis_a372368_R1.H1 := by
  intro n hn
  have hlen := seqList_length n
  unfold a
  have hlt : n - 1 < (seqList n).length := by omega
  rw [List.getD_eq_getElem _ _ hlt]
  exact mem_pos n _ (List.getElem_mem hlt)
