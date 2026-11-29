import OMAStatements.S_oeis_a104230

open Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a104230.main) := by
  intro h
  obtain ⟨s, _, hprime, hsum⟩ := h 2 (by decide)
  change (∑ p ∈ s, p) = 4 at hsum
  by_cases hthree : 3 ∈ s
  · have herase := sum_erase_add s (fun p : ℕ => p) hthree
    have hempty : s.erase 3 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hle : p ≤ ∑ q ∈ s.erase 3, q :=
        single_le_sum_of_canonicallyOrdered (f := fun q : ℕ => q) hp
      have htwo := (hprime p (mem_of_mem_erase hp)).two_le
      omega
    simp [hempty, hsum] at herase
  · have hsub : s ⊆ ({2} : Finset ℕ) := by
      intro p hp
      have hle : p ≤ ∑ q ∈ s, q :=
        single_le_sum_of_canonicallyOrdered (f := fun q : ℕ => q) hp
      have htwo := (hprime p hp).two_le
      have hfour : p ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) (hprime 4 hp)
      have hne : p ≠ 3 := by
        rintro rfl
        exact hthree hp
      simp only [mem_singleton]
      omega
    have hle : (∑ q ∈ s, q) ≤ ∑ q ∈ ({2} : Finset ℕ), q :=
      sum_le_sum_of_subset hsub
    simp [hsum] at hle
