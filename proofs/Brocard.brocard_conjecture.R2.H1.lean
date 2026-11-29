import OMAReductions.R_Brocard_brocard_conjecture_R2

-- Step Brocard.brocard_conjecture.R2.H1: hypothesis H1 of reduction Brocard.brocard_conjecture.R2
-- Credit: @dogaozden

/-- The first 41 primes. -/
def OMA.BroR2H1.L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
lemma OMA.BroR2H1.table : ∀ i < 41,
    Nat.Prime (OMA.BroR2H1.L.getD i 0) ∧ Nat.count Nat.Prime (OMA.BroR2H1.L.getD i 0) = i := by
  decide +kernel

lemma OMA.BroR2H1.nth_eq (i : ℕ) (hi : i < 41) :
    Nat.nth Nat.Prime i = OMA.BroR2H1.L.getD i 0 := by
  obtain ⟨h1, h2⟩ := OMA.BroR2H1.table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- Four primes strictly between `lo` and `hi`. -/
lemma OMA.BroR2H1.four (lo hi a b c d : ℕ) (hlo : lo < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hhi : d < hi) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) :
    4 ≤ ((Finset.Ioo lo hi).filter Nat.Prime).card := by
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ (Finset.Ioo lo hi).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_Ioo]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨⟨by omega, by omega⟩, pa⟩
    · exact ⟨⟨by omega, by omega⟩, pb⟩
    · exact ⟨⟨by omega, by omega⟩, pc⟩
    · exact ⟨⟨by omega, by omega⟩, pd⟩
  have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R2.H1 := by
  intro n hn1 hn
  show 4 ≤ ((Finset.Ioo ((Nat.nth Nat.Prime n) ^ 2) ((Nat.nth Nat.Prime (n + 1)) ^ 2)).filter
    Nat.Prime).card
  rw [OMA.BroR2H1.nth_eq n (by omega), OMA.BroR2H1.nth_eq (n + 1) (by omega)]
  interval_cases n
  · show 4 ≤ ((Finset.Ioo (3 ^ 2) (5 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 11 13 17 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (5 ^ 2) (7 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 29 31 37 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (7 ^ 2) (11 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 53 59 61 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (11 ^ 2) (13 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 127 131 137 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (13 ^ 2) (17 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 173 179 181 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (17 ^ 2) (19 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 293 307 311 313 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (19 ^ 2) (23 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 367 373 379 383 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (23 ^ 2) (29 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 541 547 557 563 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (29 ^ 2) (31 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 853 857 859 863 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (31 ^ 2) (37 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 967 971 977 983 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (37 ^ 2) (41 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 1373 1381 1399 1409 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (41 ^ 2) (43 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 1693 1697 1699 1709 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (43 ^ 2) (47 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 1861 1867 1871 1873 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (47 ^ 2) (53 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 2213 2221 2237 2239 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (53 ^ 2) (59 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 2819 2833 2837 2843 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (59 ^ 2) (61 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 3491 3499 3511 3517 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (61 ^ 2) (67 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 3727 3733 3739 3761 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (67 ^ 2) (71 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 4493 4507 4513 4517 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (71 ^ 2) (73 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 5051 5059 5077 5081 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (73 ^ 2) (79 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 5333 5347 5351 5381 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (79 ^ 2) (83 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 6247 6257 6263 6269 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (83 ^ 2) (89 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 6899 6907 6911 6917 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (89 ^ 2) (97 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 7927 7933 7937 7949 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (97 ^ 2) (101 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 9413 9419 9421 9431 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (101 ^ 2) (103 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 10211 10223 10243 10247 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (103 ^ 2) (107 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 10613 10627 10631 10639 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (107 ^ 2) (109 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 11467 11471 11483 11489 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (109 ^ 2) (113 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 11887 11897 11903 11909 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (113 ^ 2) (127 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 12781 12791 12799 12809 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (127 ^ 2) (131 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 16139 16141 16183 16187 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (131 ^ 2) (137 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 17167 17183 17189 17191 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (137 ^ 2) (139 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 18773 18787 18793 18797 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (139 ^ 2) (149 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 19333 19373 19379 19381 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (149 ^ 2) (151 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 22229 22247 22259 22271 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (151 ^ 2) (157 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 22807 22811 22817 22853 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (157 ^ 2) (163 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 24659 24671 24677 24683 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (163 ^ 2) (167 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 26573 26591 26597 26627 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (167 ^ 2) (173 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 27893 27901 27917 27919 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · show 4 ≤ ((Finset.Ioo (173 ^ 2) (179 ^ 2)).filter Nat.Prime).card
    exact OMA.BroR2H1.four _ _ 29947 29959 29983 29989 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

