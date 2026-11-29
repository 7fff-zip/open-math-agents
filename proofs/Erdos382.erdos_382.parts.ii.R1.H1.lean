import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1

-- Step Erdos382.erdos_382.parts.ii.R1.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.ii.R1
-- Credit: @dogaozden

/-- A prime dividing a product of factors that are all at most `B` is at most `B`. -/
lemma OMA.R382H1.le_of_factors {q m B : ℕ} (hq : q.Prime) (hd : q ∣ m) (fs : List ℕ)
    (hm : m = fs.prod) (hfs : ∀ a ∈ fs, 0 < a ∧ a ≤ B) : q ≤ B := by
  subst hm
  obtain ⟨a, ha, hqa⟩ := (hq.prime.dvd_prod_iff).1 hd
  exact (Nat.le_of_dvd (hfs a ha).1 hqa).trans (hfs a ha).2

/-- The nine integers `75047565, …, 75047573` have largest prime factor `8663`, and
`8663 ^ 2 = 75047569` is one of them. -/
lemma OMA.R382H1.witness : Erdos382.LargestPrimeRepeated 75047565 75047573 := by
  have hP : (∏ m ∈ Finset.Icc 75047565 75047573, m) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm => by
      have := (Finset.mem_Icc.1 hm).1
      omega
  have hmem : (75047569 : ℕ) ∈ Finset.Icc 75047565 75047573 :=
    Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩
  have hsq : 8663 ^ 2 ∣ ∏ m ∈ Finset.Icc 75047565 75047573, m :=
    (show 8663 ^ 2 ∣ 75047569 by norm_num).trans (Finset.dvd_prod_of_mem _ hmem)
  have hp : Nat.Prime 8663 := by norm_num
  have h1 : 8663 ∣ ∏ m ∈ Finset.Icc 75047565 75047573, m :=
    (dvd_pow_self 8663 two_ne_zero).trans hsq
  have hlt : 1 < ∏ m ∈ Finset.Icc 75047565 75047573, m :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) h1)
  have hmax : Nat.maxPrimeFac (∏ m ∈ Finset.Icc 75047565 75047573, m) = 8663 := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le _ _ (Nat.pos_of_ne_zero hP) hp h1
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hlt
    obtain ⟨m, hm, hqm⟩ :=
      (hq.prime.dvd_finsetProd_iff (fun m : ℕ => m)).1 Nat.maxPrimeFac_dvd
    have hb := Finset.mem_Icc.1 hm
    obtain ⟨hlo, hhi⟩ := hb
    interval_cases m
    · exact OMA.R382H1.le_of_factors hq hqm [3, 5, 1733, 2887] (by norm_num) (by decide)
    · exact OMA.R382H1.le_of_factors hq hqm [2, 11, 1093, 3121] (by norm_num) (by decide)
    · exact OMA.R382H1.le_of_factors hq hqm [7, 7, 1087, 1409] (by norm_num) (by decide)
    · exact OMA.R382H1.le_of_factors hq hqm [16, 3, 361, 61, 71] (by norm_num) (by decide)
    · exact OMA.R382H1.le_of_factors hq hqm [8663, 8663] (by norm_num) (by decide)
    · exact OMA.R382H1.le_of_factors hq hqm [2, 5, 13, 157, 3677] (by norm_num) (by decide)
    · exact OMA.R382H1.le_of_factors hq hqm [9, 17, 67, 7321] (by norm_num) (by decide)
    · exact OMA.R382H1.le_of_factors hq hqm [4, 4219, 4447] (by norm_num) (by decide)
    · exact OMA.R382H1.le_of_factors hq hqm [173, 461, 941] (by norm_num) (by decide)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hmax]
  exact hsq

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1.H1 := by
  intro k hk
  exact ⟨75047565, 75047573, OMA.R382H1.witness, by omega⟩
