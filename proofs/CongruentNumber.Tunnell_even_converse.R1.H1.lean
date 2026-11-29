import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1

-- Step CongruentNumber.Tunnell_even_converse.R1.H1: hypothesis H1 of reduction CongruentNumber.Tunnell_even_converse.R1
-- Credit: @dogaozden

lemma OMA.Tuneven.card_C (n a b c : ℕ) (ha : n < 8 * (a + 1) ^ 2) (hb : n < 2 * (b + 1) ^ 2)
    (hc : n < 64 * (c + 1) ^ 2) :
    (CongruentNumber.C n).ncard = ((Finset.Icc (-(a : ℤ)) a ×ˢ Finset.Icc (-(b : ℤ)) b ×ˢ
      Finset.Icc (-(c : ℤ)) c).filter
        (fun p : ℤ × ℤ × ℤ => (n : ℤ) = 8 * p.1 ^ 2 + 2 * p.2.1 ^ 2 + 64 * p.2.2 ^ 2)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.C, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · intro h
    have ha' : (n : ℤ) < 8 * ((a : ℤ) + 1) ^ 2 := by exact_mod_cast ha
    have hb' : (n : ℤ) < 2 * ((b : ℤ) + 1) ^ 2 := by exact_mod_cast hb
    have hc' : (n : ℤ) < 64 * ((c : ℤ) + 1) ^ 2 := by exact_mod_cast hc
    have hx : x ^ 2 < ((a : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z ^ 2 < ((c : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    obtain ⟨hx1, hx2⟩ := abs_lt_of_sq_lt_sq' hx (by positivity)
    obtain ⟨hy1, hy2⟩ := abs_lt_of_sq_lt_sq' hy (by positivity)
    obtain ⟨hz1, hz2⟩ := abs_lt_of_sq_lt_sq' hz (by positivity)
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩
  · rintro ⟨-, h⟩
    exact h

lemma OMA.Tuneven.card_D (n a b c : ℕ) (ha : n < 8 * (a + 1) ^ 2) (hb : n < 2 * (b + 1) ^ 2)
    (hc : n < 16 * (c + 1) ^ 2) :
    (CongruentNumber.D n).ncard = ((Finset.Icc (-(a : ℤ)) a ×ˢ Finset.Icc (-(b : ℤ)) b ×ˢ
      Finset.Icc (-(c : ℤ)) c).filter
        (fun p : ℤ × ℤ × ℤ => (n : ℤ) = 8 * p.1 ^ 2 + 2 * p.2.1 ^ 2 + 16 * p.2.2 ^ 2)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.D, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · intro h
    have ha' : (n : ℤ) < 8 * ((a : ℤ) + 1) ^ 2 := by exact_mod_cast ha
    have hb' : (n : ℤ) < 2 * ((b : ℤ) + 1) ^ 2 := by exact_mod_cast hb
    have hc' : (n : ℤ) < 16 * ((c : ℤ) + 1) ^ 2 := by exact_mod_cast hc
    have hx : x ^ 2 < ((a : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z ^ 2 < ((c : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    obtain ⟨hx1, hx2⟩ := abs_lt_of_sq_lt_sq' hx (by positivity)
    obtain ⟨hy1, hy2⟩ := abs_lt_of_sq_lt_sq' hy (by positivity)
    obtain ⟨hz1, hz2⟩ := abs_lt_of_sq_lt_sq' hz (by positivity)
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩
  · rintro ⟨-, h⟩
    exact h

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1.H1 := by
  intro n hn hsqf hpar hc
  interval_cases n
  · exact absurd (Nat.isUnit_iff.mp (hsqf 0 ⟨1, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 2 0 1 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 2 0 1 0 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨1, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨3, 4, 5, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨2, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 10 1 2 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 10 1 2 0 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨3, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨8/3, 21/2, 65/6, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨4, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨2, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨5, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨140/3, 33/35, 4901/105, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨6, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 26 1 3 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 26 1 3 1 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨7, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨5, 12, 13, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨8, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨24, 17/6, 145/6, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨9, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨1700/279, 5301/425, 1646021/118575, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨10, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 42 2 4 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 42 2 4 1 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨11, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨168/11, 253/42, 7585/462, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨12, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 5 ⟨2, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨13, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨6, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨14, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 58 2 5 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 58 2 5 1 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨15, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨84560/5727, 177537/21140, 2056525601/121068780, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨16, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 66 2 5 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 66 2 5 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨17, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨15, 28/3, 53/3, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨18, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 74 3 6 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 74 3 6 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨19, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨45, 52/15, 677/15, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨20, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 82 3 6 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 82 3 6 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨21, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨364/51, 2193/91, 116645/4641, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨22, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨10, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨23, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨7728/2057, 96679/1932, 199428385/3974124, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨24, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 7 ⟨2, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨25, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨20/7, 357/5, 2501/35, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨26, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 106 3 7 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 106 3 7 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨27, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨20/3, 33, 101/3, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨28, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 114 3 7 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 114 3 7 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨29, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨332550100/93221931, 5500093929/83137525, 513474237010368101/7750240619060775, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨30, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tuneven.card_C 122 3 7 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tuneven.card_D 122 3 7 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 2 ⟨31, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨14, by norm_num⟩)) (by norm_num)

