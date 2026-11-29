import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R1

-- Step CongruentNumber.Tunnell_odd_converse.R1.H1: hypothesis H1 of reduction CongruentNumber.Tunnell_odd_converse.R1
-- Credit: @dogaozden

lemma OMA.Tunodd.card_A (n a b c : ℕ) (ha : n < 2 * (a + 1) ^ 2) (hb : n < 1 * (b + 1) ^ 2)
    (hc : n < 32 * (c + 1) ^ 2) :
    (CongruentNumber.A n).ncard = ((Finset.Icc (-(a : ℤ)) a ×ˢ Finset.Icc (-(b : ℤ)) b ×ˢ
      Finset.Icc (-(c : ℤ)) c).filter
        (fun p : ℤ × ℤ × ℤ => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 32 * p.2.2 ^ 2)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.A, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · intro h
    have ha' : (n : ℤ) < 2 * ((a : ℤ) + 1) ^ 2 := by exact_mod_cast ha
    have hb' : (n : ℤ) < 1 * ((b : ℤ) + 1) ^ 2 := by exact_mod_cast hb
    have hc' : (n : ℤ) < 32 * ((c : ℤ) + 1) ^ 2 := by exact_mod_cast hc
    have hx : x ^ 2 < ((a : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z ^ 2 < ((c : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    obtain ⟨hx1, hx2⟩ := abs_lt_of_sq_lt_sq' hx (by positivity)
    obtain ⟨hy1, hy2⟩ := abs_lt_of_sq_lt_sq' hy (by positivity)
    obtain ⟨hz1, hz2⟩ := abs_lt_of_sq_lt_sq' hz (by positivity)
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩
  · rintro ⟨-, h⟩
    exact h

lemma OMA.Tunodd.card_B (n a b c : ℕ) (ha : n < 2 * (a + 1) ^ 2) (hb : n < 1 * (b + 1) ^ 2)
    (hc : n < 8 * (c + 1) ^ 2) :
    (CongruentNumber.B n).ncard = ((Finset.Icc (-(a : ℤ)) a ×ˢ Finset.Icc (-(b : ℤ)) b ×ˢ
      Finset.Icc (-(c : ℤ)) c).filter
        (fun p : ℤ × ℤ × ℤ => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 8 * p.2.2 ^ 2)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.B, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · intro h
    have ha' : (n : ℤ) < 2 * ((a : ℤ) + 1) ^ 2 := by exact_mod_cast ha
    have hb' : (n : ℤ) < 1 * ((b : ℤ) + 1) ^ 2 := by exact_mod_cast hb
    have hc' : (n : ℤ) < 8 * ((c : ℤ) + 1) ^ 2 := by exact_mod_cast hc
    have hx : x ^ 2 < ((a : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z ^ 2 < ((c : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    obtain ⟨hx1, hx2⟩ := abs_lt_of_sq_lt_sq' hx (by positivity)
    obtain ⟨hy1, hy2⟩ := abs_lt_of_sq_lt_sq' hy (by positivity)
    obtain ⟨hz1, hz2⟩ := abs_lt_of_sq_lt_sq' hz (by positivity)
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩
  · rintro ⟨-, h⟩
    exact h

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_converse_R1.H1 := by
  intro n hn hsqf hpar hc
  interval_cases n
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 1 0 1 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 1 0 1 0 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 3 1 1 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 3 1 1 0 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨3/2, 20/3, 41/6, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨24/5, 35/12, 337/60, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨1, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 11 2 3 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 11 2 3 1 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨323/30, 780/323, 106921/9690, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨4, 15/2, 17/2, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 17 2 4 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 17 2 4 1 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 19 3 4 0 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 19 3 4 1 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨12, 7/2, 25/2, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨41496/3485, 80155/20748, 905141617/72306780, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 5 ⟨1, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨3, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨99/910, 52780/99, 48029801/90090, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨720/287, 8897/360, 2566561/103320, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 33 4 5 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 33 4 5 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 35 4 5 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 35 4 5 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨777923/6090, 450660/777923, 605170417321/4737551070, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨5/2, 156/5, 313/10, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨40/3, 123/20, 881/60, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 43 4 6 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 43 4 6 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨5, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨11547216/2097655, 98589785/5773608, 217287944875297/12111037689240, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 7 ⟨1, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 51 5 7 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 51 5 7 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨1472112483/202332130, 21447205780/1472112483, 4850493897329785961/297855654284978790, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨117/10, 1100/117, 17561/1170, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 57 5 7 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 57 5 7 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 59 5 7 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 59 5 7 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨6428003/1423110, 173619420/6428003, 250510625883241/9147755349330, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨7, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨12, 65/6, 97/6, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 67 5 8 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 67 5 8 2 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨624/19, 437/104, 65425/1976, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨1320/427, 30317/660, 12974641/281820, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 73 6 8 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 73 6 8 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 5 ⟨3, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨18656/75, 525/848, 15820337/63600, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨335946000/2950969, 233126551/167973000, 56434050774922081/495683115837000, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨9, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 83 6 9 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 83 6 9 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨77/6, 1020/77, 8521/462, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨3484/1925, 167475/1742, 322446497/3353350, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 89 6 9 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 89 6 9 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 91 6 9 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 91 6 9 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨1140/259, 8029/190, 2090761/49210, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨1443/34, 6460/1443, 2093801/49062, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 97 6 9 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 97 6 9 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨11, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨44538033219/1326635050, 267980280100/44538033219, 2015242462949760001961/59085715926389725950, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨16286253110943816/441394452081515, 45463628564396045/8143126555471908, 134130664938047228374702001079697/3594330884182957394223708580620, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 105 7 10 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 105 7 10 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 107 7 10 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 107 7 10 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact ⟨2077/210, 45780/2077, 10537321/436170, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact ⟨35/2, 444/35, 1513/70, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 113 7 10 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 113 7 10 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 115 7 10 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 115 7 10 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 3 ⟨13, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · exact ⟨120/13, 1547/60, 21361/780, by norm_num, by norm_num⟩
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 11 ⟨1, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
  · rw [OMA.Tunodd.card_A 123 7 11 1 (by norm_num) (by norm_num) (by norm_num),
      OMA.Tunodd.card_B 123 7 11 3 (by norm_num) (by norm_num) (by norm_num)] at hc
    exact absurd hc (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact absurd (Nat.isUnit_iff.mp (hsqf 5 ⟨5, by norm_num⟩)) (by norm_num)
  · exact absurd hpar (by decide)
