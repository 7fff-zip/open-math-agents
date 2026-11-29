import OMAStatements.S_oeis_a209332

namespace OMA.S_oeis_a209332

private theorem hamming_step (a c : ℕ) :
    hamming a c = hamming (a / 2) (c / 2) + (a + c) % 2 := by
  unfold hamming
  by_cases h : a ^^^ c = 0
  · have hd := Nat.xor_div_two (a := a) (b := c)
    have hm := Nat.xor_mod_two_eq (m := a) (n := c)
    rw [h] at hd hm
    simp [← hd, ← hm, h]
  · rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) (Nat.pos_of_ne_zero h),
      List.sum_cons, Nat.xor_div_two, Nat.xor_mod_two_eq, Nat.add_comm]

private theorem hamming_max (j a c : ℕ) (ha : a < 2^j) (hc : c < 2^j) :
    hamming a c ≤ j ∧ (hamming a c = j ↔ a + c = 2^j - 1) := by
  induction j generalizing a c with
  | zero =>
    simp only [pow_zero] at ha hc ⊢
    have : a = 0 := by omega
    have : c = 0 := by omega
    subst a
    subst c
    simp [hamming]
  | succ j ih =>
    rw [pow_succ] at ha hc ⊢
    have hp : 0 < 2^j := by positivity
    obtain ⟨hle, heq⟩ := ih (a / 2) (c / 2) (by omega) (by omega)
    rw [hamming_step]
    constructor
    · omega
    · constructor
      · intro h
        have h₁ : hamming (a / 2) (c / 2) = j := by omega
        have h₂ := heq.mp h₁
        omega
      · intro h
        have h₁ : a / 2 + c / 2 = 2^j - 1 := by omega
        have h₂ := heq.mpr h₁
        omega

/-- After dropping lower bits, the distance can decrease by at most one per bit. -/
private def excludes (a c k j : ℕ) : Bool :=
  decide (k < hamming a c ∨ hamming a c + j < k)

/-- Peel the unpaired endpoints of the half-open interval before dividing by two. -/
private def checkRange : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, l, u, _, _ => decide (u ≤ l)
  | f+1, a, l, u, k, j =>
    if u ≤ l then true else
      (l % 2 == 0 || excludes a l k j) &&
      (u % 2 == 0 || excludes a (u - 1) k j) &&
      checkRange f (a / 2) ((l + 1) / 2) (u / 2) k (j + 1)

private theorem checkRange_sound (f a l u k j : ℕ)
    (h : checkRange f a l u k j = true) (c : ℕ) (hl : l ≤ c) (hu : c < u) :
    ¬ (hamming a c ≤ k ∧ k ≤ hamming a c + j) := by
  induction f generalizing a l u j c with
  | zero =>
    simp [checkRange] at h
    omega
  | succ f ih =>
    have hlu : ¬ u ≤ l := by omega
    simp only [checkRange, if_neg hlu, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, excludes, decide_eq_true_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    intro hc
    by_cases hleft : c = l ∧ l % 2 ≠ 0
    · obtain ⟨rfl, hp⟩ := hleft
      rcases h₁.resolve_left hp with hh | hh <;> omega
    by_cases hright : c = u - 1 ∧ u % 2 ≠ 0
    · obtain ⟨rfl, hp⟩ := hright
      rcases h₂.resolve_left hp with hh | hh <;> omega
    apply ih _ _ _ _ h₃ (c / 2) (by omega) (by omega)
    rw [hamming_step] at hc
    omega

private theorem hop_eq (a c k : ℕ) (ha : a ≤ c) (hh : hamming a c = k)
    (hmin : ∀ d, a ≤ d → d < c → hamming a d ≠ k) : hop a k = c := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ha, hh⟩, ?_⟩
  intro d hd
  change a ≤ d ∧ hamming a d = k at hd
  exact le_of_not_gt (fun h => hmin d hd.1 h hd.2)

private theorem hop_large (a k : ℕ) (ha : a + a < 2^k) :
    hop a k = 2^k - 1 - a := by
  have hc : 2^k - 1 - a < 2^k := by omega
  have ha' : a < 2^k := by omega
  apply hop_eq
  · omega
  · exact (hamming_max k a _ ha' hc).2.mpr (by omega)
  · intro d _ hd hh
    have := (hamming_max k a d ha' (by omega)).2.mp hh
    omega

private def counterexample : ℕ := 591763492022329130796

/-- The minimum and a proper divisor for each distance from 1 through 70. -/
private def smallCases : List (ℕ × ℕ) := [
  (591763492022329130797, 19),
  (591763492022329130799, 3),
  (591763492022329130800, 2),
  (591763492022329130801, 11),
  (591763492022329130803, 13),
  (591763492022329130819, 7),
  (591763492022329130835, 3),
  (591763492022329130963, 229),
  (591763492022329131012, 2),
  (591763492022329131008, 2),
  (591763492022329131009, 3),
  (591763492022329131011, 13),
  (591763492022329131027, 3),
  (591763492022329131091, 195731),
  (591763492022329131219, 3),
  (591763492022329147475, 5),
  (591763492022329147603, 113),
  (591763492022329163987, 89),
  (591763492022329426131, 3),
  (591763492022329950419, 19),
  (591763492022330998995, 3),
  (591763492022332047571, 29),
  (591763492022333096147, 11),
  (591763492022335717587, 3),
  (591763492022336241875, 5),
  (591763492022337290451, 3),
  (591763492022341484755, 5),
  (591763492022408593619, 421),
  (591763492022475702483, 3),
  (591763492022677029075, 3),
  (591763492022744137939, 11783),
  (591763492023012573395, 5),
  (591763492027307540691, 3),
  (591763492031602507987, 4231),
  (591763492035897475283, 11),
  (591763492070257213651, 7),
  (591763492087437082835, 5),
  (591763492104616952019, 3),
  (591763492138976690387, 359),
  (591763492413854597331, 3),
  (591763492688732504275, 5),
  (591763494887755759827, 3),
  (591763499285802270931, 7),
  (591763508081895293139, 3),
  (591763525674081337555, 5),
  (591763560858453426387, 3),
  (591763596042825515219, 569251),
  (591763631227197604051, 1697),
  (591763912702174314707, 11),
  (591764000663104536787, 13),
  (591764018255290581203, 2296602157),
  (591764053439662670035, 5),
  (591764194177151025363, 3),
  (591764475652127736019, 43),
  (591773482851382477011, 3),
  (591782490050637218003, 11),
  (591854547644675145939, 3),
  (591998662832751001811, 11100208607),
  (592142778020826857683, 17),
  (592286893208902713555, 3),
  (592863353961206137043, 13),
  (593439814713509560531, 7),
  (598051500731936948435, 5),
  (607274872768791724243, 443),
  (625721616842501275859, 7),
  (662615104989920379091, 73),
  (736402081284758585555, 5),
  (883976033874434998483, 7),
  (1179123939053787824339, 11),
  (1474271844233140650195, 3)]

private theorem composite_of_divisor {c p : ℕ} (hp : 1 < p) (hpc : p < c)
    (hd : p ∣ c) : ¬ c.Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd p hd with h₁ | h₂ <;> omega

private theorem small_case (k c p : ℕ)
    (ha : counterexample ≤ c) (hh : hamming counterexample c = k)
    (hcheck : checkRange 72 counterexample counterexample c k 0 = true)
    (hp : 1 < p) (hpc : p < c) (hd : p ∣ c) :
    ¬ (hop counterexample k).Prime := by
  rw [hop_eq _ _ _ ha hh]
  · exact composite_of_divisor hp hpc hd
  · intro d h₁ h₂ heq
    exact checkRange_sound _ _ _ _ _ _ hcheck d h₁ h₂ (by omega)

set_option maxHeartbeats 0 in
private theorem small_cases (k : ℕ) (hk : 0 < k) (hk' : k < 71) :
    ¬ (hop counterexample k).Prime := by
  have aux (i : ℕ)
      (h : let (c, p) := smallCases[i - 1]?.getD (0, 0)
           counterexample ≤ c ∧ hamming counterexample c = i ∧
           checkRange 72 counterexample counterexample c i 0 = true ∧
           1 < p ∧ p < c ∧ c % p = 0) : ¬ (hop counterexample i).Prime := by
    dsimp only at h
    obtain ⟨ha, hh, hc, hp, hpc, hd⟩ := h
    exact small_case _ _ _ ha hh hc hp hpc (Nat.dvd_of_mod_eq_zero hd)
  apply aux
  interval_cases k <;> decide

private theorem periodic_divisor (k p d r : ℕ) (hk : k % d = r)
    (hperiod : 2^d ≡ 1 [MOD p]) (hres : counterexample + 1 ≡ 2^r [MOD p])
    (hle : counterexample + 1 ≤ 2^k) :
    p ∣ 2^k - 1 - counterexample := by
  have he : k = d * (k / d) + r := by
    rw [← hk]
    exact (Nat.div_add_mod k d).symm
  have hp : 2^k ≡ 2^r [MOD p] := calc
    2^k = (2^d)^(k/d) * 2^r := by conv_lhs => rw [he, pow_add, pow_mul]
    _ ≡ 1^(k/d) * 2^r [MOD p] := (hperiod.pow _).mul_right _
    _ = 2^r := by simp
  rw [Nat.sub_sub, add_comm 1]
  exact (Nat.modEq_iff_dvd' hle).mp (hres.trans hp.symm)

private theorem large_cases (k : ℕ) (hk : 71 ≤ k) :
    ¬ (hop counterexample k).Prime := by
  have hpow : 2^71 ≤ 2^k := pow_le_pow_right' (by decide) hk
  have hbound : counterexample + counterexample < 2^k :=
    lt_of_lt_of_le (by decide) hpow
  rw [hop_large _ _ hbound]
  have hlarge : 6700417 < 2^k - 1 - counterexample := by
    have hnum : 6700417 + 1 + counterexample < 2^71 := by decide
    omega
  have test (p d r : ℕ) (hm : k % d = r)
      (hp : 1 < p) (hp' : p ≤ 6700417)
      (hperiod : 2^d ≡ 1 [MOD p])
      (hres : counterexample + 1 ≡ 2^r [MOD p]) :
      ¬ (2^k - 1 - counterexample).Prime :=
    composite_of_divisor hp (lt_of_le_of_lt hp' hlarge)
      (periodic_divisor k p d r hm hperiod hres (by omega))
  by_cases h₂ : k % 2 = 0
  · exact test 3 2 0 h₂ (by decide) (by decide) (by decide) (by decide)
  by_cases h₄ : k % 4 = 1
  · exact test 5 4 1 h₄ (by decide) (by decide) (by decide) (by decide)
  by_cases h₈ : k % 8 = 3
  · exact test 17 8 3 h₈ (by decide) (by decide) (by decide) (by decide)
  by_cases h₁₆ : k % 16 = 7
  · exact test 257 16 7 h₁₆ (by decide) (by decide) (by decide) (by decide)
  by_cases h₃₂ : k % 32 = 15
  · exact test 65537 32 15 h₃₂ (by decide) (by decide) (by decide) (by decide)
  by_cases h₆₄ : k % 64 = 31
  · exact test 641 64 31 h₆₄ (by decide) (by decide) (by decide) (by decide)
  exact test 6700417 64 63 (by omega) (by decide) (by decide) (by decide) (by decide)

end OMA.S_oeis_a209332

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a209332.main) := by
  open OMA.S_oeis_a209332 in
  intro h
  obtain ⟨k, hk, hp⟩ := h counterexample (by decide) ⟨295881746011164565398, by decide⟩
  by_cases hsmall : k < 71
  · exact small_cases k hk hsmall hp
  · exact large_cases k (by omega) hp
