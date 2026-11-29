import OMAStatements.S_oeis_a175764

namespace OMA.S_oeis_a175764




theorem nextLargest_eq {m : ℕ} (hm : 2 ≤ m) : nextLargest m = m / m.minFac := by
  apply le_antisymm
  · apply Finset.sup_le
    intro e he
    rw [Nat.mem_properDivisors] at he
    obtain ⟨⟨c, hc⟩, hlt⟩ := he
    have hc2 : 2 ≤ c := by
      by_contra hc2
      push_neg at hc2
      interval_cases c <;> simp at hc <;> omega
    have hcm : c ∣ m := ⟨e, by rw [hc]; ring⟩
    have hmin : m.minFac ≤ c := Nat.minFac_le_of_dvd hc2 hcm
    have he' : e = m / c := by rw [hc, Nat.mul_div_cancel _ (by omega)]
    show e ≤ m / m.minFac
    rw [he']
    exact Nat.div_le_div_left hmin (Nat.minFac_pos m)
  · apply Finset.le_sup (f := id)
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd m),
      Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt⟩

theorem f_eq (k : ℕ) : f k = (k ^ 2 + 4).minFac := by
  unfold f
  have h2 : 2 ≤ k ^ 2 + 4 := by
    have := Nat.zero_le (k ^ 2)
    omega
  rw [nextLargest_eq h2]
  exact Nat.div_div_self (Nat.minFac_dvd _) (by omega)

theorem sq4_mod (k r : ℕ) : (k ^ 2 + 4) % r = ((k % r) ^ 2 + 4) % r :=
  (((Nat.mod_modEq k r).pow 2).add_right 4).symm

theorem minFac_eq_of {m q : ℕ} (hq : q.Prime) (hqm : q ∣ m)
    (hlow : ∀ r, r.Prime → r < q → ¬ r ∣ m) : m.minFac = q := by
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hq.one_lt.ne' (Nat.dvd_one.mp hqm)
  have hle : m.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
  by_contra hne
  exact hlow m.minFac (Nat.minFac_prime hm1) (lt_of_le_of_ne hle hne) (Nat.minFac_dvd m)

theorem notp {k r : ℕ} (hr : 0 < r) (h : ∀ s < r, (s ^ 2 + 4) % r = 0 → k % r ≠ s) :
    ¬ r ∣ k ^ 2 + 4 :=
  fun d => h _ (Nat.mod_lt k hr) (by rw [← sq4_mod]; exact Nat.mod_eq_zero_of_dvd d) rfl

/-- First conjecture: a(n) = 1 for n > 29 with n mod 10 in {0,1,2,4,6,8,9}. -/
theorem conjecture_one (n : ℕ) (hn : 29 < n)
    (hc : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 4 ∨ n % 10 = 6 ∨ n % 10 = 8 ∨
      n % 10 = 9) :
    IsLeast {t : ℕ | Target (f^[t] n)} 1 := by
  refine ⟨?_, fun t ht => Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp [Target] at ht; omega)⟩
  show Target (f n)
  rw [f_eq]
  by_cases he : n % 2 = 0
  · exact Or.inl (minFac_eq_of Nat.prime_two (Nat.dvd_of_mod_eq_zero (by simp [sq4_mod, he]))
      (fun r hr h2 => by interval_cases r <;> norm_num at hr))
  · refine Or.inr (Or.inl (minFac_eq_of (by norm_num) (Nat.dvd_of_mod_eq_zero ?_) fun r hr hr5 => ?_))
    · rw [sq4_mod]
      rcases (by omega : n % 5 = 1 ∨ n % 5 = 4) with h | h <;> simp [h]
    · interval_cases r <;> first | (norm_num at hr; done) |
        exact notp (by norm_num) (by intro s hs; interval_cases s <;> simp <;> omega)

theorem cs : f 13 = 173 ∧ f 173 = 37 ∧ f 37 = 1373 ∧ f 1373 = 1217 ∧ f 1217 = 97 ∧
    f 97 = 9413 ∧ f 9413 = 89 ∧ f 89 = 5 := by
  simp only [f_eq]; norm_num

/-- Second conjecture: a(n) = 9 for n mod 130 in {3,23,55,75,107,127}. -/
theorem conjecture_nine (n : ℕ)
    (hc : n % 130 = 3 ∨ n % 130 = 23 ∨ n % 130 = 55 ∨ n % 130 = 75 ∨ n % 130 = 107 ∨
      n % 130 = 127) :
    IsLeast {t : ℕ | Target (f^[t] n)} 9 := by
  have hfn : f n = 13 := by
    rw [f_eq]
    refine minFac_eq_of (by norm_num) (Nat.dvd_of_mod_eq_zero ?_) fun r hr hr13 => ?_
    · rw [sq4_mod]
      rcases (by omega : n % 13 = 3 ∨ n % 13 = 10) with h | h <;> simp [h]
    · interval_cases r <;> first | (norm_num at hr; done) |
        exact notp (by norm_num) (by intro s hs; interval_cases s <;> simp <;> omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := cs
  refine ⟨by simp [Function.iterate_succ_apply', hfn, c1, c2, c3, c4, c5, c6, c7, c8, Target],
    fun t ht => ?_⟩
  by_contra! hlt
  interval_cases t <;> simp [Function.iterate_succ_apply', hfn, c1, c2, c3, c4, c5, c6, c7,
    Target] at ht <;> omega

end OMA.S_oeis_a175764

theorem OMA.solution : type_of% @OMA.S_oeis_a175764.main :=
  ⟨fun n hn hc => OMA.S_oeis_a175764.conjecture_one n hn hc,
    fun n hc => OMA.S_oeis_a175764.conjecture_nine n hc⟩
