import OMAStatements.S_oeis_a228096

namespace OMA.S_oeis_a228096

open Filter
private theorem q_mem_p (m : ℕ) (hm : Q m) (hne : m ≠ 3) : P m := by
  refine ⟨hm.1, hm.2.2, ?_⟩
  intro l hl hp
  have hmod (s : List ℕ) : Nat.ofDigits 10 s % 3 = s.sum % 3 := by
    rw [Nat.ofDigits_mod, show 10 % 3 = 1 by decide, Nat.ofDigits_one]
  have hdiv : 3 ∣ Nat.ofDigits 10 l := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod, hl.sum_eq, ← hmod, Nat.ofDigits_digits]
    exact Nat.dvd_iff_mod_eq_zero.mp hm.2.1
  have hthree := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp hdiv
  have hrecover : Nat.digits 10 (Nat.ofDigits 10 l) = l := by
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun d hd => Nat.digits_lt_base (by decide) (hl.mem_iff.mp hd)
    · intro h
      have ho := hm.2.2 _ (hl.mem_iff.mp (List.getLast_mem h))
      exact fun hz => (by decide : ¬ Odd (0 : ℕ)) (hz ▸ ho)
  have hl' : l = [3] := by
    rw [← hthree] at hrecover
    exact hrecover.symm
  have hm' : Nat.digits 10 m = [3] := List.perm_singleton.mp (hl' ▸ hl.symm)
  apply hne
  rw [← Nat.ofDigits_digits 10 m, hm']
  decide


private theorem p_one : P 1 := by
  have hd : Nat.digits 10 1 = [1] := by decide
  refine ⟨by decide, ?_, ?_⟩
  · simp
  · intro l hl
    rw [hd] at hl
    rw [List.perm_singleton.mp hl]
    decide

private theorem p_fiftyFive : P 55 := by
  have hd : Nat.digits 10 55 = [5, 5] := by decide
  refine ⟨by decide, ?_, ?_⟩
  · norm_num [hd]
  · intro l hl
    rw [hd] at hl
    have hlen := hl.length_eq
    have hmem : ∀ d ∈ l, d = 5 := by
      intro d hd'
      simpa using hl.mem_iff.mp hd'
    have heq : l = [5, 5] := by
      rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
      · simp at hlen
      · simp at hlen
      · have ht : t = [] := by simpa using hlen
        subst t
        simp [hmem x (by simp), hmem y (by simp)]
    rw [heq]
    decide

private theorem q_unbounded : ∀ k : ℕ, ∃ n, Q n ∧ k < n := by
  intro k
  induction k with
  | zero =>
    refine ⟨9, ⟨by decide, by decide, ?_⟩, by decide⟩
    rw [show Nat.digits 10 9 = [9] by decide]
    norm_num
  | succ k ih =>
    obtain ⟨n, ⟨hn, hdiv, hd⟩, hk⟩ := ih
    refine ⟨9 + 10 * n, ⟨by omega, ?_, ?_⟩, by omega⟩
    · exact dvd_add (by decide) (dvd_mul_of_dvd_right hdiv _)
    · rw [Nat.digits_add 10 (by decide) 9 n (by decide) (Or.inl (by decide))]
      intro d h
      rcases List.mem_cons.mp h with rfl | h
      · decide
      · exact hd d h

private theorem digit_gap (k n : ℕ) (hn : 10 ^ (k + 1) ≤ n)
    (hd : ∀ d ∈ Nat.digits 10 n, Odd d) : 11 * 10 ^ k ≤ n := by
  induction k generalizing n with
  | zero =>
    by_contra! h
    have he : n = 10 := by norm_num at hn h; omega
    subst n
    exact (by decide : ¬ Odd (0 : ℕ)) (hd 0 (by simp))
  | succ k ih =>
    have hpow : 0 < (10 : ℕ) ^ (k + 1 + 1) := by positivity
    have hn' : 0 < n := lt_of_lt_of_le hpow hn
    rw [Nat.digits_def' (by decide : 1 < 10) hn'] at hd
    have hq : 10 ^ (k + 1) ≤ n / 10 := by
      apply (Nat.le_div_iff_mul_le (by decide)).2
      simpa only [pow_succ] using hn
    have hb := ih (n / 10) hq (fun d hm => hd d (List.mem_cons_of_mem _ hm))
    rw [pow_succ]
    omega

-- Replace 3 with 1 and reserve 55 as an extra member of P.
open scoped Classical in
private theorem count_lt (t : ℕ) (ht : 55 < t) :
    Nat.count Q t < Nat.count P t := by
  classical
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  let s := (Finset.range t).filter Q
  let u := (Finset.range t).filter P
  let f : ℕ → ℕ := fun x => if x = 3 then 1 else x
  change s.card < u.card
  have hm : Set.MapsTo f (↑s : Set ℕ) (↑(u.erase 55) : Set ℕ) := by
    intro x hx
    obtain ⟨hxt, hxq⟩ := Finset.mem_filter.mp (show x ∈ s from hx)
    have hx55 : x ≠ 55 := by
      rintro rfl
      exact (by decide : ¬ 3 ∣ 55) hxq.2.1
    apply Finset.mem_coe.mpr
    apply Finset.mem_erase.mpr
    by_cases h : x = 3
    · simp [f, h, u, p_one, show 1 < t by omega]
    · simp [f, h, hx55, u, hxt, q_mem_p x hxq h]
  have hi : (↑s : Set ℕ).InjOn f := by
    intro x hx y hy h
    have hx1 : x ≠ 1 := by
      intro he
      have hq := (Finset.mem_filter.mp (show x ∈ s from hx)).2
      exact (by decide : ¬ 3 ∣ 1) (he ▸ hq).2.1
    have hy1 : y ≠ 1 := by
      intro he
      have hq := (Finset.mem_filter.mp (show y ∈ s from hy)).2
      exact (by decide : ¬ 3 ∣ 1) (he ▸ hq).2.1
    dsimp [f] at h
    split at h <;> split at h <;> omega
  have hc := Finset.card_le_card_of_injOn f hm hi
  have h55 : 55 ∈ u := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, p_fiftyFive⟩
  exact hc.trans_lt (Finset.card_lt_card (Finset.erase_ssubset h55))

private theorem asymptotic_counterexample :
    ¬ Asymptotics.IsEquivalent atTop (fun n => (a n : ℝ)) (fun n => (b n : ℝ)) := by
  classical
  intro he
  have hQi : (Set.ofPred Q).Infinite := by
    apply Set.infinite_iff_exists_gt.mpr
    exact q_unbounded
  have hbpos (n : ℕ) : 0 < b n := (Nat.nth_mem_of_infinite hQi (n - 1)).1
  have hz : ∀ᶠ n : ℕ in atTop, (b n : ℝ) ≠ 0 :=
    Eventually.of_forall fun n => ne_of_gt (by exact_mod_cast hbpos n)
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp he
  have hev : ∀ᶠ n : ℕ in atTop, (21 / 22 : ℝ) < (a n : ℝ) / (b n : ℝ) :=
    (tendsto_order.mp hlim).1 _ (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let k := 55 + Nat.nth Q N
  let t : ℕ := 10 ^ (k + 1)
  have ht : k + 1 < t := Nat.lt_pow_self (by decide)
  have h55 : 55 < t := by dsimp [k] at ht; omega
  have hNth : Nat.nth Q N < t := by dsimp [k] at ht; omega
  -- The first member of Q at or above the cutoff has zero-based index j.
  let j := Nat.count Q t
  have hj : N ≤ j := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.count_le_iff_le_nth hQi).mp (show Nat.count Q t ≤ N by omega))) hNth
  have ha : a (j + 1) < t := by
    simpa [a] using Nat.nth_lt_of_lt_count (count_lt t h55)
  have hb : t ≤ b (j + 1) := by
    simpa [b, j] using Nat.le_nth_count hQi t
  have hb' : 11 * 10 ^ k ≤ b (j + 1) :=
    digit_gap k _ hb (Nat.nth_mem_of_infinite hQi _).2.2
  have haR : (a (j + 1) : ℝ) < (10 : ℝ) ^ k * 10 := by
    rw [← pow_succ]
    exact_mod_cast ha
  have hbR : 11 * (10 : ℝ) ^ k ≤ (b (j + 1) : ℝ) := by exact_mod_cast hb'
  have hr := hN (j + 1) (by omega)
  have hbposR : 0 < (b (j + 1) : ℝ) := by exact_mod_cast hbpos (j + 1)
  have hr' := (lt_div_iff₀ hbposR).mp hr
  linarith

private theorem counterexample : ¬ (type_of% @main) := by
  rintro ⟨_, he⟩
  exact asymptotic_counterexample he

end OMA.S_oeis_a228096

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228096.main) :=
  OMA.S_oeis_a228096.counterexample
