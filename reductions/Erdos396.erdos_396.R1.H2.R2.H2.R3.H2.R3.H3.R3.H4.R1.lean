import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3

/-!
For primes dividing the factorial modulus, the shifted factors have exactly the
valuations of the corresponding offsets. For the other primes, one upper-half
digit starts a carry and subsequent midpoint-or-higher digits propagate it.
A block of `a` digits therefore yields the required carry count for a prime of
multiplicity `a`. The remaining existence problem concerns such blocks on one
progression.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1

open Finset
open scoped BigOperators

private lemma carry_term {n d : ℕ} (hd : 0 < d) (hc : d ≤ 2 * (n % d)) :
    1 ≤ (2 * n) / d - 2 * (n / d) := by
  have hdiv : 2 * (n / d) + 1 ≤ (2 * n) / d := by
    apply (Nat.le_div_iff_mul_le hd).2
    calc
      (2 * (n / d) + 1) * d = 2 * (d * (n / d)) + d := by
        rw [Nat.add_mul, Nat.one_mul]
        congr 1
        ac_rfl
      _ ≤ 2 * (d * (n / d)) + 2 * (n % d) := Nat.add_le_add_left hc _
      _ = 2 * n := by rw [← Nat.mul_add, Nat.div_add_mod]
  omega

private lemma carry_count_le {n p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hlog : ∀ j ∈ s, 1 ≤ j ∧ j ≤ Nat.log p (2 * n))
    (hc : ∀ j ∈ s, p ^ j ≤ 2 * (n % p ^ j)) :
    s.card ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  calc
    s.card = ∑ _j ∈ s, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ s, ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
      sum_le_sum fun j hj => carry_term (pow_pos hp.pos _) (hc j hj)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j hj => mem_Icc.mpr (hlog j hj))
      (fun _ _ _ => Nat.zero_le _)

private lemma carry_block {n p r a : ℕ} (hstart : p ≤ 2 * ((n / p ^ r) % p))
    (hnext : ∀ j, r < j → j < r + a → p ≤ 2 * ((n / p ^ j) % p) + 1)
    (s : ℕ) (hs : s < a) : p ^ (r + s + 1) ≤ 2 * (n % p ^ (r + s + 1)) := by
  induction s with
  | zero =>
    rw [Nat.add_zero, Nat.mod_pow_succ, Nat.pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hstart
      _ = 2 * (p ^ r * ((n / p ^ r) % p)) := by ac_rfl
      _ ≤ 2 * (n % p ^ r + p ^ r * ((n / p ^ r) % p)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
  | succ s ih =>
    have hprev := ih (by omega)
    have hdigit := hnext (r + s + 1) (by omega) (by omega)
    rw [show r + (s + 1) + 1 = r + s + 1 + 1 by omega, Nat.mod_pow_succ, Nat.pow_succ]
    let d := p ^ (r + s + 1)
    let digit := (n / d) % p
    calc
      d * p ≤ d * (2 * digit + 1) := Nat.mul_le_mul_left _ hdigit
      _ = 2 * (d * digit) + d := by
        rw [Nat.mul_add, Nat.mul_one]
        congr 1
        ac_rfl
      _ ≤ 2 * (d * digit) + 2 * (n % d) := Nat.add_le_add_left hprev _
      _ = 2 * (n % d + d * digit) := by rw [Nat.mul_add, Nat.add_comm]

/-- A digit starting a carry and `a - 1` digits preserving it yield `a` carries. -/
def H1 : Prop :=
  ∀ n p r a : ℕ, p.Prime →
    p ≤ 2 * ((n / p ^ r) % p) →
    (∀ j, r < j → j < r + a → p ≤ 2 * ((n / p ^ j) % p) + 1) →
    a ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- The factorial-square congruence fixes the valuations of the window. -/
def H2 : Prop :=
  ∀ B n i p : ℕ, p.Prime → p ≤ B → i + 1 ≤ B → i < n →
    B.factorial ^ 2 ∣ n + 1 → (n - i).factorization p = (i + 1).factorization p

/-- Search the factorial-square progression for digit blocks at primes above its modulus cutoff. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧ (2 * (k + 1)).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * (k + 1) < p → ∀ i ≤ k, ∀ a : ℕ,
      0 < a → p ^ a ∣ n - i → ∃ r : ℕ,
        p ≤ 2 * ((n / p ^ r) % p) ∧
        ∀ j, r < j → j < r + a → p ≤ 2 * ((n / p ^ j) % p) + 1

theorem digit_block : H1 := by
  intro n p r a hp hstart hnext
  let s := Ico (r + 1) (r + a + 1)
  have hc (j : ℕ) (hj : j ∈ s) : p ^ j ≤ 2 * (n % p ^ j) := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp hj
    have hj_eq : r + (j - (r + 1)) + 1 = j := by omega
    simpa only [hj_eq] using carry_block hstart hnext (j - (r + 1)) (by omega)
  have hlog (j : ℕ) (hj : j ∈ s) : 1 ≤ j ∧ j ≤ Nat.log p (2 * n) := by
    refine ⟨by have := (mem_Ico.mp hj).1; omega, ?_⟩
    apply Nat.le_log_of_pow_le hp.one_lt
    exact (hc j hj).trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _))
  have hcard : s.card = a := by
    dsimp [s]
    rw [Nat.card_Ico]
    omega
  simpa only [hcard] using carry_count_le hp hlog hc

theorem factorial_square_stability : H2 := by
  intro B n i p hp hpB hiB hin hm
  have hi : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have hn : n - i ≠ 0 := by omega
  let a := (i + 1).factorization p
  have ha : p ^ a ∣ i + 1 := (hp.pow_dvd_iff_le_factorization hi).2 le_rfl
  have ha' : p ^ (a + 1) ∣ n + 1 := by
    apply dvd_trans _ hm
    rw [pow_succ, pow_two]
    exact Nat.mul_dvd_mul (ha.trans (Nat.dvd_factorial (Nat.succ_pos i) hiB))
      (Nat.dvd_factorial hp.pos hpB)
  have hb : p ^ a ∣ n - i := by
    have hprev : p ^ a ∣ p ^ (a + 1) := by rw [pow_succ]; exact dvd_mul_right _ _
    simpa only [show n + 1 - (i + 1) = n - i by omega] using
      Nat.dvd_sub (hprev.trans ha') ha
  apply le_antisymm
  · by_contra h
    have hpow := (hp.pow_dvd_iff_le_factorization hn).2 (show a + 1 ≤ _ by omega)
    have hsub := Nat.dvd_sub ha' hpow
    rw [show n + 1 - (n - i) = i + 1 by omega] at hsub
    have := (hp.pow_dvd_iff_le_factorization hi).1 hsub
    omega
  · exact (hp.pow_dvd_iff_le_factorization hn).1 hb

private lemma window_factorization {n B k p : ℕ} (h2 : H2) (hn : k + 1 ≤ n)
    (hkB : k + 1 ≤ B) (hp : p.Prime) (hpB : p ≤ B) (hm : B.factorial ^ 2 ∣ n + 1) :
    (k + 1).factorial.factorization p + (n.choose (k + 1)).factorization p =
      (k + 1).factorial.factorization p := by
  calc
    _ = (n.descFactorial (k + 1)).factorization p := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne', Finsupp.add_apply]
    _ = ∑ i ∈ range (k + 1), (n - i).factorization p := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply]
      intro i hi
      have := mem_range.mp hi
      omega
    _ = ∑ i ∈ range (k + 1), (i + 1).factorization p := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      exact h2 B n i p hp hpB (by omega) (by omega) hm
    _ = _ := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply]
      intro i _
      exact Nat.succ_ne_zero i

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3.H4 := by
  intro h1 h2 h3 _ _ hlog _ hseed k hk
  obtain ⟨n, hn, hm, hblocks⟩ := h3 k hk
  have hnpos : 0 < n := by omega
  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp hpk
    rw [window_factorization (B := 2 * (k + 1)) h2 hn (by omega) hp (by omega) hm]
    have hd : p ^ ((k + 1).factorial.factorization p) ∣ n + 1 := by
      apply dvd_trans ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).2 le_rfl)
      exact (Nat.factorial_dvd_factorial (by omega)).trans
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hm)
    refine (hseed p n _ hp hnpos hd).trans (carry_count_le hp ?_ ?_)
    · intro j hj
      obtain ⟨hj, hc⟩ := mem_filter.mp hj
      exact ⟨(mem_Ico.mp hj).1, hlog n p j hp (by omega) hc⟩
    · intro j hj
      exact (mem_filter.mp hj).2
  · intro p hp hpk i hi
    by_cases hpB : p ≤ 2 * (k + 1)
    · rw [h2 _ n i p hp hpB (by omega) (by omega) hm,
        Nat.factorization_eq_zero_of_lt (show i + 1 < p by omega)]
      exact Nat.zero_le _
    · by_cases ha : (n - i).factorization p = 0
      · rw [ha]
        exact Nat.zero_le _
      · have hd : p ^ ((n - i).factorization p) ∣ n - i :=
          (hp.pow_dvd_iff_le_factorization (by omega)).2 le_rfl
        obtain ⟨r, hstart, hnext⟩ := hblocks p hp (by omega) i hi _ (by omega) hd
        exact h1 n p r _ hp hstart hnext

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1
