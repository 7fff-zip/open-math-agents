import OMAStatements.S_oeis_a008474
import Mathlib

open OMA.S_oeis_a008474

theorem OMA.a008474_pow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) : a (p ^ k) = p + k := by
  unfold a
  rw [Nat.primeFactors_prime_pow hk hp, Finset.sum_singleton, Nat.Prime.factorization_pow hp]
  simp

theorem OMA.a008474_mul (u v : ℕ) (hu : 1 < u) (hv : 1 < v) (h : Nat.Coprime u v) :
    a (u * v) = a u + a v := by
  unfold a
  rw [Nat.Coprime.primeFactors_mul h, Finset.sum_union (Nat.Coprime.disjoint_primeFactors h),
    Nat.factorization_mul_of_coprime h]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hpu := Nat.mem_primeFactors.mp hp
    have : v.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpv
      have hg : Nat.gcd u v = 1 := h
      have := Nat.dvd_gcd hpu.2.1 hpv
      rw [hg] at this
      exact hpu.1.one_lt.ne' (Nat.dvd_one.mp this)
    simp [this]
  · apply Finset.sum_congr rfl
    intro p hp
    have hpv := Nat.mem_primeFactors.mp hp
    have : u.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpu
      have hg : Nat.gcd u v = 1 := h
      have := Nat.dvd_gcd hpu hpv.2.1
      rw [hg] at this
      exact hpv.1.one_lt.ne' (Nat.dvd_one.mp this)
    simp [this]

theorem OMA.a008474_powbound (p : ℕ) (hp : 2 ≤ p) : ∀ k : ℕ, 1 ≤ k → p + k ≤ p ^ k + 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp
    · have h1 := ih hpos
      have h2 : 2 * p ^ k ≤ p ^ (k + 1) := by
        calc 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
          _ = p ^ (k + 1) := by ring
      have h3 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
      omega

theorem OMA.a008474_powbound2 (p : ℕ) (hp : 2 ≤ p) :
    ∀ k : ℕ, 2 ≤ k → p + k ≤ p ^ k / 2 + 4 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have hk1 : k = 1 := by omega
      subst hk1
      show p + 2 ≤ p ^ 2 / 2 + 4
      have : 2 * p ≤ p ^ 2 := by nlinarith
      omega
    · have h1 := ih hge
      have h2 : 2 * p ^ k ≤ p ^ (k + 1) := by
        calc 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
          _ = p ^ (k + 1) := by ring
      have h3 : 4 ≤ p ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
          _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hge
      omega

/-- Upper bounds: `a n ≤ n + 1`, and `a n ≤ n / 2 + 4` for composite `n`. -/
theorem OMA.a008474_upper (n : ℕ) :
    (2 ≤ n → a n ≤ n + 1) ∧ (2 ≤ n → ¬ n.Prime → a n ≤ n / 2 + 4) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hp2 := hp.two_le
    rw [OMA.a008474_pow p k hp (by omega)]
    refine ⟨fun _ => OMA.a008474_powbound p hp2 k hk, fun _ hnp => ?_⟩
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have : k = 1 := by omega
      subst this
      exact absurd (by simpa using hp) hnp
    · exact OMA.a008474_powbound2 p hp2 k hge
  | zero => exact ⟨fun h => by omega, fun h => by omega⟩
  | one => exact ⟨fun h => by omega, fun h => by omega⟩
  | coprime u v hu hv huv ihu ihv =>
    have h1 := ihu.1 (by omega)
    have h2 := ihv.1 (by omega)
    rw [OMA.a008474_mul u v hu hv huv]
    have key : 2 * u + 2 * v ≤ u * v + 4 := by nlinarith
    have key2 : u + v + 1 ≤ u * v := by
      rcases Nat.lt_or_ge u 3 with h | h
      · have hu2 : u = 2 := by omega
        subst hu2
        have hv2 : v ≠ 2 := by
          rintro rfl
          exact absurd huv (by decide)
        omega
      · nlinarith
    exact ⟨fun _ => by omega, fun _ _ => by omega⟩

/-- Lower bounds: `3 ≤ a n` for `n ≥ 2`, and `5 ≤ a n` for `n ≥ 5`. -/
theorem OMA.a008474_lower (n : ℕ) : (2 ≤ n → 3 ≤ a n) ∧ (5 ≤ n → 5 ≤ a n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hp2 := hp.two_le
    rw [OMA.a008474_pow p k hp (by omega)]
    refine ⟨fun _ => by omega, fun h5 => ?_⟩
    by_contra hlt
    have hpk : p + k ≤ 4 := by omega
    have : p ^ k ≤ 4 := by
      have hk3 : k ≤ 2 := by omega
      interval_cases k
      · simp; omega
      · have : p ≤ 2 := by omega
        have : p = 2 := by omega
        subst this; norm_num
    omega
  | zero => exact ⟨fun h => by omega, fun h => by omega⟩
  | one => exact ⟨fun h => by omega, fun h => by omega⟩
  | coprime u v hu hv huv ihu ihv =>
    have h1 := ihu.1 (by omega)
    have h2 := ihv.1 (by omega)
    rw [OMA.a008474_mul u v hu hv huv]
    exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem OMA.a008474_prime (p : ℕ) (hp : p.Prime) : a p = p + 1 := by
  have := OMA.a008474_pow p 1 hp (by norm_num)
  simpa using this

theorem OMA.solution : type_of% @OMA.S_oeis_a008474.main := by
  have a8 : a 8 = 5 := by
    have := OMA.a008474_pow 2 3 Nat.prime_two (by norm_num)
    simpa using this
  have a7 : a 7 = 8 := OMA.a008474_prime 7 (by norm_num)
  have a6 : a 6 = 7 := by
    have := OMA.a008474_mul 2 3 (by norm_num) (by norm_num) (by norm_num)
    rw [OMA.a008474_prime 2 Nat.prime_two, OMA.a008474_prime 3 Nat.prime_three] at this
    simpa using this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h5 : m = 5
    · exact ⟨0, by simp [h5]⟩
    by_cases h8 : m = 8
    · exact ⟨1, by simp [h8, a8]⟩
    by_cases h7 : m = 7
    · exact ⟨2, by simp [h7, a7, a8]⟩
    by_cases h6 : m = 6
    · exact ⟨3, by simp [h6, a6, a7, a8]⟩
    have hm9 : 9 ≤ m := by omega
    by_cases hprime : m.Prime
    · have e1 : a m = m + 1 := OMA.a008474_prime m hprime
      have hnp : ¬ (m + 1).Prime := by
        intro h
        have hodd := Nat.Prime.eq_one_or_self_of_dvd h 2
          (by
            rcases Nat.Prime.eq_two_or_odd hprime with h2 | hodd
            · omega
            · omega)
        omega
      have hup := (OMA.a008474_upper (m + 1)).2 (by omega) hnp
      have hlo := (OMA.a008474_lower (m + 1)).2 (by omega)
      have m9 : m ≠ 9 := by rintro rfl; exact absurd hprime (by norm_num)
      have m10 : m ≠ 10 := by rintro rfl; exact absurd hprime (by norm_num)
      obtain ⟨k, hk⟩ := ih (a (m + 1)) (by omega) (by omega)
      exact ⟨k + 2, by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e1]
        exact hk⟩
    · have hup := (OMA.a008474_upper m).2 (by omega) hprime
      have hlo := (OMA.a008474_lower m).2 (by omega)
      obtain ⟨k, hk⟩ := ih (a m) (by omega) (by omega)
      exact ⟨k + 1, by
        rw [Function.iterate_succ_apply]
        exact hk⟩
