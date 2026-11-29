import OMAStatements.S_oeis_a114847

open OMA.S_oeis_a114847

private theorem exception_bounds {p : ℕ} (hp : p ∈ exceptions) : 10 ≤ p ∧ p < 100 := by
  simp [exceptions] at hp
  omega

private theorem two_digit_check :
    ∀ p : Fin 100, p.val.Prime → 10 ≤ p.val → ((p.val - 2).Prime ↔ p.val ∉ exceptions) := by
  decide

private theorem two_prime_partition {p : ℕ} (hp : p.Prime) (h₁ : 10 ≤ p) :
    HasPrimePartition p 2 ↔ (p - 2).Prime := by
  constructor
  · rintro ⟨parts, hlength, hprime, hsum⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlength
    have ha : a.Prime := hprime a (by simp)
    have hb : b.Prime := hprime b (by simp)
    have hab : a + b = p := by simpa using hsum
    by_cases ha₂ : a = 2
    · rwa [show p - 2 = b by omega]
    by_cases hb₂ : b = 2
    · rwa [show p - 2 = a by omega]
    obtain ⟨i, hi⟩ := ha.odd_of_ne_two ha₂
    obtain ⟨j, hj⟩ := hb.odd_of_ne_two hb₂
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  · intro h
    refine ⟨[2, p - 2], rfl, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Nat.prime_two
      · exact h
    · simp only [List.sum_cons, List.sum_nil, add_zero]
      omega

private theorem enough_for_three (k : ℕ) : 2 * k + 7 ≤ 10 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ + 2 = (k + 2) + 1 by omega, pow_succ]
    omega

private theorem partition_of_large_prime (goldbach : WeakGoldbach) {p : ℕ}
    (hp : p.Prime) (hl : 100 ≤ p) : HasPrimePartition p (digitCount p) := by
  have hd : 2 < digitCount p :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 (by simpa using hl)
  let k := digitCount p - 3
  have hk : k + 3 = digitCount p := by dsimp [k]; omega
  have hpow : 10 ^ (k + 2) ≤ p :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) p).1 (by change k + 2 < digitCount p; omega)
  have hlower : 2 * k + 7 ≤ p := (enough_for_three k).trans hpow
  have hodd : Odd (p - 2 * k) := by
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨j - k, by omega⟩
  obtain ⟨a, b, c, ha, hb, hc, habc⟩ := goldbach (p - 2 * k) (by omega) hodd
  refine ⟨[a, b, c] ++ List.replicate k 2, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  · intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | hq
    · exact ha
    · exact hb
    · exact hc
    · rw [List.eq_of_mem_replicate hq]
      exact Nat.prime_two
  · simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.sum_replicate,
      Nat.nsmul_eq_mul]
    omega

private theorem partition_iff (goldbach : WeakGoldbach) {p : ℕ} (hp : p.Prime) :
    HasPrimePartition p (digitCount p) ↔ p ∉ exceptions := by
  by_cases h₁ : p < 10
  · have hd₁ : digitCount p ≤ 1 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 (by simpa using h₁)
    have hd₀ : 0 < digitCount p :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2
        (by simpa using Nat.succ_le_of_lt hp.pos)
    have hd : digitCount p = 1 := by omega
    constructor
    · intro _ h
      exact (Nat.not_le_of_gt h₁) (exception_bounds h).1
    · intro _
      rw [hd]
      exact ⟨[p], rfl, by simpa, by simp⟩
  by_cases h₂ : p < 100
  · have hd₁ : 1 < digitCount p :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 (by simpa using Nat.le_of_not_gt h₁)
    have hd₂ : digitCount p ≤ 2 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 (by simpa using h₂)
    have hd : digitCount p = 2 := by omega
    rw [hd, two_prime_partition hp (by omega)]
    have h10 : 10 ≤ p := by omega
    exact two_digit_check ⟨p, h₂⟩ hp h10
  constructor
  · intro _ h
    exact h₂ (exception_bounds h).2
  · intro _
    exact partition_of_large_prime goldbach hp (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a114847.main := by
  intro goldbach
  ext p
  change (∃ n : ℕ, 1 ≤ n ∧ prime n = p ∧ HasPrimePartition p (digitCount p)) ↔
    p.Prime ∧ p ∉ exceptions
  constructor
  · rintro ⟨n, _, rfl, h⟩
    have hp : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    exact ⟨hp, (partition_iff goldbach hp).1 h⟩
  · rintro ⟨hp, h⟩
    refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_, (partition_iff goldbach hp).2 h⟩
    simpa [prime] using Nat.nth_count hp
