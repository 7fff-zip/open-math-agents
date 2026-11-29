import OMAStatements.S_oeis_a321576

-- Reduction oeis-a321576.R1 of A321576: a(n) is the smallest b > 1 such that b^n - (b-1)^n has all divisors d == 1 (mod n).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: for every divisor a > 1 of n, 2^a - 1 divides 2^n - 1, and 2^a - 1 is 1 mod n
-- only when n divides 2^a - 2. So every composite n having a divisor a > 1 with n not dividing
-- 2^a - 2 is settled with d = 2^a - 1. This covers all even n (a = 2), all n that are not
-- base-2 Fermat pseudoprimes (a = n), and all n with a prime factor p such that 2^p < n + 2.
-- For a prime power n = p^k (k at least 2) the leftover condition at a = p forces p odd and
-- p^k dividing 2^(p-1) - 1, a Wieferich-type condition (H1).
-- Also settled: any n with a divisor a > 1 such that some prime factor q of 2^a - 1 is not
-- 1 mod n (take d = q); e.g. 341 = 11 * 31 via q = 23 dividing 2^11 - 1.
-- Left open: odd composite n with, for all divisors a > 1, n dividing 2^a - 2 and every
-- prime factor of 2^a - 1 being 1 mod n (H1: prime powers, H2: the rest).

namespace OMA.R_oeis_a321576_R1

/-- Prime powers `p^k`, `k ≥ 2`, with the Wieferich-type condition `p^k ∣ 2^(p-1) - 1`. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 2 ≤ k → p ^ k ∣ 2 ^ (p - 1) - 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → q ≡ 1 [MOD p ^ k]) →
    ∃ d : ℕ, d ∣ 2 ^ (p ^ k) - 1 ∧ ¬ (d ≡ 1 [MOD p ^ k])

/-- Composite non-prime-powers `n` with `n ∣ 2^a - 2` and every prime factor of `2^a - 1`
congruent to `1` mod `n`, for every divisor `a > 1` of `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Nat.Prime n → ¬ IsPrimePow n →
    (∀ a : ℕ, a ∣ n → 1 < a → n ∣ 2 ^ a - 2) →
    (∀ a : ℕ, a ∣ n → 1 < a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a - 1 → q ≡ 1 [MOD n]) →
    ∃ d : ℕ, d ∣ 2 ^ n - 1 ∧ ¬ (d ≡ 1 [MOD n])

lemma two_pow_sub_one_dvd {a n : ℕ} (h : a ∣ n) : 2 ^ a - 1 ∣ 2 ^ n - 1 :=
  Nat.pow_sub_one_dvd_pow_sub_one 2 h

lemma dvd_of_modEq_one {a n : ℕ} (ha : 1 ≤ a) (h : 2 ^ a - 1 ≡ 1 [MOD n]) :
    n ∣ 2 ^ a - 2 := by
  have h2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h1 : 1 ≤ 2 ^ a - 1 := by omega
  have hd := (Nat.modEq_iff_dvd' h1).mp h.symm
  have e : 2 ^ a - 1 - 1 = 2 ^ a - 2 := by omega
  rwa [e] at hd

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321576.main := by
  intro h1 h2 n hn hnp
  by_cases hall : ∀ a : ℕ, a ∣ n → 1 < a → n ∣ 2 ^ a - 2
  · by_cases hq : ∀ a : ℕ, a ∣ n → 1 < a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a - 1 → q ≡ 1 [MOD n]
    swap
    · push Not at hq
      obtain ⟨a, ha, ha1, q, hqp, hqd, hqn⟩ := hq
      exact ⟨q, dvd_trans hqd (two_pow_sub_one_dvd ha), hqn⟩
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with hlt | hge
        · have hk1 : k = 1 := by omega
          subst hk1
          exact (hnp (by rw [pow_one]; exact hp)).elim
        · exact hge
      have hp2 : p ≠ 2 := by
        rintro rfl
        have hd2 := hall 2 (dvd_pow_self 2 (by omega)) (by norm_num)
        have h4 : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk2
        norm_num at hd2
        have hle1 := Nat.le_of_dvd (by norm_num) hd2
        have hle2 := Nat.le_of_dvd (by positivity) h4
        norm_num at hle2
        omega
      have hdiv := hall p (dvd_pow_self p (by omega)) hp.one_lt
      have hcop : Nat.Coprime (p ^ k) 2 :=
        Nat.Coprime.pow_left k ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
      have e : 2 ^ p - 2 = 2 * (2 ^ (p - 1) - 1) := by
        have hp1 := hp.one_lt
        have hs : 2 ^ p = 2 * 2 ^ (p - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
        omega
      rw [e] at hdiv
      exact h1 p k hp hk2 (hcop.dvd_of_dvd_mul_left hdiv)
        (fun q hqp hqd => hq p (dvd_pow_self p (by omega)) hp.one_lt q hqp hqd)
    · exact h2 n hn hnp hpp hall hq
  · push Not at hall
    obtain ⟨a, ha, ha1, hna⟩ := hall
    exact ⟨2 ^ a - 1, two_pow_sub_one_dvd ha, fun hm => hna (dvd_of_modEq_one (by omega) hm)⟩

end OMA.R_oeis_a321576_R1
