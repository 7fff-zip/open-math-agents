import OMAStatements.S_oeis_a338790

-- Reduction oeis-a338790.R1 of A338790: a(n) = rad(n)^2 - sigma(n), where rad(n) is the squarefree kernel of n (A007947) and sigma(n) is the sum of divisors of n (A000203
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Both sides are products over the primes p dividing n: rad(n)^2 is the product of p^2 and
sigma(n) is the product of sigma(p^e) with e the exponent of p. If every exponent is 1 then
sigma(p) = p + 1 < p^2 for each p, so sigma(n) < rad(n)^2 (all squarefree n > 1 are excluded).
If every exponent is at least 2 then sigma(p^e) >= 1 + p + p^2 > p^2, so sigma(n) > rad(n)^2
(all powerful n > 1 are excluded). If n is odd and some exponent is 1 at the prime p, then
sigma(n) is divisible by the even number p + 1 while rad(n)^2 is odd (all odd n > 1 are
excluded). Both values 1 and 1782 are checked. What is left is even n having both a prime of
exponent 1 and a prime of exponent at least 2, split by whether 4 divides n.
-/

namespace OMA.R_oeis_a338790_R1

open OMA.S_oeis_a338790 (rad)
open ArithmeticFunction

/-- n = 2 mod 4 with a square prime factor: the only solution is 1782. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 2 → (∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n) →
    rad n ^ 2 = ArithmeticFunction.sigma 1 n → n = 1782

/-- n divisible by 4 with a prime factor of exponent exactly 1: no solutions. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    rad n ^ 2 ≠ ArithmeticFunction.sigma 1 n

theorem sigma_prod {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) :=
  IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma hn

theorem rad_sq (n : ℕ) : rad n ^ 2 = ∏ p ∈ n.primeFactors, p ^ 2 := by
  unfold rad
  rw [Finset.prod_pow]

theorem sig_one {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 1) = p + 1 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one]
  ring

theorem sig_ge {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : p ^ 2 < sigma 1 (p ^ k) := by
  rw [sigma_one_apply_prime_pow hp]
  have hsub : ({0, 2} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  calc p ^ 2 < p ^ 0 + p ^ 2 := by simp
    _ = ∑ i ∈ ({0, 2} : Finset ℕ), p ^ i := by
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 2)]
    _ ≤ ∑ i ∈ Finset.range (k + 1), p ^ i := Finset.sum_le_sum_of_subset hsub

theorem fact_pos {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  obtain ⟨hpp, hdvd, hn⟩ := Nat.mem_primeFactors.mp hp
  exact hpp.factorization_pos_of_dvd hn hdvd

theorem rad_1782 : rad 1782 = 66 := by
  have h : (1782 : ℕ).primeFactors = {2, 3, 11} := by
    rw [show (1782 : ℕ) = 2 * 3 ^ 4 * 11 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
      Nat.prime_two.primeFactors, (by norm_num : Nat.Prime 11).primeFactors]
    decide
  unfold rad
  rw [h]
  decide

theorem sigma_1782 : sigma 1 1782 = 4356 := by
  rw [sigma_one_apply]
  decide +kernel

/-- The proved part: a solution n > 1 is even with a prime of exponent 1 and a prime of
exponent at least 2. -/
theorem structure_thm (n : ℕ) (h1 : 1 < n) (h : rad n ^ 2 = sigma 1 n) :
    2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q) := by
  have hn : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr h1
  rw [rad_sq, sigma_prod hn] at h
  have E2 : ∃ q ∈ n.primeFactors, 2 ≤ n.factorization q := by
    by_contra hc
    push Not at hc
    have hlt : ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) <
        ∏ p ∈ n.primeFactors, p ^ 2 := by
      apply Finset.prod_lt_prod_of_nonempty _ _ hne
      · intro p hp
        have he : n.factorization p = 1 := by have := fact_pos hp; have := hc p hp; omega
        rw [he, sig_one (Nat.prime_of_mem_primeFactors hp)]
        omega
      · intro p hp
        have he : n.factorization p = 1 := by have := fact_pos hp; have := hc p hp; omega
        have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
        rw [he, sig_one (Nat.prime_of_mem_primeFactors hp)]
        nlinarith
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have E1 : ∃ p ∈ n.primeFactors, n.factorization p = 1 := by
    by_contra hc
    push Not at hc
    have hlt : ∏ p ∈ n.primeFactors, p ^ 2 <
        ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
      apply Finset.prod_lt_prod_of_nonempty _ _ hne
      · intro p hp
        exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos 2
      · intro p hp
        have he : 2 ≤ n.factorization p := by have := fact_pos hp; have := hc p hp; omega
        exact sig_ge (Nat.prime_of_mem_primeFactors hp) he
    rw [h] at hlt
    exact lt_irrefl _ hlt
  refine ⟨?_, E1, E2⟩
  obtain ⟨p, hp, he⟩ := E1
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  by_contra hodd
  have hpodd : ¬ 2 ∣ p := fun h2 => hodd (h2.trans hpd)
  have h2s : 2 ∣ sigma 1 (p ^ n.factorization p) := by
    rw [he, sig_one hpp]
    omega
  have h2r : 2 ∣ ∏ p ∈ n.primeFactors, p ^ 2 := by
    rw [h]
    exact h2s.trans (Finset.dvd_prod_of_mem _ hp)
  rw [Finset.prod_pow] at h2r
  exact hodd ((Nat.prime_two.dvd_of_dvd_pow h2r).trans (Nat.prod_primeFactors_dvd n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338790.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, h⟩
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    right
    have hn : n ≠ 0 := by omega
    obtain ⟨heven, ⟨p, hp, he⟩, ⟨q, hq, hqe⟩⟩ := structure_thm n (by omega) h
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpp := Nat.prime_of_mem_primeFactors hp
    rcases (by omega : n % 4 = 2 ∨ 4 ∣ n) with h4 | h4
    · exact h1 n hpos h4 ⟨q, hqp, (hqp.pow_dvd_iff_le_factorization hn).mpr hqe⟩ h
    · refine absurd h (h2 n hpos h4 ⟨p, hpp, Nat.dvd_of_mem_primeFactors hp, ?_⟩)
      rw [hpp.pow_dvd_iff_le_factorization hn]
      omega
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, ?_⟩
      simp [rad]
    · refine ⟨by norm_num, ?_⟩
      rw [rad_1782, sigma_1782]
      norm_num

end OMA.R_oeis_a338790_R1
