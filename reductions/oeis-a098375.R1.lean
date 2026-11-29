import OMAStatements.S_oeis_a098375

/-!
# Reduction of A098375 (a Bernoulli-number primality criterion)

Prime direction: for a prime `p = 2k + 1`, von Staudt-Clausen gives
`B_{2k} = I - 1/p - ∑_{q} 1/q` over primes `q ≠ p` with `q - 1 ∣ 2k`. By Fermat each such `q`
divides `A = p^(2k) - 1`, so
`p A B_{2k} - 1 = p (A I - p^(2k-1) - ∑_q A/q)` is `p` times an integer.
Even `n ≥ 4`: `B_{n-1} = 0`, so the expression is `-1`, which is not a multiple of `n`.
The odd composite case is split by whether `n` is squarefree.
-/

namespace OMA.R_oeis_a098375_R1

open Finset

/-- No odd non-squarefree `n ≥ 3` satisfies the congruence. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ¬ Squarefree n →
    ¬ ∃ z : ℤ, (n : ℚ) * ((n : ℚ) ^ (n - 1) - 1) * bernoulli (n - 1) - 1 = n * z

/-- An odd squarefree `n ≥ 3` satisfying the congruence is prime. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → Squarefree n →
    (∃ z : ℤ, (n : ℚ) * ((n : ℚ) ^ (n - 1) - 1) * bernoulli (n - 1) - 1 = n * z) → n.Prime

theorem prime_dir (k : ℕ) (hk : 1 ≤ k) (hp : (2 * k + 1).Prime) :
    ∃ z : ℤ, ((2 * k + 1 : ℕ) : ℚ) * (((2 * k + 1 : ℕ) : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) - 1 =
      ((2 * k + 1 : ℕ) : ℚ) * z := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : 2 * k + 1 ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_⟩
    simp
  rw [← Finset.add_sum_erase s _ hps] at hI
  set t := s.erase (2 * k + 1) with ht
  have htp : ∀ q ∈ t, q.Prime ∧ q ≠ 2 * k + 1 ∧ (q - 1) ∣ 2 * k := by
    intro q hq
    rw [ht, Finset.mem_erase] at hq
    exact ⟨(Finset.mem_filter.mp hq.2).2.1, hq.1, (Finset.mem_filter.mp hq.2).2.2⟩
  set P : ℤ := ((2 * k + 1 : ℕ) : ℤ) with hP
  set A : ℤ := P ^ (2 * k) - 1 with hA
  have hqA : ∀ q ∈ t, (q : ℤ) ∣ A := by
    intro q hq
    obtain ⟨hqp, hqne, hqd⟩ := htp q hq
    have hcop : IsCoprime P (q : ℤ) := by
      rw [hP, Nat.isCoprime_iff_coprime]
      exact (Nat.coprime_primes hp hqp).mpr (Ne.symm hqne)
    have hf := Int.ModEq.pow_card_sub_one_eq_one hqp hcop
    obtain ⟨m, hm⟩ := hqd
    have h2 : P ^ (2 * k) ≡ 1 [ZMOD q] := by
      rw [hm, pow_mul]
      simpa using hf.pow m
    exact (Int.ModEq.dvd h2.symm)
  refine ⟨A * I - P ^ (2 * k - 1) - ∑ q ∈ t, A / q, ?_⟩
  have hsum : ((∑ q ∈ t, A / (q : ℤ) : ℤ) : ℚ) = (A : ℚ) * ∑ q ∈ t, (1 : ℚ) / q := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : ((q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (htp q hq).1.ne_zero
    rw [Int.cast_div (hqA q hq) hq0]
    simp [div_eq_mul_inv]
  have hB : bernoulli (2 * k) = I - 1 / ((2 * k + 1 : ℕ) : ℚ) - ∑ q ∈ t, (1 : ℚ) / q := by
    rw [hI]; ring
  have hpow : ((P : ℤ) : ℚ) ^ (2 * k) = (P : ℚ) * (P : ℚ) ^ (2 * k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hPc : ((2 * k + 1 : ℕ) : ℚ) = ((P : ℤ) : ℚ) := by rw [hP]; push_cast; rfl
  have hP0 : ((P : ℤ) : ℚ) ≠ 0 := by rw [← hPc]; positivity
  have hAc : ((A : ℤ) : ℚ) = (P : ℚ) ^ (2 * k) - 1 := by rw [hA]; push_cast; rfl
  rw [hB, hPc, Int.cast_sub, Int.cast_sub, Int.cast_mul, hsum, Int.cast_pow, hAc, hpow]
  field_simp
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a098375.main := by
  intro h1 h2 n hn
  constructor
  · intro hp
    have hodd : Odd n := hp.odd_of_ne_two (by omega)
    obtain ⟨k, rfl⟩ := hodd
    have := prime_dir k (by omega) hp
    simpa using this
  · intro hz
    rcases Nat.even_or_odd n with he | ho
    · exfalso
      obtain ⟨z, hz⟩ := hz
      have hodd1 : Odd (n - 1) := by obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd1 (by omega), mul_zero, zero_sub] at hz
      have hz' : (-1 : ℤ) = n * z := by exact_mod_cast hz
      have hdvd : (n : ℤ) ∣ 1 := ⟨-z, by linarith⟩
      have := Int.eq_one_of_dvd_one (by positivity) hdvd
      omega
    · by_cases hsq : Squarefree n
      · exact h2 n hn ho hsq hz
      · exact absurd hz (h1 n hn ho hsq)

end OMA.R_oeis_a098375_R1
