import OMAStatements.S_oeis_a107393

open OMA.S_oeis_a107393

/-- An even sum of two primes greater than four has odd summands. -/
private theorem odd_of_prime_of_even_sum {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (he : Even (p + q)) (hgt : 4 < p + q) : Odd p := by
  apply hp.odd_of_ne_two
  intro hp2
  have hqe : Even q := by
    rw [Nat.even_iff] at he ⊢
    omega
  have hq2 := hq.even_iff.mp hqe
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a107393.main := by
  intro goldbach n hn
  by_cases hp : n.Prime
  · norm_num [a, hp]
  by_cases he : Even n
  · have hn2 : n ≠ 2 := by
      intro h
      subst n
      exact hp Nat.prime_two
    have htwo : SumTwoPrimes n := goldbach n (by omega) he
    by_cases hthree : SumThreeOddPrimes n <;> norm_num [a, hp, hthree, htwo]
  · have hnOdd := Nat.not_even_iff.mp he
    have hn9 : 9 ≤ n := by
      by_contra! hlt
      have hsmall : n = 3 ∨ n = 5 ∨ n = 7 := by omega
      rcases hsmall with rfl | rfl | rfl
      · exact hp Nat.prime_three
      · exact hp Nat.prime_five
      · exact hp Nat.prime_seven
    have hEvenSub : Even (n - 3) := by
      rw [Nat.even_iff]
      omega
    obtain ⟨p, q, hpp, hqp, hsum⟩ := goldbach (n - 3) (by omega) hEvenSub
    have hEvenSum : Even (p + q) := by rwa [hsum]
    have hpOdd := odd_of_prime_of_even_sum hpp hqp hEvenSum (by omega)
    have hqOdd := odd_of_prime_of_even_sum hqp hpp (by rwa [Nat.add_comm]) (by omega)
    have hthree : SumThreeOddPrimes n :=
      ⟨3, p, q, Nat.prime_three, by decide, hpp, hpOdd, hqp, hqOdd, by omega⟩
    norm_num [a, hp, hthree]
