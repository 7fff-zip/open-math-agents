import OMAStatements.S_oeis_a251728

open OMA.S_oeis_a251728

private theorem prime_mono : Monotone prime := by
  intro i j hij
  exact Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le_sub_right hij 1)

private theorem terms_infinite : (Set.ofPred IsTerm).Infinite := by
  have hstrict : StrictMono (fun i => (Nat.nth Nat.Prime i) ^ 2) := by
    intro i j hij
    exact pow_lt_pow_left₀ (Nat.nth_strictMono Nat.infinite_setOfPred_prime hij)
      (Nat.zero_le _) two_ne_zero
  refine (Set.infinite_range_of_injective hstrict.injective).mono ?_
  rintro _ ⟨i, rfl⟩
  have hp := Nat.prime_nth_prime i
  have hlt : Nat.nth Nat.Prime i < (Nat.nth Nat.Prime i) ^ 2 := by
    simpa only [Nat.mul_one, pow_two] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  exact ⟨_, _, hp, hp, le_rfl, hlt, pow_two _⟩

private theorem next_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    a003961 (p * q) =
      prime (Nat.primeCounting' p + 2) * prime (Nat.primeCounting' q + 2) := by
  have h := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h
  simpa [a003961] using (h.map (fun r => prime (Nat.primeCounting' r + 2))).prod_eq

private theorem prime_at_rank {p : ℕ} (hp : p.Prime) :
    prime (Nat.primeCounting' p + 1) = p := by
  simpa [prime, Nat.primeCounting'] using Nat.nth_count hp

private theorem count_at_prime_square (i : ℕ) :
    a054272 (i + 1) = Nat.primeCounting' (prime (i + 1) ^ 2) - i := by
  have hupper : Nat.primeCounting (prime (i + 1) ^ 2) =
      Nat.primeCounting' (prime (i + 1) ^ 2) :=
    Nat.count_succ_eq_count (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2))
  have hlower : Nat.primeCounting' (prime (i + 1)) = i := by
    simp [prime]
  rw [a054272, hupper, hlower]

private theorem rank_lt_prime_count {j x : ℕ} :
    j < Nat.primeCounting' x ↔ prime (j + 1) < x := by
  simpa [prime, Nat.primeCounting'] using
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime (a := j) (b := x))

private theorem shifted_bound
    (hmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → a054272 i ≤ a054272 j)
    {i j : ℕ} (hij : i ≤ j) (hbound : prime (j + 1) < prime (i + 1) ^ 2) :
    prime (j + 1 + 1) < prime (i + 1 + 1) ^ 2 := by
  have hc := hmono (i + 1) ((i + 1) + 1) (by omega) (by omega)
  rw [count_at_prime_square i, count_at_prime_square (i + 1)] at hc
  have hj := rank_lt_prime_count.mpr hbound
  exact (rank_lt_prime_count (j := j + 1)).mp (by omega)

private theorem closed_under_shift
    (hmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → a054272 i ≤ a054272 j)
    {m : ℕ} (hm : IsTerm m) : IsTerm (a003961 m) := by
  obtain ⟨p, q, hp, hq, hpq, hq2, rfl⟩ := hm
  let i := Nat.primeCounting' p
  let j := Nat.primeCounting' q
  have hij : i ≤ j := Nat.monotone_primeCounting' hpq
  have hbound : prime (j + 1) < prime (i + 1) ^ 2 := by
    simpa only [i, j, prime_at_rank hp, prime_at_rank hq] using hq2
  rw [next_prime_product hp hq]
  exact ⟨prime (i + 2), prime (j + 2), Nat.prime_nth_prime _, Nat.prime_nth_prime _,
    prime_mono (Nat.add_le_add_right hij 2), shifted_bound hmono hij hbound, rfl⟩

private theorem rank_of_prime {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting' (prime n) + 2 = n + 1 := by
  rw [prime, Nat.primeCounting'_nth_eq]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a251728.main := by
  intro hmono
  constructor
  · intro n _
    exact closed_under_shift hmono (Nat.nth_mem_of_infinite terms_infinite (n - 1))
  · intro i j hi hj hm
    have hs := closed_under_shift hmono hm
    have hpi : (prime i).Prime := Nat.prime_nth_prime _
    have hpj : (prime j).Prime := Nat.prime_nth_prime _
    rwa [next_prime_product hpi hpj, rank_of_prime hi, rank_of_prime hj] at hs
