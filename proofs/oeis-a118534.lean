import OMAStatements.S_oeis_a118534

open OMA.S_oeis_a118534

private theorem consecutive_twin_primes {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime)
    (hp4 : 4 < p) : ∃ n : ℕ, 1 ≤ n ∧ prime n = p ∧ prime (n + 1) = p + 2 := by
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
  obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := Nat.Prime) hq
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hij : i < j := hmono.lt_iff_lt.mp (by rw [hi, hj]; omega)
  have hj' : j = i + 1 := by
    by_contra hne
    have hleft := hmono (show i < i + 1 by omega)
    have hright := hmono (show i + 1 < j by omega)
    rw [hi] at hleft
    rw [hj] at hright
    have hmiddle : Nat.nth Nat.Prime (i + 1) = p + 1 := by omega
    have hmiddlePrime : (p + 1).Prime :=
      hmiddle ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    have heven : 2 ∣ p + 1 := ⟨m + 1, by omega⟩
    exact (Nat.prime_def_lt'.mp hmiddlePrime).2 2 (by omega) (by omega) heven
  refine ⟨i + 1, by omega, ?_, ?_⟩
  · simpa [prime] using hi
  · simpa [prime, hj'] using hj

private theorem infinite_gaps_of_twin_primes (h : TwinPrimeConjecture) :
    {n : ℕ | 1 ≤ n ∧ prime (n + 1) - prime n = 2}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hp, hp_large⟩ :=
    Set.infinite_iff_exists_gt.mp h (max 4 (prime (N + 1)))
  have hp4 : 4 < p := (le_max_left _ _).trans_lt hp_large
  have hpN : prime (N + 1) < p := (le_max_right _ _).trans_lt hp_large
  obtain ⟨n, hn, hpn, hpn'⟩ := consecutive_twin_primes hp.1 hp.2 hp4
  refine ⟨n, ⟨hn, by rw [hpn, hpn']; omega⟩, ?_⟩
  by_contra! hsmall
  have hle : prime n ≤ prime (N + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  omega

private theorem a_eq_of_gap_two {n : ℕ} (hp : 4 < prime n)
    (hgap : prime (n + 1) = prime n + 2) : a n = prime n - 2 := by
  unfold a
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    change k ≤ prime n - 2
    have heq := (Finset.mem_filter.mp hk).2
    have hrem : prime n % k = 2 := by omega
    have hdecomp := Nat.mod_add_div (prime n) k
    have hdvd : k ∣ prime n - 2 := ⟨prime n / k, by omega⟩
    exact Nat.le_of_dvd (by omega) hdvd
  · apply Finset.le_sup (f := id)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hmod : prime n % (prime n - 2) = 2 := by
      rw [Nat.mod_eq_sub_mod (by omega : prime n - 2 ≤ prime n)]
      rw [show prime n - (prime n - 2) = 2 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hgap, hmod]

theorem OMA.solution : type_of% @OMA.S_oeis_a118534.main := by
  intro htwin
  have hgap := infinite_gaps_of_twin_primes htwin
  refine ⟨hgap, Set.infinite_iff_exists_gt.mpr ?_⟩
  intro N
  obtain ⟨n, hn, hlarge⟩ := Set.infinite_iff_exists_gt.mp hgap (max 5 N)
  obtain ⟨hn_pos, hn_gap⟩ := hn
  have hpn : n - 1 ≤ prime n :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (n - 1)
  have hpn4 : 4 < prime n := by
    have hn5 : 5 < n := (le_max_left _ _).trans_lt hlarge
    omega
  exact ⟨n, ⟨hn_pos, a_eq_of_gap_two hpn4 (by omega)⟩, (le_max_right _ _).trans_lt hlarge⟩
