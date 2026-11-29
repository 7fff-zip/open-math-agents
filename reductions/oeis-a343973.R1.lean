import OMAStatements.S_oeis_a343973

/-!
# Reduction of A343973 (primes `p` with `p - 1` and `p + 1` both in A093641)

For a prime `p > 7`, `3` divides `p - 1` or `p + 1`; that neighbour is `2^i r` with `r = 1` or
`r` prime, so it equals `3 * 2^i`. The other neighbour is then `2 (3 * 2^(i-1) ± 1)` with an odd
cofactor, which must be prime. Writing `j = i - 1`, either `3 * 2^j + 1` and `3 * 2^(j+1) + 1`
are both prime (`p = 3 * 2^(j+1) + 1`), or `3 * 2^j - 1` and `3 * 2^(j+1) - 1` are both prime
(`p = 3 * 2^(j+1) - 1`). Small `j` give exactly the listed primes; the claim that no larger
`j` occurs is split into the two families. The listed primes are checked by computation.
-/

namespace OMA.R_oeis_a343973_R1

open OMA.S_oeis_a343973

/-- No consecutive exponents `j, j + 1` with `j ≥ 6` make `3 * 2^j + 1` prime twice. -/
def H1 : Prop := ∀ j : ℕ, 6 ≤ j → (3 * 2 ^ j + 1).Prime → ¬ (3 * 2 ^ (j + 1) + 1).Prime

/-- No consecutive exponents `j, j + 1` with `j ≥ 7` make `3 * 2^j - 1` prime twice. -/
def H2 : Prop := ∀ j : ℕ, 7 ≤ j → (3 * 2 ^ j - 1).Prime → ¬ (3 * 2 ^ (j + 1) - 1).Prime

/-- An element `2 m` of A093641 with `m` odd and `m > 1` has `m` prime. -/
theorem odd_part (n m : ℕ) (h : InA093641 n) (hn : n = 2 * m) (hm : m % 2 = 1) (hm1 : 1 < m) :
    m.Prime := by
  obtain ⟨_, i, _, hdvd, hr⟩ := h
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with h0 | h1 | h2
  · subst h0
    simp only [pow_zero, Nat.div_one] at hr
    exfalso
    rcases hr with hr | hr
    · omega
    · have := hr.eq_one_or_self_of_dvd 2 ⟨m, hn⟩
      omega
  · subst h1
    rw [hn, pow_one, Nat.mul_div_cancel_left m (by norm_num)] at hr
    rcases hr with hr | hr
    · omega
    · exact hr
  · exfalso
    have h4 : 4 ∣ n := (show 4 = 2 ^ 2 by norm_num) ▸ (pow_dvd_pow 2 h2).trans hdvd
    omega

/-- An element of A093641 divisible by `3` is `3 * 2^i`. -/
theorem three_part (n : ℕ) (h : InA093641 n) (h3 : 3 ∣ n) : ∃ i : ℕ, n = 3 * 2 ^ i := by
  obtain ⟨_, i, _, hdvd, hr⟩ := h
  have hn : n = 2 ^ i * (n / 2 ^ i) := (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime 3 (2 ^ i) := Nat.Coprime.pow_right i (by norm_num)
  have h3r : 3 ∣ n / 2 ^ i := hcop.dvd_of_dvd_mul_left (hn ▸ h3)
  rcases hr with hr | hr
  · rw [hr] at h3r; norm_num at h3r
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h3r
    exact ⟨i, by rw [hn, ← this, mul_comm]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343973.main := by
  intro h1 h2 p
  constructor
  · rintro ⟨hp, hA, hB⟩
    by_cases hp7 : p ≤ 7
    · interval_cases p <;> first | decide | (exfalso; norm_num at hp)
    push Not at hp7
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have h3 : p % 3 ≠ 0 := by
      intro h
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hr | hr
    · obtain ⟨i, hi⟩ := three_part (p - 1) hA (by omega)
      obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ i := ⟨_, rfl⟩
      rw [← hu] at hi
      have hi2 : 2 ≤ i := by
        by_contra hlt
        interval_cases i <;> simp at hu <;> omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, v = 2 ^ j := ⟨_, rfl⟩
      have huv : u = 2 * v := by rw [hu, hv, pow_succ]; ring
      have hve : v % 2 = 0 := by
        rw [hv]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      have hm := odd_part (p + 1) (3 * v + 1) hB (by omega) (by omega) (by omega)
      by_cases hj : 6 ≤ j
      · exfalso
        refine h1 j hj (hv ▸ hm) ?_
        rw [← hu]
        convert hp using 1
        omega
      · push Not at hj
        have hpeq : p = 6 * v + 1 := by omega
        subst hpeq
        interval_cases j <;> norm_num at hv <;> subst hv <;>
          first | decide | (exfalso; norm_num at hm; done) | (exfalso; norm_num at hp)
    · obtain ⟨i, hi⟩ := three_part (p + 1) hB (by omega)
      obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ i := ⟨_, rfl⟩
      rw [← hu] at hi
      have hi2 : 2 ≤ i := by
        by_contra hlt
        interval_cases i <;> simp at hu <;> omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, v = 2 ^ j := ⟨_, rfl⟩
      have huv : u = 2 * v := by rw [hu, hv, pow_succ]; ring
      have hve : v % 2 = 0 := by
        rw [hv]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      have hv1 : 1 ≤ v := by rw [hv]; exact Nat.one_le_two_pow
      have hm := odd_part (p - 1) (3 * v - 1) hA (by omega) (by omega) (by omega)
      by_cases hj : 7 ≤ j
      · exfalso
        refine h2 j hj (hv ▸ hm) ?_
        rw [← hu]
        convert hp using 1
        omega
      · push Not at hj
        have hpeq : p = 6 * v - 1 := by omega
        subst hpeq
        interval_cases j <;> norm_num at hv <;> subst hv <;>
          first | decide | (exfalso; norm_num at hm; done) | (exfalso; norm_num at hp)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end OMA.R_oeis_a343973_R1
