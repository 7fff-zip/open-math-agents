import OMAStatements.S_oeis_a376927
import Mathlib

private theorem dvd120 {n : ℕ} (h : Nat.totient n = 4) : n ∣ 120 := by
  have hn : n ≠ 0 := by intro hn; subst n; norm_num at h
  apply (Nat.factorization_le_iff_dvd hn (by decide)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ n
    · have hh := Nat.totient_dvd_of_dvd hd
      rw [h, Nat.totient_prime hp] at hh
      have ple : p ≤ 5 := by
        have : p - 1 ≤ 4 := Nat.le_of_dvd (by decide) hh
        omega
      interval_cases p <;> norm_num at hp
      · by_contra! he
        have hd16 : 16 ∣ n := by
          change 2 ^ 4 ∣ n
          apply (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr
          have hlow : 3 ≤ (120 : ℕ).factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
          have : (120 : ℕ).factorization 2 < 4 := by
            have hnot : ¬ 2 ^ 4 ∣ 120 := by decide
            exact lt_of_not_ge (mt (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mpr hnot)
          omega
        have bad := Nat.totient_dvd_of_dvd hd16
        rw [h] at bad
        have ht : Nat.totient 16 = 8 := by decide +kernel
        rw [ht] at bad
        norm_num at bad
      · by_contra! he
        have hp3 : Nat.Prime 3 := by decide
        have hd9 : 9 ∣ n := by
          change 3 ^ 2 ∣ n
          apply (hp3.pow_dvd_iff_le_factorization hn).mpr
          have hlow : 1 ≤ (120 : ℕ).factorization 3 := (hp3.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
          have : (120 : ℕ).factorization 3 < 2 := by
            have hnot : ¬ 3 ^ 2 ∣ 120 := by decide
            exact lt_of_not_ge (mt (hp3.pow_dvd_iff_le_factorization (by decide)).mpr hnot)
          omega
        have bad := Nat.totient_dvd_of_dvd hd9
        rw [h] at bad
        have ht : Nat.totient 9 = 6 := by decide +kernel
        rw [ht] at bad
        norm_num at bad
      · by_contra! he
        have hp5 : Nat.Prime 5 := by decide
        have hd25 : 25 ∣ n := by
          change 5 ^ 2 ∣ n
          apply (hp5.pow_dvd_iff_le_factorization hn).mpr
          have hlow : 1 ≤ (120 : ℕ).factorization 5 := (hp5.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
          have : (120 : ℕ).factorization 5 < 2 := by
            have hnot : ¬ 5 ^ 2 ∣ 120 := by decide
            exact lt_of_not_ge (mt (hp5.pow_dvd_iff_le_factorization (by decide)).mpr hnot)
          omega
        have bad := Nat.totient_dvd_of_dvd hd25
        rw [h] at bad
        have ht : Nat.totient 25 = 20 := by decide +kernel
        rw [ht] at bad
        norm_num at bad
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

private theorem tot4 {n : ℕ} (h : Nat.totient n = 4) : n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
  have hn : n ≤ 120 := Nat.le_of_dvd (by decide) (dvd120 h)
  have ht : ∀ n ∈ Finset.range 121, Nat.totient n = 4 → n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by decide +kernel
  exact ht n (Finset.mem_range.mpr (by omega)) h

private theorem set4 : OMA.S_oeis_a376927.S 4 = ({5,8,10,12} : Set ℕ) := by
  ext n
  simp only [OMA.S_oeis_a376927.S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact tot4
  · rintro (rfl | rfl | rfl | rfl) <;> decide +kernel

open OMA.S_oeis_a376927
private theorem rhs4 : Even (S 4).ncard ∧ ∀ m ∈ S 4, Odd m → (S 4 ∩ {k | k < m}).ncard < (S 4).ncard / 2 := by
  rw [set4]
  constructor
  · norm_num [Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · intro m hm hmodd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> norm_num at hmodd
    have h : ({5, 8, 10, 12} : Set ℕ) ∩ {k | k < 5} = ∅ := by ext x; simp; omega
    rw [h]
    norm_num [Set.ncard_insert_of_notMem, Set.ncard_singleton]

private theorem notP4 : ¬ P 4 := by
  rintro ⟨A, hsub, hdouble, hdis, heq⟩
  have h8 : 8 ∈ S 4 := by rw [set4]; simp
  rw [heq] at h8
  rcases h8 with h8 | ⟨x, hx, hxeq⟩
  · have := hdouble 8 h8
    rw [set4] at this
    norm_num at this
  · change 2 * x = 8 at hxeq
    have hx4 : x = 4 := by omega
    subst x
    have := hsub hx
    rw [set4] at this
    norm_num at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376927.main) := by
  intro h
  exact notP4 ((h 4 (by decide)).mpr rhs4)