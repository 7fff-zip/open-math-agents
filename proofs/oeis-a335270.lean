import OMAStatements.S_oeis_a335270

open OMA.S_oeis_a335270

private theorem divisors_product {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
  constructor
  · intro hd
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd.1
    exact ⟨(u, v), ⟨⟨hu, ha⟩, ⟨hv, hb⟩⟩, rfl⟩
  · rintro ⟨⟨u, v⟩, ⟨⟨hu, _⟩, ⟨hv, _⟩⟩, rfl⟩
    exact ⟨mul_dvd_mul hu hv, mul_ne_zero ha hb⟩

private theorem prime_large : Nat.Prime 2518421 := by norm_num

private theorem proper_unitary :
    ((unitaryDivisors 112731880267741).filter (fun d => d < 112731880267741)) =
      {1, 29, 49, 109, 289, 1421, 3161,
        5341, 8381, 14161, 31501, 154889, 410669, 913529,
        1543549, 2518421, 44762921, 73034209, 123402629, 274507889, 727823669,
        3578676241, 7960728781, 13450886561, 21106886401, 35663359781, 79332779921, 390075710269,
        1034237433649, 2300650617709, 3887306216129} := by
  have hm : 112731880267741 = 29 * (7 ^ 2 * (109 * (17 ^ 2 * 2518421))) := rfl
  have h7 : (7 ^ 2 : ℕ).divisors = {1, 7, 49} := by decide
  have h17 : (17 ^ 2 : ℕ).divisors = {1, 17, 289} := by decide
  have hd := congrArg Nat.divisors hm
  rw [divisors_product, divisors_product, divisors_product, divisors_product,
    Nat.Prime.divisors (by norm_num : Nat.Prime 29), h7,
    Nat.Prime.divisors (by norm_num : Nat.Prime 109), h17, prime_large.divisors] at hd
  all_goals try norm_num
  unfold unitaryDivisors
  rw [hd]
  decide +kernel

private theorem factors :
    Nat.primeFactors 112731880267741 = {29, 7, 109, 17, 2518421} := by
  have hm : 112731880267741 = 29 * (7 ^ 2 * (109 * (17 ^ 2 * 2518421))) := rfl
  rw [hm, Nat.primeFactors_mul, Nat.primeFactors_mul, Nat.primeFactors_mul,
    Nat.primeFactors_mul,
    Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) (by norm_num : Nat.Prime 7),
    Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) (by norm_num : Nat.Prime 17),
    (by norm_num : Nat.Prime 29).primeFactors, (by norm_num : Nat.Prime 109).primeFactors,
    prime_large.primeFactors] <;> try norm_num
  decide +kernel

private theorem term_witness : IsTerm 112731880267741 := by
  refine ⟨?_, 29, ?_⟩
  · rw [factors]
    decide
  · unfold harmMean
    rw [proper_unitary]
    decide +kernel

private theorem le_usigma_sub_one {n : ℕ} (hn : 1 < n) : n ≤ usigma n - 1 := by
  have hn0 : n ≠ 0 := by omega
  have h₁ : 1 ∈ unitaryDivisors n := by simp [unitaryDivisors, hn0]
  have h₂ : n ∈ unitaryDivisors n := by
    simp [unitaryDivisors, Nat.mem_divisors, hn0, Nat.div_self (Nat.pos_of_ne_zero hn0)]
  have hs : ({1, n} : Finset ℕ) ⊆ unitaryDivisors n := by
    simp [Finset.insert_subset_iff, h₁, h₂]
  have h := Finset.sum_le_sum_of_subset hs (f := id)
  simp [Finset.sum_insert, ne_of_lt hn, usigma, id] at h ⊢
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335270.main) := by
  intro h
  obtain ⟨n, hp, hm⟩ := h _ term_witness
  have hn : 1 < n := by
    by_contra! hn
    interval_cases n
    · simp at hm
    · have hs : usigma 1 = 1 := by decide
      exact Nat.not_prime_zero (by simpa [hs] using hp)
  have hnp := le_usigma_sub_one hn
  have hmem : usigma n - 1 ∈ Nat.primeFactors 112731880267741 :=
    Nat.mem_primeFactors.mpr ⟨hp, hm ▸ dvd_mul_left _ _, by decide⟩
  rw [factors] at hmem
  have hbound : usigma n - 1 ≤ 2518421 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h] <;> decide
  have hle := Nat.mul_le_mul (hnp.trans hbound) hbound
  omega
