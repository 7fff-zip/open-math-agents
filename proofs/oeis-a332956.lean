import OMAStatements.S_oeis_a332956
import Mathlib

/-!
# Disproof of the A332956 statement (conjunction of three conjectures)

Conjecture 2 (one symmetrical Zumkeller number among any twenty consecutive naturals) fails:
none of the twenty numbers 129589, ..., 129608 is a symmetrical Zumkeller number.

* A symmetrical Zumkeller number n has an even sum of divisors and an even sum of non-divisors
  below n; together these make up 1 + 2 + ... + n = n (n + 1) / 2, so n is 0 or 3 modulo 4.
* A Zumkeller number n has an even sum of divisors which is at least 2 n.
* The ten numbers of the window that are 0 or 3 modulo 4 are 129600 = 2^6 3^4 5^2, whose
  sum of divisors 476377 is odd, and nine deficient numbers (sum of divisors below 2 n).
-/

open OMA.S_oeis_a332956

/-- An equal-sum split of `S` forces the total of `S` to be twice the sum over `A`. -/
theorem OMA.split_total (S A : Finset ℕ) (h : IsEqualSumSplit S A) :
    ∑ k ∈ S, k = 2 * ∑ k ∈ A, k := by
  obtain ⟨hA, hs⟩ := h
  have := Finset.sum_sdiff (f := fun k => k) hA
  omega

/-- A Zumkeller number is not deficient: the side containing `n` already sums to at least `n`. -/
theorem OMA.two_mul_le_sigma (n : ℕ) (h : IsZumkeller n) :
    2 * n ≤ ∑ d ∈ n.divisors, d := by
  obtain ⟨hn, A, hA⟩ := h
  have htot := OMA.split_total _ _ hA
  obtain ⟨hsub, hs⟩ := hA
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n hn.ne'
  by_cases hnA : n ∈ A
  · have : n ≤ ∑ k ∈ A, k :=
      Finset.single_le_sum (f := fun k => k) (fun _ _ => Nat.zero_le _) hnA
    omega
  · have hmem' : n ∈ n.divisors \ A := Finset.mem_sdiff.mpr ⟨hmem, hnA⟩
    have : n ≤ ∑ k ∈ n.divisors \ A, k :=
      Finset.single_le_sum (f := fun k => k) (fun _ _ => Nat.zero_le _) hmem'
    omega

/-- The sum of divisors of a Zumkeller number is even. -/
theorem OMA.sigma_even (n : ℕ) (h : IsZumkeller n) :
    (∑ d ∈ n.divisors, d) % 2 = 0 := by
  obtain ⟨hn, A, hA⟩ := h
  have htot := OMA.split_total _ _ hA
  omega

/-- Non-divisors below `n` together with the divisors of `n` are exactly `1, ..., n`. -/
theorem OMA.sum_nonDiv_add (n : ℕ) :
    (∑ k ∈ nonDivisors n, k + ∑ d ∈ n.divisors, d) * 2 = (n + 1) * n := by
  have h1 : nonDivisors n = (Finset.Ico 1 (n + 1)).filter (fun k => ¬ k ∣ n) := by
    ext k
    simp only [nonDivisors, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      · exact h
      · exact absurd (h ▸ dvd_rfl) h3
  have h2 : n.divisors = (Finset.Ico 1 (n + 1)).filter (fun k => k ∣ n) := rfl
  rw [h1, h2, add_comm, Finset.sum_filter_add_sum_filter_not]
  have h3 : ∑ k ∈ Finset.range (n + 1), k = ∑ k ∈ Finset.Ico 1 (n + 1), k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < n + 1 by omega)]
    simp
  rw [← h3, Finset.sum_range_id_mul_two]
  simp

/-- A symmetrical Zumkeller number is `0` or `3` modulo `4`. -/
theorem OMA.sym_mod_four (n : ℕ) (h : IsSymZumkeller n) : n % 4 = 0 ∨ n % 4 = 3 := by
  obtain ⟨hZ, B, hB⟩ := h
  obtain ⟨_, A, hA⟩ := hZ
  have e1 := OMA.split_total _ _ hA
  have e2 := OMA.split_total _ _ hB
  have e3 := OMA.sum_nonDiv_add n
  rw [e1, e2] at e3
  have h4 : (n + 1) * n % 4 = 0 := by omega
  have h5 := Nat.mul_mod (n + 1) n 4
  have h6 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
  rw [h4, h6] at h5
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · exact Or.inl h
  · rw [h] at h5
    norm_num at h5
  · rw [h] at h5
    norm_num at h5
  · exact Or.inr h

theorem OMA.sig_129591 : ∑ d ∈ Nat.divisors 129591, d = 248976 := by
  have e : (129591 : ℕ) = 3 ^ 2 * (7 * (11 ^ 2 * (17))) := by norm_num
  have c0 : Nat.Coprime (3 ^ 2) (7 * (11 ^ 2 * (17))) := by norm_num
  have c1 : Nat.Coprime (7) (11 ^ 2 * (17)) := by norm_num
  have c2 : Nat.Coprime (11 ^ 2) (17) := by norm_num
  have p0 : Nat.Prime 3 := by norm_num
  have p1 : Nat.Prime 7 := by norm_num
  have p2 : Nat.Prime 11 := by norm_num
  have p3 : Nat.Prime 17 := by norm_num
  rw [e, Nat.Coprime.sum_divisors_mul c0, Nat.Coprime.sum_divisors_mul c1, Nat.Coprime.sum_divisors_mul c2, Nat.sum_divisors_prime_pow p0, Nat.Prime.sum_divisors p1, Nat.sum_divisors_prime_pow p2, Nat.Prime.sum_divisors p3]
  norm_num [Finset.sum_range_succ]

theorem OMA.notZ_129591 : ¬ IsZumkeller 129591 := by
  intro h
  have h1 := OMA.two_mul_le_sigma _ h
  rw [OMA.sig_129591] at h1
  omega

theorem OMA.sig_129592 : ∑ d ∈ Nat.divisors 129592, d = 246960 := by
  have e : (129592 : ℕ) = 2 ^ 3 * (97 * (167)) := by norm_num
  have c0 : Nat.Coprime (2 ^ 3) (97 * (167)) := by norm_num
  have c1 : Nat.Coprime (97) (167) := by norm_num
  have p0 : Nat.Prime 2 := by norm_num
  have p1 : Nat.Prime 97 := by norm_num
  have p2 : Nat.Prime 167 := by norm_num
  rw [e, Nat.Coprime.sum_divisors_mul c0, Nat.Coprime.sum_divisors_mul c1, Nat.sum_divisors_prime_pow p0, Nat.Prime.sum_divisors p1, Nat.Prime.sum_divisors p2]
  norm_num [Finset.sum_range_succ]

theorem OMA.notZ_129592 : ¬ IsZumkeller 129592 := by
  intro h
  have h1 := OMA.two_mul_le_sigma _ h
  rw [OMA.sig_129592] at h1
  omega

theorem OMA.sig_129595 : ∑ d ∈ Nat.divisors 129595, d = 155520 := by
  have e : (129595 : ℕ) = 5 * (25919) := by norm_num
  have c0 : Nat.Coprime (5) (25919) := by norm_num
  have p0 : Nat.Prime 5 := by norm_num
  have p1 : Nat.Prime 25919 := by norm_num
  rw [e, Nat.Coprime.sum_divisors_mul c0, Nat.Prime.sum_divisors p0, Nat.Prime.sum_divisors p1]
  norm_num [Finset.sum_range_succ]

theorem OMA.notZ_129595 : ¬ IsZumkeller 129595 := by
  intro h
  have h1 := OMA.two_mul_le_sigma _ h
  rw [OMA.sig_129595] at h1
  omega

theorem OMA.sig_129596 : ∑ d ∈ Nat.divisors 129596, d = 229320 := by
  have e : (129596 : ℕ) = 2 ^ 2 * (179 * (181)) := by norm_num
  have c0 : Nat.Coprime (2 ^ 2) (179 * (181)) := by norm_num
  have c1 : Nat.Coprime (179) (181) := by norm_num
  have p0 : Nat.Prime 2 := by norm_num
  have p1 : Nat.Prime 179 := by norm_num
  have p2 : Nat.Prime 181 := by norm_num
  rw [e, Nat.Coprime.sum_divisors_mul c0, Nat.Coprime.sum_divisors_mul c1, Nat.sum_divisors_prime_pow p0, Nat.Prime.sum_divisors p1, Nat.Prime.sum_divisors p2]
  norm_num [Finset.sum_range_succ]

theorem OMA.notZ_129596 : ¬ IsZumkeller 129596 := by
  intro h
  have h1 := OMA.two_mul_le_sigma _ h
  rw [OMA.sig_129596] at h1
  omega

theorem OMA.sig_129599 : ∑ d ∈ Nat.divisors 129599, d = 137160 := by
  have e : (129599 : ℕ) = 19 ^ 2 * (359) := by norm_num
  have c0 : Nat.Coprime (19 ^ 2) (359) := by norm_num
  have p0 : Nat.Prime 19 := by norm_num
  have p1 : Nat.Prime 359 := by norm_num
  rw [e, Nat.Coprime.sum_divisors_mul c0, Nat.sum_divisors_prime_pow p0, Nat.Prime.sum_divisors p1]
  norm_num [Finset.sum_range_succ]

theorem OMA.notZ_129599 : ¬ IsZumkeller 129599 := by
  intro h
  have h1 := OMA.two_mul_le_sigma _ h
  rw [OMA.sig_129599] at h1
  omega

theorem OMA.sig_129600 : ∑ d ∈ Nat.divisors 129600, d = 476377 := by
  have e : (129600 : ℕ) = 2 ^ 6 * (3 ^ 4 * (5 ^ 2)) := by norm_num
  have c0 : Nat.Coprime (2 ^ 6) (3 ^ 4 * (5 ^ 2)) := by norm_num
  have c1 : Nat.Coprime (3 ^ 4) (5 ^ 2) := by norm_num
  have p0 : Nat.Prime 2 := by norm_num
  have p1 : Nat.Prime 3 := by norm_num
  have p2 : Nat.Prime 5 := by norm_num
  rw [e, Nat.Coprime.sum_divisors_mul c0, Nat.Coprime.sum_divisors_mul c1, Nat.sum_divisors_prime_pow p0, Nat.sum_divisors_prime_pow p1, Nat.sum_divisors_prime_pow p2]
  norm_num [Finset.sum_range_succ]

theorem OMA.notZ_129600 : ¬ IsZumkeller 129600 := by
  intro h
  have h1 := OMA.sigma_even _ h
  rw [OMA.sig_129600] at h1
  omega

theorem OMA.sig_129603 : ∑ d ∈ Nat.divisors 129603, d = 172808 := by
  have e : (129603 : ℕ) = 3 * (43201) := by norm_num
  have c0 : Nat.Coprime (3) (43201) := by norm_num
  have p0 : Nat.Prime 3 := by norm_num
  have p1 : Nat.Prime 43201 := by norm_num
  rw [e, Nat.Coprime.sum_divisors_mul c0, Nat.Prime.sum_divisors p0, Nat.Prime.sum_divisors p1]
  norm_num [Finset.sum_range_succ]

theorem OMA.notZ_129603 : ¬ IsZumkeller 129603 := by
  intro h
  have h1 := OMA.two_mul_le_sigma _ h
  rw [OMA.sig_129603] at h1
  omega

theorem OMA.sig_129604 : ∑ d ∈ Nat.divisors 129604, d = 226814 := by
  have e : (129604 : ℕ) = 2 ^ 2 * (32401) := by norm_num
  have c0 : Nat.Coprime (2 ^ 2) (32401) := by norm_num
  have p0 : Nat.Prime 2 := by norm_num
  have p1 : Nat.Prime 32401 := by norm_num
  rw [e, Nat.Coprime.sum_divisors_mul c0, Nat.sum_divisors_prime_pow p0, Nat.Prime.sum_divisors p1]
  norm_num [Finset.sum_range_succ]

theorem OMA.notZ_129604 : ¬ IsZumkeller 129604 := by
  intro h
  have h1 := OMA.two_mul_le_sigma _ h
  rw [OMA.sig_129604] at h1
  omega

theorem OMA.sig_129607 : ∑ d ∈ Nat.divisors 129607, d = 129608 := by
  have p0 : Nat.Prime 129607 := by norm_num
  rw [Nat.Prime.sum_divisors p0]

theorem OMA.notZ_129607 : ¬ IsZumkeller 129607 := by
  intro h
  have h1 := OMA.two_mul_le_sigma _ h
  rw [OMA.sig_129607] at h1
  omega

theorem OMA.sig_129608 : ∑ d ∈ Nat.divisors 129608, d = 257580 := by
  have e : (129608 : ℕ) = 2 ^ 3 * (17 * (953)) := by norm_num
  have c0 : Nat.Coprime (2 ^ 3) (17 * (953)) := by norm_num
  have c1 : Nat.Coprime (17) (953) := by norm_num
  have p0 : Nat.Prime 2 := by norm_num
  have p1 : Nat.Prime 17 := by norm_num
  have p2 : Nat.Prime 953 := by norm_num
  rw [e, Nat.Coprime.sum_divisors_mul c0, Nat.Coprime.sum_divisors_mul c1, Nat.sum_divisors_prime_pow p0, Nat.Prime.sum_divisors p1, Nat.Prime.sum_divisors p2]
  norm_num [Finset.sum_range_succ]

theorem OMA.notZ_129608 : ¬ IsZumkeller 129608 := by
  intro h
  have h1 := OMA.two_mul_le_sigma _ h
  rw [OMA.sig_129608] at h1
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332956.main) := by
  rintro ⟨-, h2, -⟩
  obtain ⟨s, hs1, hs2, hsym⟩ := h2 129589
  have hpar := OMA.sym_mod_four s hsym
  have hZ : IsZumkeller s := hsym.1
  have hs3 : s < 129609 := by omega
  interval_cases s <;> first | omega | exact OMA.notZ_129591 hZ | exact OMA.notZ_129592 hZ | exact OMA.notZ_129595 hZ | exact OMA.notZ_129596 hZ | exact OMA.notZ_129599 hZ | exact OMA.notZ_129600 hZ | exact OMA.notZ_129603 hZ | exact OMA.notZ_129604 hZ | exact OMA.notZ_129607 hZ | exact OMA.notZ_129608 hZ
