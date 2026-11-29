import OMAStatements.S_oeis_a239275

/-!
Proof of the conjectured description of A239275. Writing c(k) = A157779(k)/d(k), one has
c(k) = 2^k * Bernoulli(k, 1/2): for odd k both sides vanish, and for k = 2m the value
2^(2m) * Bernoulli(2m, 1/2) = (2 - 2^(2m)) * Bernoulli(2m) is the cosecant number, whose
numerator is odd by the von Staudt-Clausen theorem, so the power of two cancels. Then the
binomial transform of 2^k * Bernoulli(k, 1/2) is 2^n * Bernoulli(n, 1) by expanding the
Bernoulli polynomials and summing binomial coefficients.
-/

namespace OMA.S_oeis_a239275.Aux

open OMA.S_oeis_a239275

theorem half (k : ℕ) : (Polynomial.bernoulli k).eval (1 / 2 : ℚ) = (2 / 2 ^ k - 1) * bernoulli k := by
  have h := bernoulliFun_eval_half k
  unfold bernoulliFun at h
  have e : (2⁻¹ : ℝ) = algebraMap ℚ ℝ (1 / 2) := by simp
  rw [e, Polynomial.eval_map, Polynomial.eval₂_at_apply] at h
  apply Rat.cast_injective (α := ℝ)
  push_cast
  simpa using h

theorem eval_bern (k : ℕ) (x : ℚ) : (Polynomial.bernoulli k).eval x =
    ∑ i ∈ Finset.range (k + 1), bernoulli i * (k.choose i : ℚ) * x ^ (k - i) := by
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum]
  simp [Polynomial.eval_monomial]

theorem choose_sum (n i : ℕ) (hi : i ≤ n) :
    ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℚ) * (k.choose i : ℚ)) = n.choose i * 2 ^ (n - i) := by
  have h1 : ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℚ) * (k.choose i : ℚ)) =
      ∑ k ∈ Finset.Ico i (n + 1), ((n.choose k : ℚ) * (k.choose i : ℚ)) := by
    symm
    apply Finset.sum_subset
    · intro k hk; simp [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    · intro k hk hk'
      simp [Finset.mem_Ico, Finset.mem_range] at hk hk'
      rw [Nat.choose_eq_zero_of_lt (n := k) (k := i) (by omega)]; simp
  rw [h1, Finset.sum_Ico_eq_sum_range]
  have h2 : ∀ j ∈ Finset.range (n + 1 - i), ((n.choose (i + j) : ℚ) * ((i + j).choose i : ℚ)) =
      n.choose i * (n - i).choose j := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have := Nat.choose_mul (n := n) (k := i + j) (s := i) (by omega)
    rw [show i + j - i = j by omega] at this
    exact_mod_cast this
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, show n + 1 - i = (n - i) + 1 by omega]
  congr 1
  exact_mod_cast Nat.sum_range_choose (n - i)

theorem two_pow_half (k : ℕ) : (2 : ℚ) ^ k * (Polynomial.bernoulli k).eval (1 / 2 : ℚ) =
    ∑ i ∈ Finset.range (k + 1), bernoulli i * (k.choose i : ℚ) * 2 ^ i := by
  rw [eval_bern, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  have : (2 : ℚ) ^ k * (1 / 2) ^ (k - i) = 2 ^ i := by
    rw [one_div, inv_pow, show k = i + (k - i) by omega, pow_add]
    field_simp
    rw [show i + (k - i) - i = k - i by omega]
  rw [← this]; ring

theorem key_sum (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) *
    ((2 : ℚ) ^ k * (Polynomial.bernoulli k).eval (1 / 2 : ℚ)) = 2 ^ n * (Polynomial.bernoulli n).eval 1 := by
  have h1 : ∀ k ∈ Finset.range (n + 1), (n.choose k : ℚ) *
      ((2 : ℚ) ^ k * (Polynomial.bernoulli k).eval (1 / 2 : ℚ)) =
      ∑ i ∈ Finset.range (n + 1), (n.choose k : ℚ) * (bernoulli i * (k.choose i : ℚ) * 2 ^ i) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [two_pow_half, Finset.mul_sum]
    apply Finset.sum_subset
    · intro i hi; simp [Finset.mem_range] at hi ⊢; omega
    · intro i hi hi'
      simp [Finset.mem_range] at hi hi'
      rw [Nat.choose_eq_zero_of_lt (n := k) (k := i) (by omega)]; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, eval_bern, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  have : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (bernoulli i * (k.choose i : ℚ) * 2 ^ i) =
      bernoulli i * 2 ^ i * ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℚ) * (k.choose i : ℚ)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [this, choose_sum n i (by omega), one_pow, mul_one]
  rw [show (2 : ℚ) ^ n = 2 ^ i * 2 ^ (n - i) by rw [← pow_add]; congr 1; omega]
  ring

theorem odd_den_add (q r : ℚ) (hq : Odd q.den) (hr : Odd r.den) : Odd (q + r).den :=
  Odd.of_dvd_nat (Nat.odd_mul.mpr ⟨hq, hr⟩) (Rat.add_den_dvd q r)

theorem odd_den_neg (q : ℚ) (hq : Odd q.den) : Odd (-q).den := by rwa [Rat.neg_den]

theorem odd_den_int (z : ℤ) : Odd (z : ℚ).den := by simp

theorem odd_den_inv_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : Odd ((1 : ℚ) / p).den := by
  rw [one_div, Rat.inv_natCast_den, if_neg hp.ne_zero]
  exact hp.odd_of_ne_two h2

theorem staudt (m : ℕ) (hm : 1 ≤ m) : ∃ r : ℚ, Odd r.den ∧ bernoulli (2 * m) = r - 1 / 2 := by
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen m
  set S := (Finset.range (2 * m + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * m) with hS
  have h2 : 2 ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, Nat.prime_two, by simp⟩
  rw [← Finset.add_sum_erase S _ h2] at hN
  refine ⟨N - ∑ p ∈ S.erase 2, (1 : ℚ) / p, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    apply odd_den_add _ _ (odd_den_int N)
    apply odd_den_neg
    apply Finset.sum_induction _ (fun q : ℚ => Odd q.den)
    · intro a b ha hb; exact odd_den_add a b ha hb
    · simp
    · intro p hp
      rw [Finset.mem_erase, hS, Finset.mem_filter] at hp
      exact odd_den_inv_prime p hp.2.2.1 hp.1
  · rw [hN]; push_cast; ring

theorem num_odd (a b : ℤ) (ha : Odd a) (hb : Odd b) (q : ℚ) (hq : q = a / b) : Odd q.num := by
  have hb0 : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := by rintro rfl; simp at hb
    exact_mod_cast this
  have hcross : q.num * b = a * q.den := by
    have h1 : (q.num : ℚ) / q.den = a / b := by rw [Rat.num_div_den]; exact hq
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    field_simp at h1
    exact_mod_cast (h1.trans (mul_comm _ _))
  by_contra hev
  rw [Int.not_odd_iff_even] at hev
  have h2 : (2 : ℤ) ∣ a * q.den := by rw [← hcross]; exact Dvd.dvd.mul_right (even_iff_two_dvd.mp hev) _
  have h3 : (2 : ℤ) ∣ (q.den : ℤ) := by
    rcases Int.prime_two.dvd_or_dvd h2 with h | h
    · exact absurd (even_iff_two_dvd.mpr h) (Int.not_even_iff_odd.mpr ha)
    · exact h
  have h4 : 2 ∣ q.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr (even_iff_two_dvd.mp hev); simpa using this
  have h5 : 2 ∣ q.den := by exact_mod_cast h3
  have := Nat.dvd_gcd h4 h5
  rw [q.reduced] at this
  omega

theorem num_div_pow (x : ℚ) (hx : Odd x.num) (j : ℕ) : (x / 2 ^ j).num = x.num := by
  have e : x / 2 ^ j = (x.num : ℚ) / ((x.den * 2 ^ j : ℕ) : ℤ) := by
    push_cast
    rw [← div_div, Rat.num_div_den]
  rw [e]
  apply Rat.num_div_eq_of_coprime
  · positivity
  · rw [Int.natAbs_natCast]
    apply Nat.Coprime.mul_right x.reduced
    apply Nat.Coprime.pow_right
    have ho : Odd x.num.natAbs := Int.natAbs_odd.mpr hx
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    intro hd; have := Nat.odd_iff.mp ho; omega

/-- the cosecant number -/
def cs (m : ℕ) : ℚ := (-2 : ℚ) * ((2 : ℚ) ^ ((2 * m : ℤ) - 1) - 1) * bernoulli (2 * m)

theorem cs_num_odd (m : ℕ) : Odd (cs m).num := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : cs 0 = 1 := by norm_num [cs]
    rw [this]; decide
  · obtain ⟨r, hr, hB⟩ := staudt m hm
    apply num_odd (-(2 ^ (2 * m - 1) - 1) * (2 * r.num - r.den)) r.den _ (by exact_mod_cast hr)
    · have hz : (2 : ℚ) ^ (2 * (m : ℤ) - 1) = 2 ^ (2 * m - 1) := by
        rw [show 2 * (m : ℤ) - 1 = ((2 * m - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      have hr' : r = r.num / r.den := (Rat.num_div_den r).symm
      unfold cs
      rw [hz, hB]
      push_cast
      rw [eq_div_iff hd]
      have key : r * r.den = r.num := Rat.mul_den_eq_num r
      linear_combination (-2 * ((2 : ℚ) ^ (2 * m - 1) - 1)) * key
    · apply Odd.mul
      · apply Odd.neg
        have : Even ((2 : ℤ) ^ (2 * m - 1)) := (even_two).pow_of_ne_zero (by omega)
        exact this.sub_odd odd_one
      · have : Odd (r.den : ℤ) := by exact_mod_cast hr
        exact (even_two_mul r.num).sub_odd this

theorem c_eq (k : ℕ) : (A157779 k : ℚ) / (d k : ℚ) = 2 ^ k * (Polynomial.bernoulli k).eval (1 / 2 : ℚ) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hd : d (2 * m) = (cs m).den := by
      unfold d; rw [if_pos (by omega), show 2 * m / 2 = m by omega]; rfl
    have hx : (Polynomial.bernoulli (2 * m)).eval (1 / 2 : ℚ) = cs m / 2 ^ (2 * m) := by
      rw [half, eq_div_iff (by positivity)]
      unfold cs
      rw [zpow_sub_one₀ two_ne_zero, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast]
      field_simp
      ring
    unfold A157779
    rw [hd, hx, num_div_pow _ (cs_num_odd m), Rat.num_div_den]
    field_simp
  · have h0 : (Polynomial.bernoulli (2 * m + 1)).eval (1 / 2 : ℚ) = 0 := by
      rw [half]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega), mul_zero]
    unfold A157779
    rw [h0]; simp

end OMA.S_oeis_a239275.Aux

open OMA.S_oeis_a239275 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239275.main := by
  intro n
  unfold a
  rw [Finset.sum_congr rfl (fun k _ => by rw [OMA.S_oeis_a239275.Aux.c_eq k]),
    OMA.S_oeis_a239275.Aux.key_sum]

-- The statement statements/oeis-a239275.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
