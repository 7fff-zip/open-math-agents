import OMAStatements.S_oeis_a358360

/-!
Elementary proof of all five 3-adic valuation formulas for the central Delannoy numbers
`D(n) = ∑_{k=0}^n C(n, k)^2 * 2^k` (OEIS A358360):
1. Polynomial identity `((1 + 2X)^n * (1 + X)^n) = (3X + (1 + 2X^2))^n` yields
   `D(n) = ∑_{j=0}^{n/2} C(n, 2j) * C(2j, j) * 2^j * 3^(n - 2j)`.
2. Legendre's formula + subadditivity of base-3 digit sums shows `j = n / 2` is the unique
   strict minimum 3-adic valuation term for every `n`, giving Parts 4 and 5 immediately.
3. Telescoping `S(n) = ∑_{k=0}^n (n / 3^k) % 2` and Lifting the Exponent for `2^m - 1`
   at `p = 3` immediately imply Parts 1, 2, and 3.
-/

namespace OMA_oeis_a358360

open OMA.S_oeis_a358360 Polynomial Finset

private instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

private lemma padicValNat_two_pow (k : ℕ) : padicValNat 3 (2 ^ k) = 0 := by
  rw [padicValNat.pow (a := 2) k]
  have h2 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simp [h2]

private lemma padicValNat_three_pow (k : ℕ) : padicValNat 3 (3 ^ k) = k := by
  rw [padicValNat.pow (a := 3) k, padicValNat.self (by omega)]
  ring

/-! ### Step 1: Binomial polynomial identity for `D n` -/

private lemma coeff_one_add_cX_pow (c n k : ℕ) :
    ((1 + C c * (X : ℕ[X])) ^ n).coeff k = n.choose k * c ^ k := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ b : ℕ, ((C c * (X : ℕ[X])) ^ b * 1 ^ (n - b) * (n.choose b : ℕ[X])).coeff k =
      if k = b then n.choose b * c ^ b else 0 := by
    intro b
    have heq : (C c * (X : ℕ[X])) ^ b * 1 ^ (n - b) * (n.choose b : ℕ[X]) =
        C (n.choose b * c ^ b) * X ^ b := by
      rw [one_pow, mul_one, mul_pow, ← Polynomial.C_eq_natCast, map_mul, map_pow]
      simp only [Nat.cast_id]
      ring
    rw [heq, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; rw [if_neg (Ne.symm hbk)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [if_neg (by omega)]

private lemma D_eq_coeff (n : ℕ) :
    D n = ((1 + 2 * (X : ℕ[X])) ^ n * (1 + X) ^ n).coeff n := by
  rw [Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    ((1 + 2 * (X : ℕ[X])) ^ n).coeff i * ((1 + (X : ℕ[X])) ^ n).coeff j) n]
  unfold D
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ((1 + 2 * (X : ℕ[X])) ^ n).coeff k = n.choose k * 2 ^ k := by
    have : (1 + 2 * (X : ℕ[X])) = 1 + C 2 * X := by simp
    rw [this, coeff_one_add_cX_pow]
  have h2 : ((1 + (X : ℕ[X])) ^ n).coeff (n - k) = n.choose (n - k) := by
    have : (1 + (X : ℕ[X])) = 1 + C 1 * X := by simp
    rw [this, coeff_one_add_cX_pow, one_pow, mul_one]
  rw [h1, h2, Nat.choose_symm hkn]
  ring

private lemma coeff_one_add_two_X_sq_pow (m r : ℕ) :
    ((1 + 2 * (X : ℕ[X]) ^ 2) ^ m).coeff r =
      if Even r then m.choose (r / 2) * 2 ^ (r / 2) else 0 := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ b : ℕ, ((2 * (X : ℕ[X]) ^ 2) ^ b * 1 ^ (m - b) * (m.choose b : ℕ[X])).coeff r =
      if r = 2 * b then m.choose b * 2 ^ b else 0 := by
    intro b
    have heq : (2 * (X : ℕ[X]) ^ 2) ^ b * 1 ^ (m - b) * (m.choose b : ℕ[X]) =
        C (m.choose b * 2 ^ b) * X ^ (2 * b) := by
      rw [one_pow, mul_one, mul_pow, ← pow_mul, ← Polynomial.C_eq_natCast, map_mul, map_pow,
          map_ofNat]
      simp only [Nat.cast_id]
      ring
    rw [heq, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  split_ifs with hev
  · obtain ⟨j, rfl⟩ := hev
    have hj : (j + j) / 2 = j := by omega
    rw [hj]
    by_cases hjm : j ≤ m
    · rw [Finset.sum_eq_single j]
      · rw [if_pos (by omega)]
      · intro b _ hbj
        rw [if_neg (by omega)]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      apply Finset.sum_eq_zero
      intro b hb
      have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [if_neg (by omega)]
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro h
    exact hev ⟨b, by omega⟩

private lemma D_eq_legendre_sum (n : ℕ) :
    D n = ∑ j ∈ Finset.range (n / 2 + 1),
      n.choose (2 * j) * (2 * j).choose j * 2 ^ j * 3 ^ (n - 2 * j) := by
  rw [D_eq_coeff]
  have hpoly : (1 + 2 * (X : ℕ[X])) ^ n * (1 + X) ^ n = (3 * X + (1 + 2 * X ^ 2)) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hpoly, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      ((3 * (X : ℕ[X])) ^ r * (1 + 2 * X ^ 2) ^ (n - r) * (n.choose r : ℕ[X])).coeff n =
      if Even (n - r) then n.choose r * (n - r).choose ((n - r) / 2) * 2 ^ ((n - r) / 2) * 3 ^ r
      else 0 := by
    intro r hr
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have heq : (3 * (X : ℕ[X])) ^ r * (1 + 2 * X ^ 2) ^ (n - r) * (n.choose r : ℕ[X]) =
        C (n.choose r * 3 ^ r) * (X ^ r * (1 + 2 * X ^ 2) ^ (n - r)) := by
      rw [mul_pow, ← Polynomial.C_eq_natCast, map_mul, map_pow, map_ofNat]
      simp only [Nat.cast_id]
      ring
    rw [heq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos hrn,
        coeff_one_add_two_X_sq_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => n - 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjle : j ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact ⟨j, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have h2 : j₂ ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    omega
  · intro r hr
    obtain ⟨hrn, hev⟩ := Finset.mem_filter.mp hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrn)
    obtain ⟨j, hj⟩ := hev
    refine ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hjle : j ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n - (n - 2 * j) = 2 * j := by omega
    have hdiv : (2 * j) / 2 = j := by omega
    rw [hsub, hdiv, Nat.choose_symm (by omega : 2 * j ≤ n)]

/-! ### Step 2: Base-3 digit sum bounds & unique minimum 3-adic valuation -/

private lemma digits_sum_le (k : ℕ) : (Nat.digits 3 k).sum ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · simp [hk]
    · rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hk), List.sum_cons]
      have hlt : k / 3 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by omega)
      have hih := ih (k / 3) hlt
      omega

private lemma digits_sum_pos {k : ℕ} (hk : 0 < k) : 1 ≤ (Nat.digits 3 k).sum := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [Nat.digits_def' (by omega) hk, List.sum_cons]
    by_cases hm : k % 3 = 0
    · have hdiv_pos : 0 < k / 3 := by omega
      have hlt : k / 3 < k := Nat.div_lt_self hk (by omega)
      have := ih (k / 3) hlt hdiv_pos
      omega
    · omega

private lemma digits_sum_add_le (a b : ℕ) :
    (Nat.digits 3 (a + b)).sum ≤ (Nat.digits 3 a).sum + (Nat.digits 3 b).sum := by
  have h1 := sub_one_mul_padicValNat_factorial (p := 3) (a + b)
  have h2 := sub_one_mul_padicValNat_factorial (p := 3) a
  have h3 := sub_one_mul_padicValNat_factorial (p := 3) b
  have hd1 := digits_sum_le (a + b)
  have hd2 := digits_sum_le a
  have hd3 := digits_sum_le b
  have hfac : a.factorial * b.factorial ∣ (a + b).factorial := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at hmul
    exact ⟨(a + b).choose a, by linarith⟩
  have hval : padicValNat 3 (a.factorial * b.factorial) ≤ padicValNat 3 (a + b).factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp (dvd_trans pow_padicValNat_dvd hfac)
  rw [padicValNat.mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)] at hval
  omega

private lemma term_ne_zero (n j : ℕ) (hj : j ≤ n / 2) :
    n.choose (2 * j) * (2 * j).choose j * 2 ^ j * 3 ^ (n - 2 * j) ≠ 0 := by
  have h1 : 0 < n.choose (2 * j) := Nat.choose_pos (by omega)
  have h2 : 0 < (2 * j).choose j := Nat.choose_pos (by omega)
  have h3 : 0 < 2 ^ j := pow_pos (by omega) j
  have h4 : 0 < 3 ^ (n - 2 * j) := pow_pos (by omega) _
  positivity

private lemma two_mul_padicValNat_term (n j : ℕ) (hj : j ≤ n / 2) :
    2 * padicValNat 3 (n.choose (2 * j) * (2 * j).choose j * 2 ^ j * 3 ^ (n - 2 * j)) +
      (Nat.digits 3 n).sum =
      2 * (n - 2 * j) + (Nat.digits 3 (n - 2 * j)).sum + 2 * (Nat.digits 3 j).sum := by
  have hfac_eq : n.choose (2 * j) * (2 * j).choose j * (n - 2 * j).factorial * j.factorial * j.factorial =
      n.factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ n by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    have hsub : 2 * j - j = j := by omega
    rw [hsub] at h2
    calc n.choose (2 * j) * (2 * j).choose j * (n - 2 * j).factorial * j.factorial * j.factorial
        = n.choose (2 * j) * ((2 * j).choose j * j.factorial * j.factorial) * (n - 2 * j).factorial := by ring
      _ = n.choose (2 * j) * (2 * j).factorial * (n - 2 * j).factorial := by rw [h2]
      _ = n.factorial := h1
  have hc1 : n.choose (2 * j) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hc2 : (2 * j).choose j ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmul_ne : n.choose (2 * j) * (2 * j).choose j ≠ 0 := mul_ne_zero hc1 hc2
  have hv_prod : padicValNat 3 (n.choose (2 * j) * (2 * j).choose j) +
      padicValNat 3 (n - 2 * j).factorial + 2 * padicValNat 3 j.factorial =
      padicValNat 3 n.factorial := by
    have h := congrArg (padicValNat 3) hfac_eq
    rw [padicValNat.mul (mul_ne_zero (mul_ne_zero hmul_ne (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _),
        padicValNat.mul (mul_ne_zero hmul_ne (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
        padicValNat.mul hmul_ne (Nat.factorial_ne_zero _)] at h
    omega
  have hv_term : padicValNat 3 (n.choose (2 * j) * (2 * j).choose j * 2 ^ j * 3 ^ (n - 2 * j)) =
      padicValNat 3 (n.choose (2 * j) * (2 * j).choose j) + (n - 2 * j) := by
    rw [padicValNat.mul (mul_ne_zero hmul_ne (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num)),
        padicValNat.mul hmul_ne (pow_ne_zero _ (by norm_num)),
        padicValNat_two_pow, padicValNat_three_pow, add_zero]
  have hl_n := sub_one_mul_padicValNat_factorial (p := 3) n
  have hl_r := sub_one_mul_padicValNat_factorial (p := 3) (n - 2 * j)
  have hl_j := sub_one_mul_padicValNat_factorial (p := 3) j
  have hd_n := digits_sum_le n
  have hd_r := digits_sum_le (n - 2 * j)
  have hd_j := digits_sum_le j
  omega

private lemma padicValNat_term_lt (n j : ℕ) (hj : j < n / 2) :
    padicValNat 3 (n.choose (2 * (n / 2)) * (2 * (n / 2)).choose (n / 2) * 2 ^ (n / 2) *
      3 ^ (n - 2 * (n / 2))) <
    padicValNat 3 (n.choose (2 * j) * (2 * j).choose j * 2 ^ j * 3 ^ (n - 2 * j)) := by
  set m := n / 2
  set k := m - j
  have hk_pos : 0 < k := by omega
  have hm_eq : m = j + k := by omega
  have h1 := two_mul_padicValNat_term n m le_rfl
  have h2 := two_mul_padicValNat_term n j (le_of_lt hj)
  have hsub_m : (Nat.digits 3 m).sum ≤ (Nat.digits 3 j).sum + (Nat.digits 3 k).sum := by
    rw [hm_eq]; exact digits_sum_add_le j k
  have hk_le : (Nat.digits 3 k).sum ≤ k := digits_sum_le k
  have hr0_le : (Nat.digits 3 (n - 2 * m)).sum ≤ 1 := by
    have : n - 2 * m = 0 ∨ n - 2 * m = 1 := by omega
    rcases this with h | h <;> simp [h]
  have hr_pos : 1 ≤ (Nat.digits 3 (n - 2 * j)).sum := digits_sum_pos (by omega)
  omega

private lemma a_eq_padicValNat_top_term (n : ℕ) :
    a n = padicValNat 3 (n.choose (2 * (n / 2)) * (2 * (n / 2)).choose (n / 2) * 2 ^ (n / 2) *
      3 ^ (n - 2 * (n / 2))) := by
  unfold a
  rw [D_eq_legendre_sum]
  set m := n / 2
  set f : ℕ → ℕ := fun j => n.choose (2 * j) * (2 * j).choose j * 2 ^ j * 3 ^ (n - 2 * j)
  set v := padicValNat 3 (f m)
  rw [Finset.sum_range_succ]
  have hrest_dvd : 3 ^ (v + 1) ∣ ∑ j ∈ Finset.range m, f j := by
    apply Finset.dvd_sum
    intro j hj
    have hlt : j < m := Finset.mem_range.mp hj
    have hvlt : v < padicValNat 3 (f j) := padicValNat_term_lt n j hlt
    exact dvd_trans (Nat.pow_dvd_pow 3 hvlt) pow_padicValNat_dvd
  have htop_ne : f m ≠ 0 := term_ne_zero n m le_rfl
  have htop_dvd : 3 ^ v ∣ f m := pow_padicValNat_dvd
  have htop_not_dvd : ¬ 3 ^ (v + 1) ∣ f m := by
    intro hd
    have hle : v + 1 ≤ v := (padicValNat_dvd_iff_le htop_ne).mp hd
    omega
  have hsum_ne : (∑ j ∈ Finset.range m, f j) + f m ≠ 0 := by
    have := Nat.pos_of_ne_zero htop_ne
    omega
  have hsum_dvd : 3 ^ v ∣ (∑ j ∈ Finset.range m, f j) + f m :=
    dvd_add (dvd_trans (Nat.pow_dvd_pow 3 (Nat.le_succ v)) hrest_dvd) htop_dvd
  have hsum_not_dvd : ¬ 3 ^ (v + 1) ∣ (∑ j ∈ Finset.range m, f j) + f m := by
    intro hd
    exact htop_not_dvd ((Nat.dvd_add_right hrest_dvd).mp hd)
  have hge : v ≤ padicValNat 3 ((∑ j ∈ Finset.range m, f j) + f m) :=
    (padicValNat_dvd_iff_le hsum_ne).mp hsum_dvd
  have hlt : padicValNat 3 ((∑ j ∈ Finset.range m, f j) + f m) < v + 1 := by
    by_contra h
    exact hsum_not_dvd ((padicValNat_dvd_iff_le hsum_ne).mpr (by omega))
  change padicValNat 3 ((∑ j ∈ Finset.range m, f j) + f m) = v
  omega

/-! ### Step 3: Parts 4 and 5 -/

private lemma part4 (n : ℕ) : a (2 * n) = A000989 n := by
  rw [a_eq_padicValNat_top_term (2 * n)]
  have hdiv : (2 * n) / 2 = n := by omega
  have hsub : 2 * n - 2 * n = 0 := by omega
  rw [hdiv, hsub, Nat.choose_self, one_mul, pow_zero, mul_one,
      padicValNat.mul (Nat.choose_pos (by omega)).ne' (pow_ne_zero _ (by norm_num)),
      padicValNat_two_pow, add_zero]
  rfl

private lemma A254046_eq (m : ℕ) : A254046 (m + 1) = 1 + padicValNat 3 (2 * m + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [A254046]
    by_cases hmod : (m + 1) % 3 = 2
    · rw [if_pos hmod]
      have hq_eq : (m + 1 + 1) / 3 = (m - 1) / 3 + 1 := by omega
      have hq_lt : (m - 1) / 3 < m := by omega
      have h2m : 2 * m + 1 = 3 * (2 * ((m - 1) / 3) + 1) := by omega
      rw [hq_eq, ih ((m - 1) / 3) hq_lt, h2m,
          padicValNat.mul (by norm_num) (by omega), padicValNat.self (by omega)]
    · rw [if_neg hmod]
      have hndvd : ¬ 3 ∣ 2 * m + 1 := by omega
      rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

private lemma part5 (n : ℕ) : a (2 * n + 1) = A000989 n + A254046 (n + 1) := by
  rw [a_eq_padicValNat_top_term (2 * n + 1), A254046_eq]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hsub : 2 * n + 1 - 2 * n = 1 := by omega
  have hch : (2 * n + 1).choose (2 * n) = 2 * n + 1 := by
    rw [← Nat.choose_symm (by omega : 2 * n ≤ 2 * n + 1)]
    have : 2 * n + 1 - 2 * n = 1 := by omega
    rw [this, Nat.choose_one_right]
  rw [hdiv, hsub, hch, pow_one]
  have hc_ne : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [padicValNat.mul (mul_ne_zero (mul_ne_zero (by omega) hc_ne) (pow_ne_zero _ (by norm_num)))
        (by norm_num),
      padicValNat.mul (mul_ne_zero (by omega) hc_ne) (pow_ne_zero _ (by norm_num)),
      padicValNat.mul (by omega) hc_ne,
      padicValNat_two_pow, padicValNat.self (by omega)]
  unfold A000989
  omega

/-! ### Step 4: Parts 1, 2, and 3 -/

private def S (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (n / 3 ^ k) % 2

private lemma S_eq_sum_range_of_le {n M : ℕ} (hM : n ≤ M) :
    S n = ∑ k ∈ Finset.range (M + 1), (n / 3 ^ k) % 2 := by
  unfold S
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) ?_
  intro k _ hk
  have hk_gt : n < k := by
    have := Finset.mem_range.not.mp hk
    omega
  have hpow : n < 3 ^ k := lt_trans hk_gt (Nat.lt_pow_self (by omega : 1 < 3))
  rw [Nat.div_eq_of_lt hpow]
  rfl

private lemma S_rec (n : ℕ) : S n = n % 2 + S (n / 3) := by
  by_cases hn : n = 0
  · simp [hn, S]
  · conv_lhs => unfold S
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, add_comm]
    congr 1
    have hshift : ∀ k, n / 3 ^ (k + 1) = (n / 3) / 3 ^ k := fun k => by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    simp_rw [hshift]
    have hn_eq : n = (n - 1) + 1 := by omega
    have hsum := (S_eq_sum_range_of_le (show n / 3 ≤ n - 1 by omega)).symm
    rw [← hn_eq] at hsum
    exact hsum

private lemma mod2_sub_pred_eq_neg_one_pow (k : ℕ) (hk : 1 ≤ k) :
    ((k % 2 : ℕ) : ℤ) - (((k - 1) % 2 : ℕ) : ℤ) = (-1 : ℤ) ^ (k + 1) := by
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : (r + r) % 2 = 0 := by omega
    have h2 : (r + r - 1) % 2 = 1 := by omega
    have h3 : (-1 : ℤ) ^ (r + r + 1) = -1 := by
      have : r + r + 1 = 2 * r + 1 := by omega
      rw [this, pow_add, pow_mul]; norm_num
    rw [h1, h2, h3]; norm_num
  · have h1 : (2 * r + 1) % 2 = 1 := by omega
    have h2 : (2 * r + 1 - 1) % 2 = 0 := by omega
    have h3 : (-1 : ℤ) ^ (2 * r + 1 + 1) = 1 := by
      have : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [this, pow_mul]; norm_num
    rw [h1, h2, h3]; norm_num

private lemma S_step (n : ℕ) (hn : 1 ≤ n) :
    (S n : ℤ) - (S (n - 1) : ℤ) = (-1 : ℤ) ^ (n + 1) * (A051064 n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hA : A051064 n = 1 + padicValNat 3 n := by
      unfold A051064
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by omega)]
    rw [hA]
    by_cases hdvd : 3 ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hm1 : 1 ≤ m := by omega
      have hdiv1 : (3 * m) / 3 = m := by omega
      have hdiv2 : (3 * m - 1) / 3 = m - 1 := by omega
      rw [S_rec (3 * m), S_rec (3 * m - 1), hdiv1, hdiv2]
      have hih := ih m (by omega) hm1
      have hAm : A051064 m = 1 + padicValNat 3 m := by
        unfold A051064
        rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by omega)]
      rw [hAm] at hih
      have hv3m : padicValNat 3 (3 * m) = 1 + padicValNat 3 m := by
        rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by omega)]
      rw [hv3m]
      have hpar := mod2_sub_pred_eq_neg_one_pow (3 * m) (by omega)
      have hpow_eq : (-1 : ℤ) ^ (3 * m + 1) = (-1 : ℤ) ^ (m + 1) := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have h1 : 3 * (r + r) + 1 = 2 * (3 * r) + 1 := by omega
          have h2 : (r + r) + 1 = 2 * r + 1 := by omega
          rw [h1, h2, pow_add, pow_add, pow_mul, pow_mul]; norm_num
        · have h1 : 3 * (2 * r + 1) + 1 = 2 * (3 * r + 2) := by omega
          have h2 : (2 * r + 1) + 1 = 2 * (r + 1) := by omega
          rw [h1, h2, pow_mul, pow_mul]; norm_num
      rw [← hpow_eq] at hih
      simp only [Nat.cast_add, Nat.cast_one] at hih ⊢
      linarith
    · have hdiv : (n - 1) / 3 = n / 3 := by omega
      rw [S_rec n, S_rec (n - 1), hdiv, padicValNat.eq_zero_of_not_dvd hdvd, add_zero]
      have hpar := mod2_sub_pred_eq_neg_one_pow n hn
      simp only [Nat.cast_add, Nat.cast_one]
      linarith

private lemma S_eq_alt_sum (n : ℕ) :
    (S n : ℤ) = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (A051064 k : ℤ) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep := S_step (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    linarith

private lemma centralBinom_step (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  have hs1 : 2 * m - m = m := by omega
  have hs2 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hfac_ne : m.factorial * m.factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac_ne)
  have h2m2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    ring
  calc (m + 1) * (2 * (m + 1)).choose (m + 1) * (m.factorial * m.factorial)
      = ((2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial) / (m + 1) := by
        rw [Nat.factorial_succ]
        have heq : (2 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) =
            (m + 1) * ((m + 1) * (2 * (m + 1)).choose (m + 1) * (m.factorial * m.factorial)) := by ring
        rw [heq, Nat.mul_div_cancel_left _ (by omega)]
    _ = (2 * (m + 1)).factorial / (m + 1) := by rw [h2]
    _ = ((m + 1) * (2 * (2 * m + 1) * (2 * m).factorial)) / (m + 1) := by
        rw [h2m2]; congr 1; ring
    _ = 2 * (2 * m + 1) * (2 * m).factorial := Nat.mul_div_cancel_left _ (by omega)
    _ = 2 * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by rw [h1]
    _ = 2 * (2 * m + 1) * (2 * m).choose m * (m.factorial * m.factorial) := by ring

private lemma A000989_eq_S_two_mul (m : ℕ) : A000989 m = S (2 * m) := by
  induction m with
  | zero => simp [A000989, S]
  | succ m ih =>
    have hstep := centralBinom_step m
    have hv := congrArg (padicValNat 3) hstep
    have hc1 : (2 * (m + 1)).choose (m + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hc0 : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    rw [padicValNat.mul (by omega) hc1,
        padicValNat.mul (mul_ne_zero (by norm_num) (by omega)) hc0,
        padicValNat.mul (by norm_num) (by omega),
        padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 2), zero_add] at hv
    have hs1 := S_step (2 * m + 1) (by omega)
    have hs2 := S_step (2 * m + 2) (by omega)
    have hp1 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
      have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [this, pow_mul]; norm_num
    have hp2 : (-1 : ℤ) ^ (2 * m + 2 + 1) = -1 := by
      have : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
      rw [this, pow_add, pow_mul]; norm_num
    have hA1 : A051064 (2 * m + 1) = 1 + padicValNat 3 (2 * m + 1) := by
      unfold A051064
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by omega)]
    have hA2 : A051064 (2 * m + 2) = 1 + padicValNat 3 (m + 1) := by
      unfold A051064
      have : 3 * (2 * m + 2) = 2 * (3 * (m + 1)) := by omega
      rw [this, padicValNat.mul (by norm_num) (by omega),
          padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 2), zero_add,
          padicValNat.mul (by norm_num) (by omega), padicValNat.self (by omega)]
    rw [hp1, one_mul, hA1] at hs1
    rw [hp2, hA2] at hs2
    have hsub1 : 2 * m + 1 - 1 = 2 * m := by omega
    have hsub2 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [hsub1] at hs1
    rw [hsub2] at hs2
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    unfold A000989 at ih ⊢
    rw [h2m2] at hv ⊢
    simp only [Nat.cast_add, Nat.cast_one] at hs1 hs2
    omega

private lemma part2 (n : ℕ) : a n = S n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m, part4, A000989_eq_S_two_mul]
  · rw [part5, A000989_eq_S_two_mul, A254046_eq]
    have hs := S_step (2 * m + 1) (by omega)
    have hp : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
      have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [this, pow_mul]; norm_num
    have hA : A051064 (2 * m + 1) = 1 + padicValNat 3 (2 * m + 1) := by
      unfold A051064
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by omega)]
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hp, one_mul, hA, hsub] at hs
    omega

private lemma part1 (n : ℕ) :
    (a n : ℤ) = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (A051064 k : ℤ) := by
  rw [part2, S_eq_alt_sum]

private lemma padicValNat_four_pow_sub_one (k : ℕ) (hk : 1 ≤ k) :
    padicValNat 3 (4 ^ k - 1) = 1 + padicValNat 3 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h3 : 3 ∣ k
    · obtain ⟨m, rfl⟩ := h3
      have hm1 : 1 ≤ m := by omega
      have hfac : 4 ^ (3 * m) - 1 = (4 ^ m - 1) * ((4 ^ m) ^ 2 + 4 ^ m + 1) := by
        have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
        have hpow : 4 ^ (3 * m) = (4 ^ m) ^ 3 := by rw [mul_comm, pow_mul]
        rw [hpow]
        zify [hpos, (show 1 ≤ (4 ^ m) ^ 3 from Nat.one_le_pow 3 (4 ^ m) (by positivity))]
        ring
      have hne1 : 4 ^ m - 1 ≠ 0 := by
        have : 4 ^ 1 ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) hm1
        omega
      have hne2 : (4 ^ m) ^ 2 + 4 ^ m + 1 ≠ 0 := by positivity
      have hv_mid : padicValNat 3 ((4 ^ m) ^ 2 + 4 ^ m + 1) = 1 := by
        have hmod3 : 4 ^ m % 3 = 1 := by
          have : 4 ^ m ≡ 1 ^ m [MOD 3] := Nat.ModEq.pow m (by decide : 4 ≡ 1 [MOD 3])
          simpa [Nat.ModEq] using this
        have h3_dvd : 3 ∣ (4 ^ m) ^ 2 + 4 ^ m + 1 := by
          have : 4 ^ m = 3 * (4 ^ m / 3) + 1 := by omega
          rw [this]
          exact ⟨3 * (4 ^ m / 3) ^ 2 + 3 * (4 ^ m / 3) + 1, by ring⟩
        have h9_ndvd : ¬ 9 ∣ (4 ^ m) ^ 2 + 4 ^ m + 1 := by
          have hq : 4 ^ m = 3 * (4 ^ m / 3) + 1 := by omega
          intro ⟨t, ht⟩
          rw [hq] at ht
          have hlin : 9 * ((4 ^ m / 3) ^ 2 + 4 ^ m / 3) + 3 = 9 * t := by linarith
          omega
        have hge : 1 ≤ padicValNat 3 ((4 ^ m) ^ 2 + 4 ^ m + 1) :=
          (padicValNat_dvd_iff_le hne2).mp (by simpa using h3_dvd)
        have hlt : padicValNat 3 ((4 ^ m) ^ 2 + 4 ^ m + 1) < 2 := by
          by_contra h
          have hd9 : 3 ^ 2 ∣ (4 ^ m) ^ 2 + 4 ^ m + 1 :=
            (padicValNat_dvd_iff_le hne2).mpr (by omega)
          exact h9_ndvd (by simpa using hd9)
        omega
      rw [hfac, padicValNat.mul hne1 hne2, ih m (by omega) hm1, hv_mid,
          padicValNat.mul (by norm_num) (by omega), padicValNat.self (by omega)]
      omega
    · have h4mod : 4 ^ k % 9 = if k % 3 = 1 then 4 else 7 := by
        have h3mod : 4 ^ 3 % 9 = 1 := by decide
        have hk_eq : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
        have hpow : 4 ^ k = (4 ^ 3) ^ (k / 3) * 4 ^ (k % 3) := by
          rw [← pow_mul, ← pow_add, ← hk_eq]
        have hmod_prod : 4 ^ k % 9 = 4 ^ (k % 3) % 9 := by
          rw [hpow, Nat.mul_mod, Nat.pow_mod, h3mod]
          simp
        rw [hmod_prod]
        have : k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases this with h | h <;> simp [h]
      have hne : 4 ^ k - 1 ≠ 0 := by
        have : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk
        omega
      have h3_dvd : 3 ∣ 4 ^ k - 1 := by
        have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
        have : 4 ^ k % 9 = 4 ∨ 4 ^ k % 9 = 7 := by split_ifs at h4mod <;> simp [h4mod]
        omega
      have h9_ndvd : ¬ 9 ∣ 4 ^ k - 1 := by
        have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
        have : 4 ^ k % 9 = 4 ∨ 4 ^ k % 9 = 7 := by split_ifs at h4mod <;> simp [h4mod]
        omega
      have hge : 1 ≤ padicValNat 3 (4 ^ k - 1) :=
        (padicValNat_dvd_iff_le hne).mp (by simpa using h3_dvd)
      have hlt : padicValNat 3 (4 ^ k - 1) < 2 := by
        by_contra h
        have hd9 : 3 ^ 2 ∣ 4 ^ k - 1 := (padicValNat_dvd_iff_le hne).mpr (by omega)
        exact h9_ndvd (by simpa using hd9)
      rw [padicValNat.eq_zero_of_not_dvd h3, add_zero]
      omega

private lemma part3 (n : ℕ) : a n = A000989 ((n + 1) / 2) + A168570 (n + 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m, part4]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hndvd : ¬ 3 ∣ 2 ^ (2 * m + 1) - 1 := by
      have h4 : 2 ^ (2 * m) % 3 = 1 := by
        have : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
        rw [this]
        have hm : 4 ^ m ≡ 1 ^ m [MOD 3] := Nat.ModEq.pow m (by decide : 4 ≡ 1 [MOD 3])
        simpa [Nat.ModEq] using hm
      have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ']
      have h1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_pow _ 2 (by omega)
      omega
    unfold A168570
    rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]
  · have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hpow : 2 ^ (2 * m + 1 + 1) = 4 ^ (m + 1) := by
      have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [this, pow_mul]
      norm_num
    rw [hdiv]
    unfold A168570
    rw [hpow, padicValNat_four_pow_sub_one (m + 1) (by omega)]
    rw [part5, A254046_eq]
    have hstep := centralBinom_step m
    have hv := congrArg (padicValNat 3) hstep
    have hc1 : (2 * (m + 1)).choose (m + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hc0 : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    rw [padicValNat.mul (by omega) hc1,
        padicValNat.mul (mul_ne_zero (by norm_num) (by omega)) hc0,
        padicValNat.mul (by norm_num) (by omega),
        padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 2), zero_add] at hv
    unfold A000989
    omega

end OMA_oeis_a358360

theorem OMA.solution : type_of% @OMA.S_oeis_a358360.main :=
  ⟨OMA_oeis_a358360.part1, OMA_oeis_a358360.part2, OMA_oeis_a358360.part3,
   OMA_oeis_a358360.part4, OMA_oeis_a358360.part5⟩
