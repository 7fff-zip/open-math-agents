import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2

-- Proof of CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R2.H1 (Complete Sharp Korec 1994 Theorem)
-- Credit: @Twalways

/-!
# Complete Sharp Korec (1994) Power-Law Contraction Theorem (`α > log 3 / log 4`)

We prove unconditionally for **every** `p, q : ℕ` with `0 < q` and `3 ^ q < 4 ^ p` that the set
of integers `n >= 2` whose Collatz orbit never satisfies `(collatzStep^[i] n) ^ q < n ^ p` has
natural density `0`:

1. **Exact sharp iterate bound**: for every `k, n : ℕ`,
   `2 ^ k * T^[k] n <= 3 ^ ocount k n * n + 2 ^ k * 3 ^ ocount k n * k`,
   hence `T^[k] n <= (k + 1) * 3 ^ ocount k n` whenever `n < 2 ^ k`.
2. **Terras's parity-vector bijection**: `pcode k : Finset.range (2 ^ k) -> Finset.range (2 ^ k)`
   is bijective, so `ocount k` has the exact binomial distribution of `popcount k`.
3. **Exact integer variance & general Chebyshev concentration**:
   `∑ w < 2^k, (2 * popcount k w - k)^2 = k * 2^k` implies for every `r >= 1`,
   `k * #{n < 2^k | (r + 1) * k < 2 * r * ocount k n} <= r^2 * 2^k`.
4. **Sharp Korec margin for every `3^q < 4^p`**: since `(3^q / 4^p)^r -> 0`, there exists `r >= 1`
   such that `4 * 3 ^ ((r + 1) * q) <= 2 ^ (2 * r * p)`. Setting `k = Nat.log 2 X + 1` makes
   `(T^[k] n) ^ q < n ^ p` for all `n >= X / (4 * d)` outside the vanishing exceptional set
   `(r + 1) * k < 2 * r * ocount k n`.
-/

open CollatzConjecture

private def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_is_collatz_iter (n : ℕ) : ∃ s : ℕ, collatzStep^[s] n = T n := by
  unfold T
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    have he : Even n := Nat.even_iff.mpr h
    simp [collatzStep, he, h]
  · refine ⟨2, ?_⟩
    have ho : ¬ Even n := by rw [Nat.even_iff]; exact h
    have hs1 : collatzStep n = 3 * n + 1 := by simp [collatzStep, ho]
    have he1 : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hs2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by simp [collatzStep, he1]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, if_neg h]

private lemma T_iter_is_collatz_iter (k : ℕ) : ∀ n : ℕ, ∃ s : ℕ, collatzStep^[s] n = T^[k] n := by
  induction k with
  | zero => intro n; exact ⟨0, rfl⟩
  | succ k ih =>
    intro n
    obtain ⟨s1, hs1⟩ := T_is_collatz_iter n
    obtain ⟨s2, hs2⟩ := ih (T n)
    refine ⟨s2 + s1, ?_⟩
    rw [Function.iterate_add_apply, hs1, hs2, Function.iterate_succ_apply]

private def pcode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + 2 * pcode k (T n)

private def ocount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + ocount k (T n)

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, w => w % 2 + popcount k (w / 2)

private lemma pcode_lt : ∀ k n : ℕ, pcode k n < 2 ^ k
  | 0, _ => by simp [pcode]
  | k + 1, n => by
    simp only [pcode]
    have ih := pcode_lt k (T n)
    rw [pow_succ']
    omega

private lemma popcount_pcode : ∀ k n : ℕ, popcount k (pcode k n) = ocount k n
  | 0, _ => rfl
  | k + 1, n => by
    simp only [pcode, popcount, ocount]
    have hmod : (n % 2 + 2 * pcode k (T n)) % 2 = n % 2 := by omega
    have hdiv : (n % 2 + 2 * pcode k (T n)) / 2 = pcode k (T n) := by omega
    rw [hmod, hdiv, popcount_pcode k (T n)]

private lemma T_iter_bound : ∀ k n : ℕ,
    2 ^ k * T^[k] n ≤ 3 ^ ocount k n * n + 2 ^ k * 3 ^ ocount k n * k
  | 0, n => by simp [ocount]
  | k + 1, n => by
    rw [Function.iterate_succ_apply]
    have ih := T_iter_bound k (T n)
    have h2ih : 2 ^ (k + 1) * T^[k] (T n) ≤
        3 ^ ocount k (T n) * (2 * T n) + 2 ^ (k + 1) * 3 ^ ocount k (T n) * k := by
      have hmul := Nat.mul_le_mul_left 2 ih
      have hL : 2 * (2 ^ k * T^[k] (T n)) = 2 ^ (k + 1) * T^[k] (T n) := by
        rw [pow_succ']; ring
      have hR : 2 * (3 ^ ocount k (T n) * T n + 2 ^ k * 3 ^ ocount k (T n) * k) =
          3 ^ ocount k (T n) * (2 * T n) + 2 ^ (k + 1) * 3 ^ ocount k (T n) * k := by
        rw [pow_succ']; ring
      omega
    by_cases he : n % 2 = 0
    · have hTn : 2 * T n = n := by simp [T, he]; omega
      have hoc : ocount (k + 1) n = ocount k (T n) := by simp [ocount, he]
      rw [hTn, ← hoc] at h2ih
      have hinc : 2 ^ (k + 1) * 3 ^ ocount (k + 1) n * k ≤
          2 ^ (k + 1) * 3 ^ ocount (k + 1) n * (k + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · have ho1 : n % 2 = 1 := by omega
      have hTn : 2 * T n = 3 * n + 1 := by simp [T, he]; omega
      have hoc : ocount (k + 1) n = 1 + ocount k (T n) := by simp [ocount, ho1]
      have h3pow : 3 ^ ocount (k + 1) n = 3 * 3 ^ ocount k (T n) := by
        rw [hoc, pow_add, pow_one]
      have hpow_le : 3 ^ ocount k (T n) ≤ 3 ^ ocount (k + 1) n := by
        rw [h3pow]; omega
      have hterm1 : 3 ^ ocount k (T n) ≤ 2 ^ (k + 1) * 3 ^ ocount (k + 1) n := by
        have h2pos : 1 ≤ 2 ^ (k + 1) := pow_pos (by decide : 0 < 2) (k + 1)
        calc 3 ^ ocount k (T n) ≤ 3 ^ ocount (k + 1) n := hpow_le
          _ = 1 * 3 ^ ocount (k + 1) n := (one_mul _).symm
          _ ≤ 2 ^ (k + 1) * 3 ^ ocount (k + 1) n := Nat.mul_le_mul_right _ h2pos
      have hterm2 : 2 ^ (k + 1) * 3 ^ ocount k (T n) * k ≤
          2 ^ (k + 1) * 3 ^ ocount (k + 1) n * k :=
        Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ hpow_le)
      have hexp : 3 ^ ocount k (T n) * (3 * n + 1) =
          3 ^ ocount (k + 1) n * n + 3 ^ ocount k (T n) := by
        rw [h3pow]; ring
      have hfin : 2 ^ (k + 1) * 3 ^ ocount (k + 1) n +
          2 ^ (k + 1) * 3 ^ ocount (k + 1) n * k =
          2 ^ (k + 1) * 3 ^ ocount (k + 1) n * (k + 1) := by ring
      rw [hTn, hexp] at h2ih
      omega

private lemma T_iter_le_of_lt_two_pow {k n : ℕ} (hn : n < 2 ^ k) :
    T^[k] n ≤ (k + 1) * 3 ^ ocount k n := by
  have hb := T_iter_bound k n
  have h1 : 3 ^ ocount k n * n ≤ 3 ^ ocount k n * 2 ^ k := Nat.mul_le_mul_left _ (le_of_lt hn)
  have h2 : 2 ^ k * T^[k] n ≤ 2 ^ k * ((k + 1) * 3 ^ ocount k n) := by
    have hr : 3 ^ ocount k n * 2 ^ k + 2 ^ k * 3 ^ ocount k n * k =
        2 ^ k * ((k + 1) * 3 ^ ocount k n) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega) k)

private lemma pcode_add_two_pow_mul (k n q : ℕ) :
    pcode k (n + 2 ^ k * q) = pcode k n := by
  induction k generalizing n q with
  | zero => rfl
  | succ k ih =>
    have hmod : (n + 2 ^ (k + 1) * q) % 2 = n % 2 := by
      rw [pow_succ', mul_assoc]; omega
    by_cases he : n % 2 = 0
    · have he' : (n + 2 ^ (k + 1) * q) % 2 = 0 := by omega
      have hT : T (n + 2 ^ (k + 1) * q) = T n + 2 ^ k * q := by
        simp only [T, if_pos he', if_pos he]
        rw [pow_succ', mul_assoc]; omega
      simp only [pcode, hmod, hT, ih]
    · have hT : T (n + 2 ^ (k + 1) * q) = T n + 2 ^ k * (3 * q) := by
        simp only [T, if_neg (show (n + 2 ^ (k + 1) * q) % 2 ≠ 0 by omega), if_neg he]
        have hrew : 3 * (n + 2 ^ (k + 1) * q) + 1 = (3 * n + 1) + 2 * (2 ^ k * (3 * q)) := by
          rw [pow_succ']; ring
        rw [hrew]; omega
      simp only [pcode, hmod, hT, ih]

private lemma pcode_mod (k n : ℕ) : pcode k (n % 2 ^ k) = pcode k n := by
  have h := pcode_add_two_pow_mul k (n % 2 ^ k) (n / 2 ^ k)
  have hdiv : n % 2 ^ k + 2 ^ k * (n / 2 ^ k) = n := by
    have := Nat.div_add_mod n (2 ^ k); omega
  rw [hdiv] at h
  exact h.symm

private lemma dvd_sub_of_mod_eq {m x y : ℕ} (hxy : y ≤ x) (hmod : x % m = y % m) :
    m ∣ x - y := by
  have hx : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
  have hy : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
  have hq : y / m ≤ x / m := Nat.div_le_div_right hxy
  refine ⟨x / m - y / m, ?_⟩
  rw [Nat.mul_sub]
  omega

private lemma pcode_inj : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k → pcode k a = pcode k b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, heq => by
    simp only [pcode] at heq
    have hpar : a % 2 = b % 2 := by omega
    have htail : pcode k (T a) = pcode k (T b) := by omega
    have htail_mod : pcode k (T a % 2 ^ k) = pcode k (T b % 2 ^ k) := by
      rw [pcode_mod, pcode_mod, htail]
    have hTmod : T a % 2 ^ k = T b % 2 ^ k :=
      pcode_inj k (T a % 2 ^ k) (T b % 2 ^ k)
        (Nat.mod_lt _ (pow_pos (by omega) k))
        (Nat.mod_lt _ (pow_pos (by omega) k)) htail_mod
    by_cases h0 : a % 2 = 0
    · have hb0 : b % 2 = 0 := by omega
      have hTa : T a = a / 2 := by simp [T, h0]
      have hTb : T b = b / 2 := by simp [T, hb0]
      rw [hTa, hTb] at hTmod
      have ha' : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
      have hb' : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hTmod
      omega
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hTa : T a = (3 * a + 1) / 2 := by simp [T, h0]
      have hTb : T b = (3 * b + 1) / 2 := by simp [T, show b % 2 ≠ 0 by omega]
      rw [hTa, hTb] at hTmod
      have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left (k + 1)
      by_cases hab : b ≤ a
      · have hdvd1 : 2 ^ k ∣ (3 * a + 1) / 2 - (3 * b + 1) / 2 :=
          dvd_sub_of_mod_eq (by omega) hTmod
        have hdvd2 : 2 ^ (k + 1) ∣ 3 * (a - b) := by
          obtain ⟨t, ht⟩ := hdvd1
          refine ⟨t, ?_⟩
          have h2 : 3 * (a - b) = 2 * ((3 * a + 1) / 2 - (3 * b + 1) / 2) := by omega
          rw [h2, ht, pow_succ', mul_assoc]
        have hdvd3 : 2 ^ (k + 1) ∣ (a - b) := hcop.dvd_of_dvd_mul_left hdvd2
        have hsub0 : a - b = 0 := by
          by_contra hne
          have hle := Nat.le_of_dvd (by omega) hdvd3
          omega
        omega
      · have hba : a ≤ b := by omega
        have hdvd1 : 2 ^ k ∣ (3 * b + 1) / 2 - (3 * a + 1) / 2 :=
          dvd_sub_of_mod_eq (by omega) hTmod.symm
        have hdvd2 : 2 ^ (k + 1) ∣ 3 * (b - a) := by
          obtain ⟨t, ht⟩ := hdvd1
          refine ⟨t, ?_⟩
          have h2 : 3 * (b - a) = 2 * ((3 * b + 1) / 2 - (3 * a + 1) / 2) := by omega
          rw [h2, ht, pow_succ', mul_assoc]
        have hdvd3 : 2 ^ (k + 1) ∣ (b - a) := hcop.dvd_of_dvd_mul_left hdvd2
        have hsub0 : b - a = 0 := by
          by_contra hne
          have hle := Nat.le_of_dvd (by omega) hdvd3
          omega
        omega

private lemma card_ocount_eq_popcount (r k : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun n => (r + 1) * k < 2 * r * ocount k n)).card =
    ((Finset.range (2 ^ k)).filter (fun w => (r + 1) * k < 2 * r * popcount k w)).card := by
  have himg_eq : (Finset.range (2 ^ k)).image (pcode k) = Finset.range (2 ^ k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_range.mpr (pcode_lt k n)
    · rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      exact pcode_inj k a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  apply Finset.card_bij (fun n _ => pcode k n)
  · intro n hn
    obtain ⟨_, hoc⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (pcode_lt k n), ?_⟩
    rw [popcount_pcode]
    exact hoc
  · intro a ha b hb hab
    exact pcode_inj k a b
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab
  · intro w hw
    obtain ⟨hwlt, hpop⟩ := Finset.mem_filter.mp hw
    have hwmem : w ∈ (Finset.range (2 ^ k)).image (pcode k) := by rw [himg_eq]; exact hwlt
    obtain ⟨n, hn, hpn⟩ := Finset.mem_image.mp hwmem
    refine ⟨n, Finset.mem_filter.mpr ⟨hn, ?_⟩, hpn⟩
    rw [← popcount_pcode, hpn]
    exact hpop

private lemma sum_range_two_mul (f : ℕ → ℤ) (m : ℕ) :
    ∑ w ∈ Finset.range (2 * m), f w = ∑ w ∈ Finset.range m, (f (2 * w) + f (2 * w + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma popcount_variance : ∀ k : ℕ,
    ∑ w ∈ Finset.range (2 ^ k), ((2 * (popcount k w : ℤ) - k) ^ 2) = (k : ℤ) * (2 ^ k : ℤ)
  | 0 => by simp [popcount]
  | k + 1 => by
    rw [pow_succ', sum_range_two_mul]
    have hstep : ∀ w : ℕ,
        ((2 * (popcount (k + 1) (2 * w) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 +
         (2 * (popcount (k + 1) (2 * w + 1) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2) =
        2 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) + 2 := by
      intro w
      have h0 : popcount (k + 1) (2 * w) = popcount k w := by
        simp only [popcount]
        have hm : (2 * w) % 2 = 0 := by omega
        have hd : (2 * w) / 2 = w := by omega
        rw [hm, hd, zero_add]
      have h1 : popcount (k + 1) (2 * w + 1) = 1 + popcount k w := by
        simp only [popcount]
        have hm : (2 * w + 1) % 2 = 1 := by omega
        have hd : (2 * w + 1) / 2 = w := by omega
        rw [hm, hd]
      rw [h0, h1]
      push_cast
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [popcount_variance k]
    push_cast
    ring

private lemma bad_ocount_bound (r k : ℕ) (hk : 0 < k) :
    k * ((Finset.range (2 ^ k)).filter (fun n => (r + 1) * k < 2 * r * ocount k n)).card ≤
      r ^ 2 * 2 ^ k := by
  rw [card_ocount_eq_popcount r k]
  let S := (Finset.range (2 ^ k)).filter (fun w => (r + 1) * k < 2 * r * popcount k w)
  have hterm : ∀ w ∈ S, ((k : ℤ) ^ 2) ≤ (r : ℤ) ^ 2 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by
    intro w hw
    have hgt : (r + 1) * k < 2 * r * popcount k w := (Finset.mem_filter.mp hw).2
    have hgt_z : (((r + 1) * k : ℕ) : ℤ) < ((2 * r * popcount k w : ℕ) : ℤ) := by
      exact_mod_cast hgt
    have hlin : (k : ℤ) ≤ (r : ℤ) * (2 * (popcount k w : ℤ) - (k : ℤ)) := by
      push_cast at hgt_z
      linarith only [hgt_z]
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
    have hsq : (k : ℤ) ^ 2 ≤ ((r : ℤ) * (2 * (popcount k w : ℤ) - (k : ℤ))) ^ 2 := by
      nlinarith only [hlin, hk0]
    have hmul_sq : ((r : ℤ) * (2 * (popcount k w : ℤ) - (k : ℤ))) ^ 2 =
        (r : ℤ) ^ 2 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by ring
    linarith only [hsq, hmul_sq]
  have hsum_le :
      (S.card : ℤ) * (k : ℤ) ^ 2 ≤
        ∑ w ∈ Finset.range (2 ^ k), (r : ℤ) ^ 2 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by
    calc (S.card : ℤ) * (k : ℤ) ^ 2
        = ∑ _w ∈ S, ((k : ℤ) ^ 2) := by simp [Finset.sum_const]
      _ ≤ ∑ w ∈ S, (r : ℤ) ^ 2 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ w ∈ Finset.range (2 ^ k), (r : ℤ) ^ 2 * ((2 * (popcount k w : ℤ) - (k : ℤ)) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro w _ _
          positivity
  rw [← Finset.mul_sum, popcount_variance k] at hsum_le
  have hnat : S.card * k ^ 2 ≤ r ^ 2 * k * 2 ^ k := by
    have : ((S.card * k ^ 2 : ℕ) : ℤ) ≤ ((r ^ 2 * k * 2 ^ k : ℕ) : ℤ) := by
      push_cast
      linarith only [hsum_le]
    exact Int.ofNat_le.mp this
  have hmul : k * (k * S.card) ≤ k * (r ^ 2 * 2 ^ k) := by
    calc k * (k * S.card) = S.card * k ^ 2 := by ring
      _ ≤ r ^ 2 * k * 2 ^ k := hnat
      _ = k * (r ^ 2 * 2 ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hk

private lemma exists_korec_margin (p q : ℕ) (h34 : 3 ^ q < 4 ^ p) :
    ∃ r : ℕ, 1 ≤ r ∧ 4 * 3 ^ ((r + 1) * q) ≤ 2 ^ (2 * r * p) := by
  have h4p_pos : (0 : ℚ) < ((4 ^ p : ℕ) : ℚ) := by positivity
  have hratio_lt : ((3 ^ q : ℕ) : ℚ) / ((4 ^ p : ℕ) : ℚ) < 1 := by
    rw [div_lt_one h4p_pos]
    exact_mod_cast h34
  have heps_pos : (0 : ℚ) < 1 / ((4 * 3 ^ q : ℕ) : ℚ) := by positivity
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one heps_pos hratio_lt
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hr
  have hnat : (3 ^ q) ^ r * (4 * 3 ^ q) < (4 ^ p) ^ r := by
    have hq : (((3 ^ q) ^ r * (4 * 3 ^ q) : ℕ) : ℚ) < (((4 ^ p) ^ r : ℕ) : ℚ) := by
      push_cast at hr ⊢
      linarith only [hr]
    exact_mod_cast hq
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero, pow_zero, one_mul] at hnat
    have h3pos : 1 ≤ 3 ^ q := pow_pos (by decide : 0 < 3) q
    omega
  refine ⟨r, hr1, ?_⟩
  have hLHS : 4 * 3 ^ ((r + 1) * q) = (3 ^ q) ^ r * (4 * 3 ^ q) := by
    rw [show (r + 1) * q = q * r + q by ring, pow_add, pow_mul]
    ring
  have hRHS : 2 ^ (2 * r * p) = (4 ^ p) ^ r := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, show 2 * (p * r) = 2 * r * p by ring]
  rw [hLHS, hRHS]
  exact le_of_lt hnat

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_lt_two_pow n
    rw [pow_succ']
    omega

private lemma sq_lt_two_pow {n : ℕ} (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hlin : 2 * n + 1 < n ^ 2 := by nlinarith only [hn]
    have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
    rw [hsq, pow_succ' 2 n]
    linarith only [ih, hlin]

private lemma poly_lt_two_pow {A k : ℕ} (hA : 1 ≤ A) (hk : A * max 5 (2 * A) ≤ k) :
    (k + 1) ^ A < 2 ^ k := by
  set m := k / A
  have hm : max 5 (2 * A) ≤ m := (Nat.le_div_iff_mul_le hA).mpr (by rw [mul_comm]; exact hk)
  have hm5 : 5 ≤ m := le_trans (le_max_left _ _) hm
  have hm2A : 2 * A ≤ m := le_trans (le_max_right _ _) hm
  have hbase : k + 1 < 2 ^ m := by
    have hdm : A * m + k % A = k := Nat.div_add_mod k A
    have hmod := Nat.mod_lt k hA
    have h1 : k + 1 ≤ A * m + A := by omega
    have h2 : A * m + A ≤ m ^ 2 := by
      have hm1 : 1 ≤ m := by omega
      have hA_le : A ≤ A * m := by nlinarith only [hm1]
      nlinarith only [hm2A, hA_le]
    have h3 : m ^ 2 < 2 ^ m := sq_lt_two_pow hm5
    omega
  calc (k + 1) ^ A < (2 ^ m) ^ A := Nat.pow_lt_pow_left hbase (by omega)
    _ = 2 ^ (m * A) := (pow_mul 2 m A).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by rw [mul_comm]; exact Nat.mul_div_le k A)

private lemma const_lt_two_pow {B C k : ℕ} (hB : 1 ≤ B) (hk : B * C ≤ k) :
    C ^ B < 2 ^ k := by
  calc C ^ B < (2 ^ C) ^ B := Nat.pow_lt_pow_left (nat_lt_two_pow C) (by omega)
    _ = 2 ^ (C * B) := (pow_mul 2 C B).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by rw [mul_comm]; exact hk)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2.H1 := by
  classical
  intro p q hq h34 d hd
  have hp : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    rw [hpz, pow_zero] at h34
    have h31 : 3 ≤ 3 ^ q := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hq
    omega
  obtain ⟨r, hr1, hmargin⟩ := exists_korec_margin p q h34
  set A := 2 * r * q
  set B := 2 * r * p
  have hA1 : 1 ≤ A := by dsimp [A]; nlinarith only [hr1, hq]
  have hB1 : 1 ≤ B := by dsimp [B]; nlinarith only [hr1, hp]
  set k0 := max (A * max 5 (2 * A)) (max (B * (16 * d)) (8 * d * r ^ 2))
  set N := 2 ^ k0 + 4 * d
  refine ⟨N, ?_⟩
  intro X hX
  have hXpos : 0 < X := by
    have : 1 ≤ 2 ^ k0 := pow_pos (by decide : 0 < 2) k0
    omega
  set k := Nat.log 2 X + 1
  have hk_gt : k0 < k := by
    have hle : k0 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ k0 ≤ X)
    omega
  have hk_pos : 0 < k := by omega
  have hkA : A * max 5 (2 * A) ≤ k := le_trans (le_max_left _ _) (le_of_lt hk_gt)
  have hkB : B * (16 * d) ≤ k :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hk_gt)
  have hkCheb : 8 * d * r ^ 2 ≤ k :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hk_gt)
  have hX_lt : X < 2 ^ k := Nat.lt_pow_succ_log_self (by omega) X
  have h2k_le : 2 ^ k ≤ 2 * X := by
    have hlog := Nat.pow_log_le_self 2 (Nat.ne_of_gt hXpos)
    dsimp [k]
    rw [pow_succ']
    omega
  let Fail := (Finset.range X).filter (fun n => 2 ≤ n ∧ ∀ i : ℕ, n ^ p ≤ (collatzStep^[i] n) ^ q)
  let Bad := (Finset.range (2 ^ k)).filter (fun n => (r + 1) * k < 2 * r * ocount k n)
  have hcov : Fail ⊆ Finset.range (X / (4 * d)) ∪ Bad := by
    intro n hn
    obtain ⟨hnX, hn2, hfail⟩ := Finset.mem_filter.mp hn
    have hn_ltX : n < X := Finset.mem_range.mp hnX
    have hn_lt2k : n < 2 ^ k := lt_trans hn_ltX hX_lt
    by_cases hsmall : n < X / (4 * d)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsmall)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt2k, ?_⟩
      by_contra hgood
      have hratio : 2 * r * ocount k n ≤ (r + 1) * k := by omega
      have hTn_le : T^[k] n ≤ (k + 1) * 3 ^ ocount k n := T_iter_le_of_lt_two_pow hn_lt2k
      have h2k_le_n : 2 ^ k ≤ 16 * d * n := by
        have hdiv_le : X / (4 * d) ≤ n := by omega
        have hX_le : X < 4 * d * (n + 1) := by
          have hdm := Nat.div_add_mod X (4 * d)
          have hmod := Nat.mod_lt X (by omega : 0 < 4 * d)
          have hmul := Nat.mul_le_mul_left (4 * d) hdiv_le
          have hexp : 4 * d * (n + 1) = 4 * d * n + 4 * d := by ring
          omega
        have h2X : 2 * X ≤ 16 * d * n := by
          have h1 : 2 * (4 * d * (n + 1)) = 8 * d * n + 8 * d := by ring
          have h2 : 8 * d ≤ 8 * d * n := by nlinarith only [hn2]
          have h3 : 16 * d * n = 8 * d * n + 8 * d * n := by ring
          omega
        omega
      have hLHS : (T^[k] n) ^ A ≤ (k + 1) ^ A * (3 ^ ((r + 1) * q)) ^ k := by
        have hexp_le : ocount k n * A ≤ (r + 1) * q * k := by
          have h1 : ocount k n * A = q * (2 * r * ocount k n) := by dsimp [A]; ring
          have h2 : (r + 1) * q * k = q * ((r + 1) * k) := by ring
          rw [h1, h2]
          exact Nat.mul_le_mul_left q hratio
        calc (T^[k] n) ^ A
            ≤ ((k + 1) * 3 ^ ocount k n) ^ A := Nat.pow_le_pow_left hTn_le A
          _ = (k + 1) ^ A * (3 ^ ocount k n) ^ A := mul_pow _ _ _
          _ = (k + 1) ^ A * 3 ^ (ocount k n * A) := by rw [← pow_mul]
          _ ≤ (k + 1) ^ A * 3 ^ ((r + 1) * q * k) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_le)
          _ = (k + 1) ^ A * (3 ^ ((r + 1) * q)) ^ k := by rw [pow_mul 3 ((r + 1) * q) k]
      have hcoef : (k + 1) ^ A * (16 * d) ^ B < 4 ^ k := by
        have h1 := poly_lt_two_pow hA1 hkA
        have h2 := const_lt_two_pow hB1 hkB
        have hmul := Nat.mul_lt_mul'' h1 h2
        have h4 : 2 ^ k * 2 ^ k = 4 ^ k := by
          rw [← mul_pow]; rfl
        rw [h4] at hmul
        exact hmul
      have hstrict : (16 * d) ^ B * (T^[k] n) ^ A < (16 * d) ^ B * (n ^ p) ^ (2 * r) := by
        calc (16 * d) ^ B * (T^[k] n) ^ A
            ≤ (16 * d) ^ B * ((k + 1) ^ A * (3 ^ ((r + 1) * q)) ^ k) :=
              Nat.mul_le_mul_left _ hLHS
          _ = ((k + 1) ^ A * (16 * d) ^ B) * (3 ^ ((r + 1) * q)) ^ k := by
              rw [← mul_assoc, mul_comm ((16 * d) ^ B) ((k + 1) ^ A)]
          _ < 4 ^ k * (3 ^ ((r + 1) * q)) ^ k :=
              Nat.mul_lt_mul_of_pos_right hcoef (pow_pos (pow_pos (by decide : 0 < 3) _) _)
          _ = (4 * 3 ^ ((r + 1) * q)) ^ k := (mul_pow 4 (3 ^ ((r + 1) * q)) k).symm
          _ ≤ (2 ^ B) ^ k := Nat.pow_le_pow_left hmargin k
          _ = (2 ^ k) ^ B := by rw [← pow_mul, ← pow_mul, mul_comm B k]
          _ ≤ (16 * d * n) ^ B := Nat.pow_le_pow_left h2k_le_n B
          _ = (16 * d) ^ B * (n ^ p) ^ (2 * r) := by
              rw [mul_pow (16 * d) n B, ← pow_mul n p (2 * r), show p * (2 * r) = B by dsimp [B]; ring]
      have hpowA : ((T^[k] n) ^ q) ^ (2 * r) < (n ^ p) ^ (2 * r) := by
        have hlt := Nat.lt_of_mul_lt_mul_left hstrict
        rw [← pow_mul (T^[k] n) q (2 * r), show q * (2 * r) = A by dsimp [A]; ring]
        exact hlt
      have hdrop : (T^[k] n) ^ q < n ^ p := by
        by_contra hge
        exact not_le_of_gt hpowA (Nat.pow_le_pow_left (by omega) (2 * r))
      obtain ⟨s, hs⟩ := T_iter_is_collatz_iter k n
      have hge := hfail s
      rw [hs] at hge
      omega
  have hcard_le : Fail.card ≤ X / (4 * d) + Bad.card := by
    calc Fail.card
        ≤ (Finset.range (X / (4 * d)) ∪ Bad).card := Finset.card_le_card hcov
      _ ≤ (Finset.range (X / (4 * d))).card + Bad.card := Finset.card_union_le _ _
      _ = X / (4 * d) + Bad.card := by rw [Finset.card_range]
  have h4d_small : 4 * d * (X / (4 * d)) ≤ X := Nat.mul_div_le X (4 * d)
  have h4d_bad : 4 * d * Bad.card ≤ X := by
    have hb := bad_ocount_bound r k hk_pos
    have h8d : 8 * d * Bad.card ≤ 2 ^ k := by
      have hr2_pos : 0 < r ^ 2 := by nlinarith only [hr1]
      have hmul : r ^ 2 * (8 * d * Bad.card) ≤ r ^ 2 * 2 ^ k := by
        calc r ^ 2 * (8 * d * Bad.card)
            = (8 * d * r ^ 2) * Bad.card := by ring
          _ ≤ k * Bad.card := Nat.mul_le_mul_right _ hkCheb
          _ ≤ r ^ 2 * 2 ^ k := hb
      exact Nat.le_of_mul_le_mul_left hmul hr2_pos
    have h2 : 2 * (4 * d * Bad.card) ≤ 2 * X := by
      have : 2 * (4 * d * Bad.card) = 8 * d * Bad.card := by ring
      omega
    omega
  have h4d_all : 4 * (d * Fail.card) < 4 * X := by
    have hmul := Nat.mul_le_mul_left (4 * d) hcard_le
    have hexp : 4 * d * (X / (4 * d) + Bad.card) = 4 * d * (X / (4 * d)) + 4 * d * Bad.card := by ring
    have hassoc : 4 * (d * Fail.card) = 4 * d * Fail.card := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left h4d_all
