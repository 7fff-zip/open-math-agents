import OMAReductions.R_mse_3897185_R1

-- Reduction mse-3897185.R1.H1.R1 of step mse-3897185.R1.H1
-- Credit: @7fff-zip
-- Unconditionally proves for n ≡ 0 (mod 3):
--   1. Extension of the Fermat periodic divisor sieve to primes q = 17, 19, 23, 29, 31,
--      together with exact parity/mod-6 pruning of all sieve residue sets for q <= 31.
--   2. Half-order Quadratic Reciprocity strengthening for odd primes p | n + 1 with
--      p % 8 in {1, 3} and (p - 1) / 2 | n (non-vacuous even for odd n when p ≡ 3 mod 8).
--   3. New algebraic divisor family for odd primes p | 2 * n - 1: modulo p,
--      (-2)^n * ((n - 1)^n + n) ≡ 1 - (-2)^(n - 1), yielding p | (n - 1)^n + n whenever
--      p - 1 | n - 1, or whenever p % 8 in {1, 3} and (p - 1) / 2 | n - 1 (in particular
--      whenever 2 * n - 1 is prime and n % 4 in {1, 2}).
--   4. Complete kernel-checked composite verification for all 4 <= n <= 162 with n % 3 = 0.
-- Splits the remaining open cases above 162 by parity into H1 (n % 6 = 0) and H2 (n % 6 = 3).

namespace OMA.R_mse_3897185_R1_H1_R1

private lemma neg_two_ne_zero (p : ℕ) [Fact p.Prime] (hodd : Odd p) : (-2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by
    have : (2 : ZMod p) = 0 := neg_eq_zero.mp h
    exact_mod_cast this
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  rcases Nat.prime_two.eq_one_or_self_of_dvd p h' with h1 | h2
  · exact (Fact.out : p.Prime).one_lt.ne' h1
  · obtain ⟨t, ht⟩ := hodd
    omega

/-- Quadratic reciprocity for `-2`: when `p % 8 ∈ {1, 3}`, `-2` is a nonzero square in `ZMod p`,
so `(-2) ^ ((p - 1) / 2) = 1`. -/
private lemma neg_two_pow_half_eq_one (p : ℕ) [Fact p.Prime]
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) : (-2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have hodd : Odd p := ⟨p / 2, by omega⟩
  have h2ne : (-2 : ZMod p) ≠ 0 := neg_two_ne_zero p hodd
  obtain ⟨u, hu⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr hp8
  have hu0 : u ≠ 0 := by
    intro h0
    apply h2ne
    rw [hu, h0, mul_zero]
  have hmul : 2 * ((p - 1) / 2) = p - 1 := by omega
  calc
    (-2 : ZMod p) ^ ((p - 1) / 2) = (u ^ 2) ^ ((p - 1) / 2) := by rw [hu, sq]
    _ = u ^ (2 * ((p - 1) / 2)) := (pow_mul u 2 _).symm
    _ = u ^ (p - 1) := by rw [hmul]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hu0

/-- Half-order strengthening of `dvd_of_succ`: if `p` is a prime with `p % 8 ∈ {1, 3}`,
`p ∣ n + 1`, and `(p - 1) / 2 ∣ n`, then `p ∣ (n - 1) ^ n + n`. -/
private lemma dvd_of_succ_half (p n : ℕ) (hp : p.Prime) (hp8 : p % 8 = 1 ∨ p % 8 = 3)
    (hn : 1 ≤ n) (h1 : p ∣ n + 1) (h2 : (p - 1) / 2 ∣ n) : p ∣ (n - 1) ^ n + n := by
  have := Fact.mk hp
  rw [← CharP.cast_eq_zero_iff (ZMod p) p]
  have hc : (n : ZMod p) = -1 := by
    have h0 : ((n + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).2 h1
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hb : ((n - 1 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub hn, hc]
    ring
  obtain ⟨k, hk⟩ := h2
  rw [Nat.cast_add, Nat.cast_pow, hb, hc, hk, pow_mul, neg_two_pow_half_eq_one p hp8, one_pow]
  ring

/-- Core identity for odd primes `p ∣ 2 * n - 1`: modulo `p`,
`(-2) ^ n * ((n - 1) ^ n + n) = 1 - (-2) ^ (n - 1)`. -/
private lemma dvd_of_double_sub_one_core (p n : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hn : 1 ≤ n) (h1 : p ∣ 2 * n - 1) (hpow : (-2 : ZMod p) ^ (n - 1) = 1) :
    p ∣ (n - 1) ^ n + n := by
  have := Fact.mk hp
  rw [← CharP.cast_eq_zero_iff (ZMod p) p]
  have h2ne : (-2 : ZMod p) ≠ 0 := neg_two_ne_zero p hodd
  have h2n : 2 * (n : ZMod p) = 1 := by
    have h0 : ((2 * n - 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).2 h1
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hbase : (-2 : ZMod p) * ((n : ZMod p) - 1) = 1 := by
    linear_combination -h2n
  have hterm1 : (-2 : ZMod p) ^ n * ((n : ZMod p) - 1) ^ n = 1 := by
    rw [← mul_pow, hbase, one_pow]
  have hterm2 : (-2 : ZMod p) ^ n * (n : ZMod p) = -((-2 : ZMod p) ^ (n - 1)) := by
    have hpow_succ : (-2 : ZMod p) ^ n = (-2 : ZMod p) ^ (n - 1) * (-2) := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    rw [hpow_succ]
    linear_combination ((-2 : ZMod p) ^ (n - 1)) * (-h2n)
  have hprod : (-2 : ZMod p) ^ n * ((((n - 1) ^ n + n : ℕ) : ZMod p)) = 0 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one, mul_add, hterm1, hterm2, hpow]
    ring
  exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero n h2ne)

/-- Full-order `2 * n - 1` divisibility: any odd prime `p ∣ 2 * n - 1` with `p - 1 ∣ n - 1`
divides `(n - 1) ^ n + n`. -/
private lemma dvd_of_double_sub_one (p n : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hn : 1 ≤ n) (h1 : p ∣ 2 * n - 1) (h2 : p - 1 ∣ n - 1) : p ∣ (n - 1) ^ n + n := by
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := h2
  have hpow : (-2 : ZMod p) ^ (n - 1) = 1 := by
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one (neg_two_ne_zero p hodd), one_pow]
  exact dvd_of_double_sub_one_core p n hp hodd hn h1 hpow

/-- Half-order `2 * n - 1` divisibility: any prime `p ∣ 2 * n - 1` with `p % 8 ∈ {1, 3}` and
`(p - 1) / 2 ∣ n - 1` divides `(n - 1) ^ n + n`. -/
private lemma dvd_of_double_sub_one_half (p n : ℕ) (hp : p.Prime)
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) (hn : 1 ≤ n) (h1 : p ∣ 2 * n - 1)
    (h2 : (p - 1) / 2 ∣ n - 1) : p ∣ (n - 1) ^ n + n := by
  have := Fact.mk hp
  have hodd : Odd p := ⟨p / 2, by omega⟩
  obtain ⟨k, hk⟩ := h2
  have hpow : (-2 : ZMod p) ^ (n - 1) = 1 := by
    rw [hk, pow_mul, neg_two_pow_half_eq_one p hp8, one_pow]
  exact dvd_of_double_sub_one_core p n hp hodd hn h1 hpow

/-- Growth bound ensuring any divisor of `2 * n - 1` is strictly less than `(n - 1) ^ n + n`
for all `n ≥ 4`. -/
private lemma double_sub_one_lt (n : ℕ) (hn : 4 ≤ n) : 2 * n - 1 < (n - 1) ^ n + n := by
  have h1 : 3 ≤ (n - 1) ^ (n - 1) :=
    calc
      3 ≤ n - 1 := by omega
      _ = (n - 1) ^ 1 := (pow_one _).symm
      _ ≤ (n - 1) ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 * (n - 1) ≤ (n - 1) ^ n := by
    calc
      3 * (n - 1) = (n - 1) * 3 := by ring
      _ ≤ (n - 1) * (n - 1) ^ (n - 1) := Nat.mul_le_mul_left _ h1
      _ = (n - 1) ^ (n - 1 + 1) := (pow_succ' (n - 1) (n - 1)).symm
      _ = (n - 1) ^ n := by rw [show n - 1 + 1 = n by omega]
  omega

/-- Kernel-checked factor table `(k, d)` for all `53` multiples of `3` in `4 ≤ n ≤ 162`,
where `n = 3 * (k + 2)` and `d` is a proper nontrivial divisor of `(n - 1) ^ n + n`. -/
private lemma small_table :
    ∃ L : List (ℕ × ℕ),
      L.map Prod.fst = List.range 53 ∧
      ∀ p ∈ L,
        2 ≤ p.2 ∧
        p.2 < (3 * (p.1 + 2) - 1) ^ (3 * (p.1 + 2)) + 3 * (p.1 + 2) ∧
        (((3 * (p.1 + 2) - 1) ^ (3 * (p.1 + 2)) + 3 * (p.1 + 2)) % p.2 = 0) := by
  refine ⟨[
    (0, 7), (1, 17), (2, 13), (3, 277), (4, 11),
    (5, 41), (6, 5), (7, 1151), (8, 31), (9, 5),
    (10, 37), (11, 271), (12, 43), (13, 71), (14, 7),
    (15, 130657613), (16, 107), (17, 113), (18, 53), (19, 13355959),
    (20, 67), (21, 137), (22, 73), (23, 43), (24, 79),
    (25, 29), (26, 5), (27, 19), (28, 7), (29, 5),
    (30, 97), (31, 13), (32, 103), (33, 1033), (34, 31),
    (35, 7309), (36, 179), (37, 227), (38, 11), (39, 6630359),
    (40, 127), (41, 167), (42, 7), (43, 127), (44, 139),
    (45, 281), (46, 5), (47, 2351), (48, 151), (49, 5),
    (50, 157), (51, 679685497067), (52, 163)
  ], rfl, ?_⟩
  decide

/-- Unconditional composite proof for all `4 ≤ n ≤ 162` with `n % 3 = 0`. -/
private lemma small_cases (n : ℕ) (hn4 : 4 ≤ n) (hle : n ≤ 162) (hm3 : n % 3 = 0) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  rcases small_table with ⟨L, hfst, hall⟩
  have hk : n / 3 - 2 ∈ List.range 53 := List.mem_range.mpr (by omega)
  rw [← hfst, List.mem_map] at hk
  rcases hk with ⟨⟨_, d⟩, hmem, rfl⟩
  rcases hall _ hmem with ⟨hd2, hdlt, hdmod⟩
  have hn_eq : 3 * (n / 3 - 2 + 2) = n := by omega
  rw [hn_eq] at hdlt hdmod
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdmod) hd2 hdlt

/-- Even multiples of `3` above `162` (`n % 6 = 0`), after parity-pruned sieving through `q = 31`
and removing both `n + 1` and `2 * n - 1` Fermat/Quadratic-Reciprocity divisor families. -/
def H1 : Prop :=
  ∀ n : ℕ, 162 < n → n % 6 = 0 →
    n % 20 ≠ 4 →
    n % 42 ≠ 6 →
    n % 110 ∉ ({6, 10, 18, 74} : Finset ℕ) →
    n % 156 ≠ 12 →
    n % 272 ∉ ({4, 16, 152, 246, 268, 270} : Finset ℕ) →
    n % 342 ≠ 18 →
    n % 506 ∉ ({22, 38, 80, 106, 158, 180, 212, 306, 458, 470, 500} : Finset ℕ) →
    n % 812 ∉ ({6, 28, 194, 312, 382, 412, 468, 654, 788, 792} : Finset ℕ) →
    n % 930 ∉ ({30, 108, 426, 804} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → p ∣ n + 1 → ¬ p - 1 ∣ n) →
    (∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → p ∣ n + 1 → ¬ (p - 1) / 2 ∣ n) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → p ∣ 2 * n - 1 → ¬ (p - 1) / 2 ∣ n - 1) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- Odd multiples of `3` above `162` (`n % 6 = 3`), after parity-pruned sieving through `q = 31`
and removing both `n + 1` and `2 * n - 1` Fermat/Quadratic-Reciprocity divisor families. -/
def H2 : Prop :=
  ∀ n : ℕ, 162 < n → n % 6 = 3 →
    n % 20 ≠ 13 →
    n % 110 ∉ ({3, 61, 65, 97} : Finset ℕ) →
    n % 156 ≠ 99 →
    n % 272 ∉ ({9, 91, 109, 131, 145, 181} : Finset ℕ) →
    n % 342 ∉ ({87, 189} : Finset ℕ) →
    n % 506 ∉ ({29, 31, 41, 53, 217, 247, 265, 269, 359, 433, 465} : Finset ℕ) →
    n % 812 ∉ ({65, 81, 143, 193, 273, 421, 467, 471, 487, 765} : Finset ℕ) →
    n % 930 ∉ ({171, 339, 573, 903} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → p ∣ n + 1 → ¬ (p - 1) / 2 ∣ n) →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ 2 * n - 1 → ¬ p - 1 ∣ n - 1) →
    (∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → p ∣ 2 * n - 1 → ¬ (p - 1) / 2 ∣ n - 1) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

theorem main : H1 → H2 → OMA.R_mse_3897185_R1.H1 := by
  intro h1 h2 n hn hm3 h5 h7 h11 h13 hP hX
  by_cases hle : n ≤ 162
  · exact small_cases n hn hle hm3 hX
  have hgt : 162 < n := by omega
  have hb := OMA.R_mse_3897185_R1.big n hn
  have h2lt := double_sub_one_lt n hn
  have kill : ∀ q, 2 ≤ q → q < (n - 1) ^ n + n → q ∣ (n - 1) ^ n + n → False :=
    fun q hq2 hq hd => Nat.not_prime_of_dvd_of_lt hd hq2 hq hX
  have hP_half : ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → p ∣ n + 1 → ¬ (p - 1) / 2 ∣ n := by
    intro p hp hp8 hd1 hd2
    have hle_p : p ≤ n + 1 := Nat.le_of_dvd (by omega) hd1
    exact kill p hp.two_le (by omega) (dvd_of_succ_half p n hp hp8 (by omega) hd1 hd2)
  have hD_half : ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → p ∣ 2 * n - 1 → ¬ (p - 1) / 2 ∣ n - 1 := by
    intro p hp hp8 hd1 hd2
    have hle_p : p ≤ 2 * n - 1 := Nat.le_of_dvd (by omega) hd1
    exact kill p hp.two_le (by omega) (dvd_of_double_sub_one_half p n hp hp8 (by omega) hd1 hd2)
  have hm6 : n % 6 = 0 ∨ n % 6 = 3 := by omega
  rcases hm6 with h6 | h6
  · by_cases h17 : n % 272 ∈ ({4, 16, 152, 246, 268, 270} : Finset ℕ)
    · exact kill 17 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res 17 272 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h17)
    by_cases h19 : n % 342 = 18
    · exact kill 19 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res_one 19 n 18 (by norm_num) (by omega) h19 (by omega) (by decide +kernel))
    by_cases h23 : n % 506 ∈ ({22, 38, 80, 106, 158, 180, 212, 306, 458, 470, 500} : Finset ℕ)
    · exact kill 23 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res 23 506 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h23)
    by_cases h29 : n % 812 ∈ ({6, 28, 194, 312, 382, 412, 468, 654, 788, 792} : Finset ℕ)
    · exact kill 29 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res 29 812 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h29)
    by_cases h31 : n % 930 ∈ ({30, 108, 426, 804} : Finset ℕ)
    · exact kill 31 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res 31 930 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h31)
    have h5' : n % 20 ≠ 4 := fun h => h5 (by simp [h])
    have h7' : n % 42 ≠ 6 := fun h => h7 (by simp [h])
    have h11' : n % 110 ∉ ({6, 10, 18, 74} : Finset ℕ) := by
      intro h; apply h11; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
    have h13' : n % 156 ≠ 12 := fun h => h13 (by simp [h])
    have hP_even : ∀ p : ℕ, p.Prime → p ∣ n + 1 → ¬ p - 1 ∣ n := by
      intro p hp hd1
      have hodd_p : Odd p := by
        rcases hp.eq_two_or_odd with rfl | ho
        · obtain ⟨k, hk⟩ := hd1; omega
        · exact ⟨p / 2, by omega⟩
      exact hP p hp hodd_p hd1
    have hD3 : ∀ p : ℕ, p.Prime → p % 8 = 3 → p ∣ 2 * n - 1 → ¬ (p - 1) / 2 ∣ n - 1 :=
      fun p hp hp3 => hD_half p hp (Or.inr hp3)
    exact h1 n hgt h6 h5' h7' h11' h13' h17 h19 h23 h29 h31 hP_even hP_half hD3 hX
  · by_cases h17 : n % 272 ∈ ({9, 91, 109, 131, 145, 181} : Finset ℕ)
    · exact kill 17 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res 17 272 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h17)
    by_cases h19 : n % 342 ∈ ({87, 189} : Finset ℕ)
    · exact kill 19 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res 19 342 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h19)
    by_cases h23 : n % 506 ∈ ({29, 31, 41, 53, 217, 247, 265, 269, 359, 433, 465} : Finset ℕ)
    · exact kill 23 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res 23 506 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h23)
    by_cases h29 : n % 812 ∈ ({65, 81, 143, 193, 273, 421, 467, 471, 487, 765} : Finset ℕ)
    · exact kill 29 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res 29 812 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h29)
    by_cases h31 : n % 930 ∈ ({171, 339, 573, 903} : Finset ℕ)
    · exact kill 31 (by norm_num) (by omega)
        (OMA.R_mse_3897185_R1.dvd_of_res 31 930 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h31)
    have h5' : n % 20 ≠ 13 := fun h => h5 (by simp [h])
    have h11' : n % 110 ∉ ({3, 61, 65, 97} : Finset ℕ) := by
      intro h; apply h11; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; omega
    have h13' : n % 156 ≠ 99 := fun h => h13 (by simp [h])
    have hP3 : ∀ p : ℕ, p.Prime → p % 8 = 3 → p ∣ n + 1 → ¬ (p - 1) / 2 ∣ n :=
      fun p hp hp3 => hP_half p hp (Or.inr hp3)
    have hD_full : ∀ p : ℕ, p.Prime → Odd p → p ∣ 2 * n - 1 → ¬ p - 1 ∣ n - 1 := by
      intro p hp hodd_p hd1 hd2
      have hle_p : p ≤ 2 * n - 1 := Nat.le_of_dvd (by omega) hd1
      exact kill p hp.two_le (by omega) (dvd_of_double_sub_one p n hp hodd_p (by omega) hd1 hd2)
    exact h2 n hgt h6 h5' h11' h13' h17 h19 h23 h29 h31 hP3 hD_full hD_half hX

end OMA.R_mse_3897185_R1_H1_R1
