import OMAStatements.S_oeis_a296361

open PowerSeries

namespace A296361Aux
open OMA.S_oeis_a296361

theorem ch2 (m : ℕ) : 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
  have h1 := Nat.add_one_mul_choose_eq (m + 1) 1
  have h2 := Nat.add_one_mul_choose_eq m 0
  simp only [Nat.choose_zero_right, Nat.choose_one_right] at h1 h2
  nlinarith

theorem ch3 (m : ℕ) : 6 * Nat.choose (m + 3) 3 = (m + 3) * (m + 2) * (m + 1) := by
  have := Nat.add_one_mul_choose_eq (m + 2) 2
  have := ch2 m
  nlinarith

theorem ch4 (m : ℕ) : 24 * Nat.choose (m + 4) 4 = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
  have := Nat.add_one_mul_choose_eq (m + 3) 3
  have := ch3 m
  nlinarith

theorem ch5 (m : ℕ) :
    120 * Nat.choose (m + 5) 5 = (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
  have := Nat.add_one_mul_choose_eq (m + 4) 4
  have := ch4 m
  nlinarith

theorem qch2 (m : ℕ) : (Nat.choose (m + 2) 2 : ℚ) = (m + 2) * (m + 1) / 2 := by
  have := ch2 m; rw [eq_div_iff (by norm_num)]; exact_mod_cast (by linarith : _)
theorem qch3 (m : ℕ) : (Nat.choose (m + 3) 3 : ℚ) = (m + 3) * (m + 2) * (m + 1) / 6 := by
  have := ch3 m; rw [eq_div_iff (by norm_num)]; exact_mod_cast (by linarith : _)
theorem qch4 (m : ℕ) : (Nat.choose (m + 4) 4 : ℚ) = (m + 4) * (m + 3) * (m + 2) * (m + 1) / 24 := by
  have := ch4 m; rw [eq_div_iff (by norm_num)]; exact_mod_cast (by linarith : _)
theorem qch5 (m : ℕ) :
    (Nat.choose (m + 5) 5 : ℚ) = (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) / 120 := by
  have := ch5 m; rw [eq_div_iff (by norm_num)]; exact_mod_cast (by linarith : _)

theorem divQ {S d : ℕ} (q : ℤ) (hd : 0 < d) (h : (S : ℚ) = (q : ℚ) * d) :
    ((S / d : ℕ) : ℚ) = q := by
  have h' : (S : ℤ) = q * d := by exact_mod_cast h
  have hq : 0 ≤ q := by
    by_contra hneg
    push Not at hneg
    have : q * (d : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast hd)
    omega
  lift q to ℕ using hq
  have : S = q * d := by exact_mod_cast h'
  rw [Nat.div_eq_of_eq_mul_left hd this]
  simp

theorem U0 (n : ℕ) (hn : 1 ≤ n) : U 0 (n * 6) = 1 := by
  unfold U
  simp only [Nat.gcd_zero_left, zero_add, Nat.zero_div, Nat.choose_zero_right, mul_one]
  rw [Nat.sum_totient]
  exact Nat.div_self (by omega)

theorem U1 (n : ℕ) : U 1 (n * 5) = 1 := by
  unfold U
  simp only [Nat.gcd_one_left, Nat.divisors_one, Finset.sum_singleton, Nat.totient_one,
    Nat.div_one, one_mul, Nat.choose_one_right]
  exact Nat.div_self (by omega)

theorem U6 : U 6 0 = 1 := by decide

theorem U2 (n : ℕ) : U 2 (n * 4) = 2 * n + 1 := by
  unfold U
  have hg : Nat.gcd 2 (n * 4) = 2 := Nat.gcd_eq_left ⟨2 * n, by ring⟩
  rw [hg, show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  have e : (2 + n * 4) / 2 = 2 * n + 1 := by omega
  rw [e, show (2 + n * 4) / 1 = (4 * n) + 2 by omega]
  have := ch2 (4 * n)
  simp only [Nat.totient_one, Nat.totient_two, one_mul, Nat.div_one, Nat.div_self two_pos,
    Nat.choose_one_right]
  apply Nat.div_eq_of_eq_mul_left (by omega)
  nlinarith

theorem U3 (n : ℕ) : (U 3 (n * 3) : ℚ) = (3 * n ^ 2 + 3 * n + 2) / 2 := by
  unfold U
  have hg : Nat.gcd 3 (n * 3) = 3 := Nat.gcd_eq_left ⟨n, by ring⟩
  rw [hg, show Nat.divisors 3 = {1, 3} by decide, Finset.sum_pair (by decide)]
  rw [show (3 + n * 3) / 3 = n + 1 by omega, show (3 + n * 3) / 1 = (3 * n) + 3 by omega]
  simp only [Nat.totient_one, one_mul, Nat.div_one, Nat.div_self three_pos, Nat.choose_one_right,
    show Nat.totient 3 = 2 by decide]
  rw [divQ (3 * (Nat.choose (n + 2) 2 : ℤ) - 3 * (n + 1) + 1) (by omega)]
  · push_cast; rw [qch2]; ring
  · push_cast; rw [qch3, qch2]; push_cast; ring

theorem U4 (n : ℕ) : (U 4 (n * 2) : ℚ) =
    (2 * n + 3) * (2 * n + 2) * (2 * n + 1) / 24 + (n + 1) / 4 +
      (if n % 2 = 0 then 1 / 2 else 0) := by
  unfold U
  obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hg : Nat.gcd 4 (2 * s * 2) = 4 := Nat.gcd_eq_left ⟨s, by ring⟩
    rw [hg, show Nat.divisors 4 = {1, 2, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    rw [show (4 + 2 * s * 2) / 4 = s + 1 by omega, show (4 + 2 * s * 2) / 2 = 2 * s + 2 by omega,
      show (4 + 2 * s * 2) / 1 = 4 * s + 4 by omega]
    simp only [Nat.totient_one, one_mul, Nat.div_one, Nat.totient_two, Nat.choose_one_right,
      show Nat.totient 4 = 2 by decide, show (4 : ℕ) / 4 = 1 by rfl, show (4 : ℕ) / 2 = 2 by rfl]
    rw [divQ (16 * (Nat.choose (s + 3) 3 : ℤ) - 24 * (Nat.choose (s + 2) 2 : ℤ) + 9 * (s + 1))
      (by omega)]
    · push_cast; rw [qch3, qch2, if_pos (by omega)]; ring
    · push_cast; rw [qch3, qch2, qch4, qch2]; push_cast; ring
  · have hg : Nat.gcd 4 ((2 * s + 1) * 2) = 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.gcd_mul_right,
        (Nat.coprime_two_left).2 (odd_two_mul_add_one s)]
    rw [hg, show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    rw [show (4 + (2 * s + 1) * 2) / 2 = 2 * s + 3 by omega,
      show (4 + (2 * s + 1) * 2) / 1 = 4 * s + 6 by omega]
    simp only [Nat.totient_one, one_mul, Nat.div_one, Nat.totient_two,
      show (4 : ℕ) / 2 = 2 by rfl]
    rw [divQ (16 * (Nat.choose (s + 3) 3 : ℤ) - 16 * (Nat.choose (s + 2) 2 : ℤ) + 3 * (s + 1))
      (by omega)]
    · push_cast; rw [qch3, qch2, if_neg (by omega)]; ring
    · push_cast
      rw [show 4 * s + 6 = (4 * s + 2) + 4 by ring, show 2 * s + 3 = (2 * s + 1) + 2 by ring,
        qch3, qch2, qch4, qch2]; push_cast; ring

theorem U5 (n : ℕ) : (U 5 (n * 1) : ℚ) =
    (n + 4) * (n + 3) * (n + 2) * (n + 1) / 120 + (if n % 5 = 0 then 4 / 5 else 0) := by
  unfold U
  rw [mul_one]
  obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 5 ∧ n = 5 * s + r := ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
  interval_cases r
  · have hg : Nat.gcd 5 (5 * s + 0) = 5 := Nat.gcd_eq_left ⟨s, by ring⟩
    rw [hg, show Nat.divisors 5 = {1, 5} by decide, Finset.sum_pair (by decide)]
    rw [show (5 + (5 * s + 0)) / 5 = s + 1 by omega, show (5 + (5 * s + 0)) / 1 = 5 * s + 5 by omega]
    simp only [Nat.totient_one, one_mul, Nat.div_one, Nat.choose_one_right, Nat.div_self (show 0 < 5 by norm_num),
      show Nat.totient 5 = 4 by decide]
    rw [divQ (125 * (Nat.choose (s + 4) 4 : ℤ) - 250 * (Nat.choose (s + 3) 3 : ℤ)
        + 150 * (Nat.choose (s + 2) 2 : ℤ) - 25 * (s + 1) + 1) (by omega)]
    · push_cast; rw [qch4, qch3, qch2, if_pos (by omega)]; ring
    · push_cast; rw [qch4, qch3, qch2, show 5 * s + 5 = 5 * s + 0 + 5 by ring, qch5]; push_cast; ring
  · have hg : Nat.gcd 5 (5 * s + 1) = 1 := by
      rw [Nat.gcd_rec, show (5 * s + 1) % 5 = 1 by omega]; rfl
    rw [hg, Nat.divisors_one, Finset.sum_singleton]
    simp only [Nat.totient_one, one_mul, Nat.div_one]
    rw [divQ (125 * (Nat.choose (s + 4) 4 : ℤ) - 225 * (Nat.choose (s + 3) 3 : ℤ)
        + 115 * (Nat.choose (s + 2) 2 : ℤ) - 14 * (s + 1)) (by omega)]
    · push_cast; rw [qch4, qch3, qch2, if_neg (by omega)]; ring
    · push_cast
      rw [qch4, qch3, qch2, show 5 + (5 * s + 1) = (5 * s + 1) + 5 by ring, qch5]
      push_cast; ring
  · have hg : Nat.gcd 5 (5 * s + 2) = 1 := by
      rw [Nat.gcd_rec, show (5 * s + 2) % 5 = 2 by omega]; rfl
    rw [hg, Nat.divisors_one, Finset.sum_singleton]
    simp only [Nat.totient_one, one_mul, Nat.div_one]
    rw [divQ (125 * (Nat.choose (s + 4) 4 : ℤ) - 200 * (Nat.choose (s + 3) 3 : ℤ)
        + 85 * (Nat.choose (s + 2) 2 : ℤ) - 7 * (s + 1)) (by omega)]
    · push_cast; rw [qch4, qch3, qch2, if_neg (by omega)]; ring
    · push_cast
      rw [qch4, qch3, qch2, show 5 + (5 * s + 2) = (5 * s + 2) + 5 by ring, qch5]
      push_cast; ring
  · have hg : Nat.gcd 5 (5 * s + 3) = 1 := by
      rw [Nat.gcd_rec, show (5 * s + 3) % 5 = 3 by omega]; rfl
    rw [hg, Nat.divisors_one, Finset.sum_singleton]
    simp only [Nat.totient_one, one_mul, Nat.div_one]
    rw [divQ (125 * (Nat.choose (s + 4) 4 : ℤ) - 175 * (Nat.choose (s + 3) 3 : ℤ)
        + 60 * (Nat.choose (s + 2) 2 : ℤ) - 3 * (s + 1)) (by omega)]
    · push_cast; rw [qch4, qch3, qch2, if_neg (by omega)]; ring
    · push_cast
      rw [qch4, qch3, qch2, show 5 + (5 * s + 3) = (5 * s + 3) + 5 by ring, qch5]
      push_cast; ring
  · have hg : Nat.gcd 5 (5 * s + 4) = 1 := by
      rw [Nat.gcd_rec, show (5 * s + 4) % 5 = 4 by omega]; rfl
    rw [hg, Nat.divisors_one, Finset.sum_singleton]
    simp only [Nat.totient_one, one_mul, Nat.div_one]
    rw [divQ (125 * (Nat.choose (s + 4) 4 : ℤ) - 150 * (Nat.choose (s + 3) 3 : ℤ)
        + 40 * (Nat.choose (s + 2) 2 : ℤ) - 1 * (s + 1)) (by omega)]
    · push_cast; rw [qch4, qch3, qch2, if_neg (by omega)]; ring
    · push_cast
      rw [qch4, qch3, qch2, show 5 + (5 * s + 4) = (5 * s + 4) + 5 by ring, qch5]
      push_cast; ring


def e2 (n : ℕ) : ℚ := if n % 2 = 0 then 1 else 0
def e5 (n : ℕ) : ℚ := if n % 5 = 0 then 1 else 0

def P (n : ℕ) : ℚ := 2 * (3 + (2 * n + 1) + (3 * n ^ 2 + 3 * n + 2) / 2 +
  (2 * n + 3) * (2 * n + 2) * (2 * n + 1) / 24 + (n + 1) / 4 +
  (n + 4) * (n + 3) * (n + 2) * (n + 1) / 120)

def F (n : ℕ) : ℚ := P n + e2 n + 8 / 5 * e5 n

theorem aF (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = F n := by
  unfold a
  rw [if_neg (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show 6 - 0 = 6 from rfl, show 6 - 1 = 5 from rfl, show 6 - 2 = 4 from rfl,
    show 6 - 3 = 3 from rfl, show 6 - 4 = 2 from rfl, show 6 - 5 = 1 from rfl,
    show 6 - 6 = 0 from rfl, mul_zero, U0 n (by omega), U1, U2, U6]
  push_cast
  rw [U3, U4, U5]
  unfold F P e2 e5
  split_ifs <;> ring

theorem Frec (m : ℕ) : (1) * F (m + 10) + (-3) * F (m + 9) + (2) * F (m + 8) + (2) * F (m + 7) + (-3) * F (m + 6) + (3) * F (m + 4) + (-2) * F (m + 3) + (-2) * F (m + 2) + (3) * F (m + 1) + (-1) * F (m + 0) = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 10 ∧ m = 10 * q + r := ⟨m / 10, m % 10, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 10).symm⟩
  unfold F
  interval_cases r
  · rw [show e2 (10 * q + 0 + 0) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 0 + 0) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 0 + 1) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 0 + 1) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 0 + 2) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 0 + 2) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 0 + 3) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 0 + 3) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 0 + 4) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 0 + 4) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 0 + 6) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 0 + 6) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 0 + 7) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 0 + 7) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 0 + 8) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 0 + 8) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 0 + 9) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 0 + 9) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 0 + 10) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 0 + 10) = 1 by unfold e5; rw [if_pos (by omega)]]
    unfold P
    push_cast
    ring
  · rw [show e2 (10 * q + 1 + 0) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 1 + 0) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 1 + 1) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 1 + 1) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 1 + 2) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 1 + 2) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 1 + 3) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 1 + 3) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 1 + 4) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 1 + 4) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 1 + 6) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 1 + 6) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 1 + 7) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 1 + 7) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 1 + 8) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 1 + 8) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 1 + 9) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 1 + 9) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 1 + 10) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 1 + 10) = 0 by unfold e5; rw [if_neg (by omega)]]
    unfold P
    push_cast
    ring
  · rw [show e2 (10 * q + 2 + 0) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 2 + 0) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 2 + 1) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 2 + 1) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 2 + 2) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 2 + 2) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 2 + 3) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 2 + 3) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 2 + 4) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 2 + 4) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 2 + 6) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 2 + 6) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 2 + 7) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 2 + 7) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 2 + 8) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 2 + 8) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 2 + 9) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 2 + 9) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 2 + 10) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 2 + 10) = 0 by unfold e5; rw [if_neg (by omega)]]
    unfold P
    push_cast
    ring
  · rw [show e2 (10 * q + 3 + 0) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 3 + 0) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 3 + 1) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 3 + 1) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 3 + 2) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 3 + 2) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 3 + 3) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 3 + 3) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 3 + 4) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 3 + 4) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 3 + 6) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 3 + 6) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 3 + 7) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 3 + 7) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 3 + 8) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 3 + 8) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 3 + 9) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 3 + 9) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 3 + 10) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 3 + 10) = 0 by unfold e5; rw [if_neg (by omega)]]
    unfold P
    push_cast
    ring
  · rw [show e2 (10 * q + 4 + 0) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 4 + 0) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 4 + 1) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 4 + 1) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 4 + 2) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 4 + 2) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 4 + 3) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 4 + 3) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 4 + 4) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 4 + 4) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 4 + 6) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 4 + 6) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 4 + 7) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 4 + 7) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 4 + 8) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 4 + 8) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 4 + 9) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 4 + 9) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 4 + 10) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 4 + 10) = 0 by unfold e5; rw [if_neg (by omega)]]
    unfold P
    push_cast
    ring
  · rw [show e2 (10 * q + 5 + 0) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 5 + 0) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 5 + 1) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 5 + 1) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 5 + 2) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 5 + 2) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 5 + 3) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 5 + 3) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 5 + 4) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 5 + 4) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 5 + 6) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 5 + 6) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 5 + 7) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 5 + 7) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 5 + 8) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 5 + 8) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 5 + 9) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 5 + 9) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 5 + 10) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 5 + 10) = 1 by unfold e5; rw [if_pos (by omega)]]
    unfold P
    push_cast
    ring
  · rw [show e2 (10 * q + 6 + 0) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 6 + 0) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 6 + 1) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 6 + 1) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 6 + 2) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 6 + 2) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 6 + 3) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 6 + 3) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 6 + 4) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 6 + 4) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 6 + 6) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 6 + 6) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 6 + 7) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 6 + 7) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 6 + 8) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 6 + 8) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 6 + 9) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 6 + 9) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 6 + 10) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 6 + 10) = 0 by unfold e5; rw [if_neg (by omega)]]
    unfold P
    push_cast
    ring
  · rw [show e2 (10 * q + 7 + 0) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 7 + 0) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 7 + 1) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 7 + 1) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 7 + 2) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 7 + 2) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 7 + 3) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 7 + 3) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 7 + 4) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 7 + 4) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 7 + 6) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 7 + 6) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 7 + 7) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 7 + 7) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 7 + 8) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 7 + 8) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 7 + 9) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 7 + 9) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 7 + 10) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 7 + 10) = 0 by unfold e5; rw [if_neg (by omega)]]
    unfold P
    push_cast
    ring
  · rw [show e2 (10 * q + 8 + 0) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 8 + 0) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 8 + 1) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 8 + 1) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 8 + 2) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 8 + 2) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 8 + 3) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 8 + 3) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 8 + 4) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 8 + 4) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 8 + 6) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 8 + 6) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 8 + 7) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 8 + 7) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 8 + 8) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 8 + 8) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 8 + 9) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 8 + 9) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 8 + 10) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 8 + 10) = 0 by unfold e5; rw [if_neg (by omega)]]
    unfold P
    push_cast
    ring
  · rw [show e2 (10 * q + 9 + 0) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 9 + 0) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 9 + 1) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 9 + 1) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 9 + 2) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 9 + 2) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 9 + 3) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 9 + 3) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 9 + 4) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 9 + 4) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 9 + 6) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 9 + 6) = 1 by unfold e5; rw [if_pos (by omega)], show e2 (10 * q + 9 + 7) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 9 + 7) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 9 + 8) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 9 + 8) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 9 + 9) = 1 by unfold e2; rw [if_pos (by omega)], show e5 (10 * q + 9 + 9) = 0 by unfold e5; rw [if_neg (by omega)], show e2 (10 * q + 9 + 10) = 0 by unfold e2; rw [if_neg (by omega)], show e5 (10 * q + 9 + 10) = 0 by unfold e5; rw [if_neg (by omega)]]
    unfold P
    push_cast
    ring

def dd : ℕ → ℚ
  | 0 => 1 | 1 => -3 | 2 => 2 | 3 => 2 | 4 => -3 | 5 => 0 | 6 => 3 | 7 => -2 | 8 => -2
  | 9 => 3 | 10 => -1 | _ => 0

def nn : ℕ → ℚ
  | 0 => 0 | 1 => 2 | 2 => 56 | 3 => -66 | 4 => -20 | 5 => 68 | 6 => -32 | 7 => -52 | 8 => 70
  | 9 => 16 | 10 => -64 | 11 => 26 | _ => 0

theorem hD : ((1 - X) ^ 5 * (1 + X) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℚ) =
    ∑ j ∈ Finset.range 11, PowerSeries.C (dd j) * X ^ j := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, dd, map_one, map_neg, map_ofNat,
    map_zero]
  ring

theorem hN : (2 * X * (1 + 28 * X - 33 * X ^ 2 - 10 * X ^ 3 + 34 * X ^ 4 - 16 * X ^ 5 - 26 * X ^ 6
      + 35 * X ^ 7 + 8 * X ^ 8 - 32 * X ^ 9 + 13 * X ^ 10) : PowerSeries ℚ) =
    ∑ j ∈ Finset.range 12, PowerSeries.C (nn j) * X ^ j := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, nn, map_neg, map_ofNat,
    map_zero]
  ring

theorem coeffD (A : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (A * ∑ j ∈ Finset.range 11, PowerSeries.C (dd j) * X ^ j) =
      ∑ j ∈ Finset.range 11, dd j * (if j ≤ n then PowerSeries.coeff (n - j) A else 0) := by
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show A * (PowerSeries.C (dd j) * X ^ j) = PowerSeries.C (dd j) * (A * X ^ j) by ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']

theorem coeffN (n : ℕ) :
    PowerSeries.coeff n (∑ j ∈ Finset.range 12, PowerSeries.C (nn j) * (X : PowerSeries ℚ) ^ j) =
      ∑ j ∈ Finset.range 12, nn j * (if n = j then 1 else 0) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]

theorem big (n : ℕ) (hn : 12 ≤ n) :
    ∑ j ∈ Finset.range 11, dd j * (a (n - j) : ℚ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  have := Frec (m + 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, dd]
  rw [aF _ (by omega), aF _ (by omega), aF _ (by omega), aF _ (by omega), aF _ (by omega),
    aF _ (by omega), aF _ (by omega), aF _ (by omega), aF _ (by omega), aF _ (by omega),
    aF _ (by omega)]
  simp only [show m + 12 - 0 = m + 2 + 10 by omega, show m + 12 - 1 = m + 2 + 9 by omega,
    show m + 12 - 2 = m + 2 + 8 by omega, show m + 12 - 3 = m + 2 + 7 by omega,
    show m + 12 - 4 = m + 2 + 6 by omega, show m + 12 - 5 = m + 2 + 5 by omega,
    show m + 12 - 6 = m + 2 + 4 by omega, show m + 12 - 7 = m + 2 + 3 by omega,
    show m + 12 - 8 = m + 2 + 2 by omega, show m + 12 - 9 = m + 2 + 1 by omega,
    show m + 12 - 10 = m + 2 + 0 by omega]
  linarith

theorem gfeq : PowerSeries.mk (fun n => (a n : ℚ)) *
    ((1 - X) ^ 5 * (1 + X) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
    2 * X * (1 + 28 * X - 33 * X ^ 2 - 10 * X ^ 3 + 34 * X ^ 4 - 16 * X ^ 5 - 26 * X ^ 6
      + 35 * X ^ 7 + 8 * X ^ 8 - 32 * X ^ 9 + 13 * X ^ 10) := by
  rw [hD, hN]
  ext n
  rw [coeffD, coeffN]
  simp only [PowerSeries.coeff_mk]
  by_cases hn : 12 ≤ n
  · rw [Finset.sum_congr rfl (fun j hj => by
      rw [if_pos (show j ≤ n by have := Finset.mem_range.1 hj; omega)])]
    rw [big n hn]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (by have := Finset.mem_range.1 hj; omega), mul_zero]
  · push Not at hn
    have h0 : (a 0 : ℚ) = 0 := by simp [a]
    have h1 : (a 1 : ℚ) = 2 := by simp [a]
    have hk : ∀ k, 2 ≤ k → (a k : ℚ) = F k := aF
    interval_cases n <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, dd, nn] <;>
    norm_num [h0, h1, hk, F, P, e2, e5]

end A296361Aux

open OMA.S_oeis_a296361 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296361.main := by
  have hc : PowerSeries.constantCoeff ((1 - X) ^ 5 * (1 + X) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) :
      PowerSeries ℚ) ≠ 0 := by
    simp
  refine ⟨?_, ?_⟩
  · unfold gf
    rw [← A296361Aux.gfeq, mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]
  · intro n hn
    have h := A296361Aux.big n (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, A296361Aux.dd] at h
    have h' : (a n : ℚ) = 3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4)
        - 3 * a (n - 6) + 2 * a (n - 7) + 2 * a (n - 8) - 3 * a (n - 9) + a (n - 10) := by
      simp only [Nat.sub_zero] at h
      linarith
    exact_mod_cast h'

-- The statement statements/oeis-a296361.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
