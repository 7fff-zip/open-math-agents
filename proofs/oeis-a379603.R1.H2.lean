import OMAReductions.R_oeis_a379603_R1

namespace A379603H2

open OMA.R_oeis_a379603_R1

-- Subtract each digit from 3 to form the complement in a string of threes.
lemma smallComplement (m x : ℕ) (hx : x < 10 ^ m)
    (hd : ∀ i : ℕ, x / 10 ^ i % 10 ≤ 3) :
    ∃ d : ℕ, 3 * (x + d) + 1 = 10 ^ m ∧ ∀ i : ℕ, d / 10 ^ i % 10 ≤ 3 := by
  induction m generalizing x with
  | zero =>
    simp at hx
    subst x
    exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    have hx0 : x % 10 ≤ 3 := by simpa using hd 0
    have hx' : x / 10 < 10 ^ m := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hx)
    obtain ⟨d, he, hd'⟩ := ih (x / 10) hx' (by
      intro i
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hd (i + 1))
    let y := 10 * d + (3 - x % 10)
    have hy : y / 10 = d := by dsimp [y]; omega
    refine ⟨y, ?_, ?_⟩
    · dsimp [y]
      rw [pow_succ, ← he]
      omega
    · intro i
      cases i with
      | zero => simp [y]; omega
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hy]
        exact hd' i

lemma lowBlock (x d m : ℕ) (hm : m ≤ d)
    (hd : ∀ i : ℕ, i < d → 6 ≤ x % 10 ^ d / 10 ^ i % 10) :
    2 * 10 ^ m ≤ 3 * (x % 10 ^ m) + 2 := by
  let a := x % 10 ^ d
  have hv : (10 : ℕ) ^ m ∣ 10 ^ d := pow_dvd_pow _ hm
  have hr : a % 10 ^ m = x % 10 ^ m := Nat.mod_mod_of_dvd x hv
  rw [← hr]
  apply lower_bound_of_digits_ge_six
  intro i hi
  have h := hd i (lt_of_lt_of_le hi hm)
  change 6 ≤ a / 10 ^ i % 10 at h
  have hs : a = (a / 10 ^ m) * 10 ^ m + a % 10 ^ m := by
    rw [mul_comm, Nat.div_add_mod]
  calc
    6 ≤ a / 10 ^ i % 10 := h
    _ = a % 10 ^ m / 10 ^ i % 10 := by
      conv_lhs => rw [hs]
      exact div_ten_pow_add_of_lt (Nat.mod_lt _ (by positivity)) hi

lemma powTenNine (j : ℕ) : ∃ t : ℕ, 10 ^ j = 9 * t + 1 := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨10 * t + 1, by rw [pow_succ, ht]; ring⟩

lemma gapImpossible (x L Q : ℕ) (hL : 0 < L)
    (hd : 2 * L ≤ 3 * (x % L) + 2)
    (hlo : 9 * x + L + 7 ≤ (9 * Q + 7) * L)
    (hhi : (9 * Q + 7) * L ≤ 9 * x + 7 * L) : False := by
  have hsplit := Nat.div_add_mod x L
  have hr := Nat.mod_lt x hL
  by_cases hq : Q ≤ x / L
  · have hmul := Nat.mul_le_mul_left L hq
    nlinarith only [hlo, hsplit, hmul, hd]
  · have hmul := Nat.mul_le_mul_left L (show x / L + 1 ≤ Q by omega)
    nlinarith only [hhi, hsplit, hmul, hr]

lemma gapBounds (B k D h : ℕ) (hB : 100000 ≤ B) (hh : 10 ≤ h)
    (hhD : h ≤ D) (hDh : D < 4 * h) (hk : 3 * k ≤ 5 * B)
    (hk' : 3 * B ≤ 2 * k) (he : 6 * k + 3 * D = 10 * B + 8) :
    9 * k ^ 2 + 10 * B * h + 7 ≤ 25 * B ^ 2 ∧
    25 * B ^ 2 ≤ 9 * k ^ 2 + 7 * (10 * B * h) := by
  let e := 5 * B - 3 * k
  have he' : e + 3 * k = 5 * B := by dsimp [e]; omega
  -- Factor the difference of squares using e = 5B - 3k.
  have hp : 9 * k ^ 2 + e * (5 * B + 3 * k) = 25 * B ^ 2 := by
    nlinarith only [congrArg (fun x : ℕ => x * (5 * B + 3 * k)) he']
  have hl := Nat.mul_le_mul (show 11 * h ≤ 10 * e by omega)
    (show 19 * B ≤ 2 * (5 * B + 3 * k) by omega)
  have hu := Nat.mul_le_mul (show e ≤ 6 * h by omega) (show 5 * B + 3 * k ≤ 10 * B by omega)
  have hBh := Nat.mul_le_mul hB hh
  constructor
  · nlinarith only [hp, hl, hBh]
  · nlinarith only [hp, hu, Nat.zero_le (B * h)]

end A379603H2

open A379603H2 OMA.R_oeis_a379603_R1

theorem OMA.solution : OMA.R_oeis_a379603_R1.H2 := by
  intro n k hn hk hkmax hsq hlow hsmall
  let B := 10 ^ n
  change 3 * k < 5 * B + 1 at hkmax
  have hB : 100000 ≤ B := Nat.pow_le_pow_right (n := 10) (by decide) hn
  have hpow : 10 ^ (2 * n) = B ^ 2 := by
    dsimp [B]
    rw [← pow_mul, mul_comm]
  rw [hpow] at hsq
  have hkmin : 3 * B ≤ 2 * k := by
    by_contra! hc
    have h := Nat.mul_le_mul hc.le hc.le
    nlinarith only [h, hsq, Nat.mul_le_mul hB hB]
  let x := 2 * k - 3
  have hx : x + 3 = 2 * k := by dsimp [x]; omega
  obtain ⟨D, hD, hdigits⟩ := smallComplement (n + 1) x (by rw [pow_succ]; change x < B * 10; omega) hsmall
  rw [pow_succ] at hD
  change 3 * (x + D) + 1 = B * 10 at hD
  have he : 6 * k + 3 * D = 10 * B + 8 := by omega
  obtain ⟨t, ht⟩ := three_dvd_five_pow_add_one n
  change 5 * B + 1 = 3 * t at ht
  have hDmin : 4 ≤ D := by omega
  have hDmax : D < B := by omega
  let j := Nat.log 10 D
  let h := 10 ^ j
  have hhD : h ≤ D := Nat.pow_log_le_self 10 (by omega)
  have hD10 : D < h * 10 := by simpa [pow_succ, h, j] using Nat.lt_pow_succ_log_self (b := 10) (by decide) D
  have hq : D / h < 10 := Nat.div_lt_of_lt_mul hD10
  have hd := hdigits j
  change D / h % 10 ≤ 3 at hd
  rw [Nat.mod_eq_of_lt hq] at hd
  have hDh : D < 4 * h := by
    have hp : 0 < h := by dsimp [h]; positivity
    exact (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have hjpos : 1 ≤ j := by
    by_contra! hj
    have hj0 : j = 0 := by omega
    simp [h, hj0] at hDh
    omega
  have hh : 10 ≤ h := Nat.pow_le_pow_right (n := 10) (by decide) hjpos
  have hjn : j < n := by
    by_contra! hc
    have : B ≤ h := Nat.pow_le_pow_right (n := 10) (by decide) hc
    omega
  let m := n + j + 1
  let L := 10 ^ m
  have hL : L = 10 * B * h := by simp [L, m, pow_add, B, h]; ring
  have hmd : m ≤ 2 * n := by dsimp [m]; omega
  have hdL := lowBlock (k ^ 2) (2 * n) m hmd hlow
  obtain ⟨a, ha⟩ := powTenNine (2 * n - m)
  have hdecomp : B ^ 2 = L * (9 * a + 1) := by
    rw [← ha, ← hpow]
    change 10 ^ (2 * n) = 10 ^ m * 10 ^ (2 * n - m)
    rw [← pow_add, Nat.add_sub_of_le hmd]
  -- The quotient of 25B² by L is 7 modulo 9.
  have hF : 25 * B ^ 2 = (9 * (25 * a + 2) + 7) * L := by rw [hdecomp]; ring
  obtain ⟨hl, hu⟩ := gapBounds B k D h hB hh hhD hDh (by omega) hkmin he
  rw [← hL, hF] at hl hu
  exact gapImpossible (k ^ 2) L (25 * a + 2) (by dsimp [L]; positivity) hdL hl hu
