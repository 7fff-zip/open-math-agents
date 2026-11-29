import OMAReductions.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1

/-!
# Sums of four cubes: the class `38 (mod 108)` (Demjanenko 1966)

Every integer `n ≡ 38 (mod 108)` is a sum of four integer cubes. The argument is Demjanenko's
(Izv. Vyssh. Uchebn. Zaved. Mat. 1966, no. 5, 64–69), as translated by Henri Cohen in the note
*On sums of four cubes* (2004).

* If `3323 ∣ n`, then `n = 3323 (108 x + 46)` and a polynomial identity of degree two in `x`
  applies (`case_dvd`).
* If `3323 ∤ n`, put
  `x = 24k + 163a + 7563b`, `y = -(27k + 173a + 7309b)`, `z = 19k + 89a + 2693b`,
  `t = -(10k - a + 2b)`. Then `x³ + y³ + z³ + t³ = -59814 (a² - 3420 b²) k + P(a, b)` with
  `P(a, b) = (a - 2b)³ + (163a + 7563b)³ + (-173a - 7309b)³ + (89a + 2693b)³` and
  `59814 = 18 · 3323`. For a solution of the Pell equation `a² - 3420 b² = 1` this is
  `-59814 k + P(a, b)`, so it is enough to find such `a, b` with `P(a, b) ≡ n` modulo `18` and
  modulo `3323`. Modulo `18` this holds when `a ≡ 1` and `b ≡ 0 (mod 6)`. Modulo `3323` one has
  the polynomial congruence `P(a, b) ≡ 889 (a + 556 b)³`, where `556² ≡ 3420 (mod 3323)`.
  The powers of the Pell solution `η = -(3041 + 52 √3420)³` satisfy `a ≡ 1`, `b ≡ 0 (mod 6)` and
  `a + 556 b ≡ 3231 ^ m (mod 3323)` (`pell_seq`), and `3231 ^ 3 ≡ 2217` is a primitive root
  modulo the prime `3323`, so `889 · (3231 ^ m)³` runs through all nonzero classes (`primroot`).
-/

namespace Cubes38

/-- The case `3323 ∣ n`: a polynomial identity. -/
lemma case_dvd (x : ℤ) :
    ∃ a b c d : ℤ, 3323 * (108 * x + 46) = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨29484 * x ^ 2 + 25143 * x + 5731, -29484 * x ^ 2 - 25089 * x - 5708,
    9828 * x ^ 2 + 8129 * x + 1802, -9828 * x ^ 2 - 8615 * x - 2009, by ring⟩

/-- Solutions of the Pell equation `a² - 3420 b² = 1` with `a ≡ 1`, `b ≡ 0 (mod 6)` and
`a + 556 b ≡ 3231 ^ m (mod 3323)`: the powers of `-(3041 + 52 √3420)³`. -/
lemma pell_seq (m : ℕ) : ∃ a b : ℤ, a ^ 2 - 3420 * b ^ 2 = 1 ∧ a % 6 = 1 ∧ b % 6 = 0 ∧
    (3323 : ℤ) ∣ a + 556 * b - 3231 ^ m := by
  induction m with
  | zero => exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  | succ m ih =>
    obtain ⟨a, b, h1, h2, h3, c, hc⟩ := ih
    refine ⟨-112488782561 * a - 6578430178320 * b, -1923517596 * a - 112488782561 * b,
      ?_, ?_, ?_, ?_⟩
    · linear_combination h1
    · omega
    · omega
    · exact ⟨-355692016 * (a + 556 * b) + 3231 * c + 92 * 1923517596 * b, by
        linear_combination (3231 : ℤ) * hc⟩

/-- Passing from a computation with natural numbers to `ZMod 3323`. -/
lemma zmod_pow_eq_one (x k : ℕ) (h : x ^ k % 3323 = 1) : (x : ZMod 3323) ^ k = 1 := by
  have h2 : ((x ^ k : ℕ) : ZMod 3323) = ((1 : ℕ) : ZMod 3323) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simp [h])
  exact_mod_cast h2

lemma zmod_pow_ne_one (x k : ℕ) (h : x ^ k % 3323 ≠ 1) : (x : ZMod 3323) ^ k ≠ 1 := by
  intro h1
  apply h
  have h2 : ((x ^ k : ℕ) : ZMod 3323) = ((1 : ℕ) : ZMod 3323) := by
    push_cast
    exact h1
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2
  simpa using h3

/-- `2217 = 3231 ^ 3` is a primitive root modulo the prime `3323`, so every integer prime to
`3323` is congruent to `889 * (3231 ^ m) ^ 3` for some `m`. -/
lemma primroot (n : ℤ) (h : ¬ (3323 : ℤ) ∣ n) :
    ∃ m : ℕ, (3323 : ℤ) ∣ 889 * (3231 ^ m) ^ 3 - n := by
  have : Fact (Nat.Prime 3323) := ⟨by norm_num⟩
  have hn : ((n : ℤ) : ZMod 3323) ≠ 0 := fun h0 =>
    h (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd n 3323).1 h0)
  have hG : (2217 : ZMod 3323) ≠ 0 := by
    intro h0
    have h1 : (3323 : ℕ) ∣ 2217 := (ZMod.natCast_eq_zero_iff 2217 3323).1 (by exact_mod_cast h0)
    omega
  have h889 : (889 : ZMod 3323) ≠ 0 := by
    intro h0
    have h1 : (3323 : ℕ) ∣ 889 := (ZMod.natCast_eq_zero_iff 889 3323).1 (by exact_mod_cast h0)
    omega
  have hpow : ∀ k : ℕ, (Units.mk0 (2217 : ZMod 3323) hG) ^ k = 1 ↔
      ((2217 : ℕ) : ZMod 3323) ^ k = 1 := by
    intro k
    rw [Units.ext_iff]
    simp
  have hord : orderOf (Units.mk0 (2217 : ZMod 3323) hG) = 3322 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · rw [hpow]
      exact zmod_pow_eq_one 2217 3322 (by decide +kernel)
    · intro p hp hdvd
      have h3322 : (3322 : ℕ) = 2 * (11 * 151) := by norm_num
      have hcases : p = 2 ∨ p = 11 ∨ p = 151 := by
        rw [h3322] at hdvd
        rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
        · left
          exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
        · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
          · right; left
            exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
          · right; right
            exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
      rw [Ne, hpow]
      rcases hcases with rfl | rfl | rfl
      · exact zmod_pow_ne_one 2217 (3322 / 2) (by decide +kernel)
      · exact zmod_pow_ne_one 2217 (3322 / 11) (by decide +kernel)
      · exact zmod_pow_ne_one 2217 (3322 / 151) (by decide +kernel)
  have htop : Subgroup.zpowers (Units.mk0 (2217 : ZMod 3323) hG) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, ZMod.card_units]
  have hall : ∀ y : (ZMod 3323)ˣ, ∃ m : ℕ, (Units.mk0 (2217 : ZMod 3323) hG) ^ m = y := by
    intro y
    have hy : y ∈ Subgroup.zpowers (Units.mk0 (2217 : ZMod 3323) hG) := by
      rw [htop]
      exact Subgroup.mem_top y
    exact (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hy)
  obtain ⟨m, hm⟩ := hall (Units.mk0 (n : ZMod 3323) hn * (Units.mk0 (889 : ZMod 3323) h889)⁻¹)
  refine ⟨m, ?_⟩
  have hval : (2217 : ZMod 3323) ^ m = (n : ZMod 3323) * (889 : ZMod 3323)⁻¹ := by
    have h1 := congrArg Units.val hm
    simpa using h1
  have h3 : (3231 : ZMod 3323) ^ 3 = 2217 := by
    have h4 : ((3231 ^ 3 : ℕ) : ZMod 3323) = ((2217 : ℕ) : ZMod 3323) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by norm_num)
    exact_mod_cast h4
  have hz : ((889 * (3231 ^ m) ^ 3 - n : ℤ) : ZMod 3323) = 0 := by
    push_cast
    rw [← pow_mul, mul_comm m 3, pow_mul, h3, hval, mul_comm (n : ZMod 3323), ← mul_assoc,
      mul_inv_cancel₀ h889, one_mul, sub_self]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3323).1 hz

/-- Combining the congruences modulo `18` and modulo `3323`. -/
lemma glue (P n c r : ℤ) (hn : n % 108 = 38) (h1 : P - n = 3323 * c) (h2 : P = 18 * r + 2) :
    ∃ k : ℤ, P - n = 59814 * k :=
  ⟨c / 18, by omega⟩

/-- The case `3323 ∤ n`. -/
lemma case_not_dvd (n : ℤ) (hn : n % 108 = 38) (hdiv : ¬ (3323 : ℤ) ∣ n) :
    ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  obtain ⟨m, c2, hc2⟩ := primroot n hdiv
  obtain ⟨a, b, hnorm, ha, hb, c1, hc1⟩ := pell_seq m
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℤ, a = 6 * a1 + 1 := ⟨a / 6, by omega⟩
  obtain ⟨b1, hb1⟩ : ∃ b1 : ℤ, b = 6 * b1 := ⟨b / 6, by omega⟩
  have h3323 : (a - 2 * b) ^ 3 + (163 * a + 7563 * b) ^ 3 + (-173 * a - 7309 * b) ^ 3
      + (89 * a + 2693 * b) ^ 3 - n
      = 3323 * (-43 * a ^ 3 + 2733 * a ^ 2 * b + 408195 * a * b ^ 2 - 27424759 * b ^ 3
        + 889 * c1 * ((a + 556 * b) ^ 2 + (a + 556 * b) * 3231 ^ m + (3231 ^ m) ^ 2) + c2) := by
    linear_combination
      (889 * ((a + 556 * b) ^ 2 + (a + 556 * b) * 3231 ^ m + (3231 ^ m) ^ 2)) * hc1 + hc2
  have h18 : (a - 2 * b) ^ 3 + (163 * a + 7563 * b) ^ 3 + (-173 * a - 7309 * b) ^ 3
      + (89 * a + 2693 * b) ^ 3
      = 18 * (-1704000 * a1 ^ 3 - 852000 * a1 ^ 2 + 126775332 * a1 ^ 2 * b1 - 142000 * a1
        + 42258444 * a1 * b1 + 26170772364 * a1 * b1 ^ 2 - 7889 + 3521537 * b1
        + 4361795394 * b1 ^ 2 + 740022053604 * b1 ^ 3) + 2 := by
    rw [ha1, hb1]
    ring
  obtain ⟨k, hk⟩ := glue _ n _ _ hn h3323 h18
  exact ⟨24 * k + 163 * a + 7563 * b, -(27 * k + 173 * a + 7309 * b),
    19 * k + 89 * a + 2693 * b, -(10 * k - a + 2 * b), by
      linear_combination (59814 * k) * hnorm - hk⟩

end Cubes38

theorem OMA.solution : OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1.H1 := by
  intro n hn
  by_cases hdiv : (3323 : ℤ) ∣ n
  · obtain ⟨q, rfl⟩ := hdiv
    obtain ⟨x, rfl⟩ : ∃ x : ℤ, q = 108 * x + 46 := ⟨q / 108, by omega⟩
    exact Cubes38.case_dvd x
  · exact Cubes38.case_not_dvd n hn hdiv
