import OMAStatements.S_oeis_a100351

/-!
Reduction oeis-a100351.R1 of A100351 (numbers n with n - 2^k semiprime for all 0 < k, 2^k < n;
conjectured finite).

Proved here:
* Even n > 8 never qualify: (n - 2)/2 and (n - 4)/2 would be consecutive primes.
* Odd n > 2^180 with n - 2^k divisible, for some 1 <= k <= 180, by one of the eleven numbers
  27, 45, 63, 117, 75, 105, 195, 273, 175, 325, 455 (each a product of three primes) never
  qualify, since a semiprime has exactly two prime factors.  The order of 2 modulo
  M = 27 * 25 * 7 * 13 divides 180, so this is a covering argument modulo M: it removes about
  81.6 percent of the odd residue classes mod 2M.

Left over: finiteness of the qualifying odd n in the remaining residue classes (11295 of the
61425 odd classes mod 2M), stated without reference to M as the absence of those divisors, split
by n mod 4 into H1 (n = 1) and H2 (n = 3).
-/

namespace OMA.R_oeis_a100351_R1

open OMA.S_oeis_a100351

/-- Terms `n = 1 (mod 4)` for which no `n - 2^k` with `1 <= k <= 180` is divisible by one of the
eleven listed products of three primes form a finite set. -/
def H1 : Prop :=
  {n : ℕ | (∀ k : ℕ, 0 < k → 2 ^ k < n → IsSemiprime (n - 2 ^ k)) ∧ n % 4 = 1 ∧
    ∀ k : ℕ, 0 < k → k ≤ 180 →
      ∀ d ∈ ({27, 45, 63, 117, 75, 105, 195, 273, 175, 325, 455} : Finset ℕ),
        ¬ d ∣ n - 2 ^ k}.Finite

/-- The same for terms `n = 3 (mod 4)`. -/
def H2 : Prop :=
  {n : ℕ | (∀ k : ℕ, 0 < k → 2 ^ k < n → IsSemiprime (n - 2 ^ k)) ∧ n % 4 = 3 ∧
    ∀ k : ℕ, 0 < k → k ≤ 180 →
      ∀ d ∈ ({27, 45, 63, 117, 75, 105, 195, 273, 175, 325, 455} : Finset ℕ),
        ¬ d ∣ n - 2 ^ k}.Finite

lemma omega_semi {m : ℕ} (h : IsSemiprime m) : ArithmeticFunction.cardFactors m = 2 := by
  obtain ⟨q, r, hq, hr, rfl⟩ := h
  rw [ArithmeticFunction.cardFactors_mul hq.ne_zero hr.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hq, ArithmeticFunction.cardFactors_apply_prime hr]

lemma omega_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    ArithmeticFunction.cardFactors (p * q * r) = 3 := by
  rw [ArithmeticFunction.cardFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq,
    ArithmeticFunction.cardFactors_apply_prime hr]

lemma not_semi_of_dvd {m d : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (h3 : 3 ≤ ArithmeticFunction.cardFactors d) : ¬ IsSemiprime m := by
  intro h
  obtain ⟨c, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hm
  have hc0 : c ≠ 0 := by rintro rfl; simp at hm
  have h2 := omega_semi h
  rw [ArithmeticFunction.cardFactors_mul hd0 hc0] at h2
  omega

lemma three_factors (d : ℕ)
    (hd : d ∈ ({27, 45, 63, 117, 75, 105, 195, 273, 175, 325, 455} : Finset ℕ)) :
    3 ≤ ArithmeticFunction.cardFactors d := by
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (27 : ℕ) = 3 * 3 * 3 by norm_num, omega_three p3 p3 p3]
  · rw [show (45 : ℕ) = 3 * 3 * 5 by norm_num, omega_three p3 p3 p5]
  · rw [show (63 : ℕ) = 3 * 3 * 7 by norm_num, omega_three p3 p3 p7]
  · rw [show (117 : ℕ) = 3 * 3 * 13 by norm_num, omega_three p3 p3 p13]
  · rw [show (75 : ℕ) = 3 * 5 * 5 by norm_num, omega_three p3 p5 p5]
  · rw [show (105 : ℕ) = 3 * 5 * 7 by norm_num, omega_three p3 p5 p7]
  · rw [show (195 : ℕ) = 3 * 5 * 13 by norm_num, omega_three p3 p5 p13]
  · rw [show (273 : ℕ) = 3 * 7 * 13 by norm_num, omega_three p3 p7 p13]
  · rw [show (175 : ℕ) = 5 * 5 * 7 by norm_num, omega_three p5 p5 p7]
  · rw [show (325 : ℕ) = 5 * 5 * 13 by norm_num, omega_three p5 p5 p13]
  · rw [show (455 : ℕ) = 5 * 7 * 13 by norm_num, omega_three p5 p7 p13]

lemma half_prime {m : ℕ} (h : IsSemiprime m) (h2 : 2 ∣ m) : (m / 2).Prime := by
  obtain ⟨q, r, hq, hr, rfl⟩ := h
  rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h | h
  · rw [← (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h, Nat.mul_div_cancel_left r two_pos]
    exact hr
  · rw [← (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 h, Nat.mul_div_cancel q two_pos]
    exact hq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100351.main := by
  intro h1 h2
  apply ((h1.union h2).union (Set.finite_le_nat (2 ^ 180))).subset
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  by_cases hbig : n ≤ 2 ^ 180
  · exact Or.inr hbig
  push_neg at hbig
  have hpow : ∀ k : ℕ, k ≤ 180 → 2 ^ k < n := fun k hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hk) hbig
  left
  have hodd' : n % 2 = 1 := by
    by_contra hodd
    have h16 := hpow 4 (by norm_num)
    have s1 := hn 1 (by norm_num) (hpow 1 (by norm_num))
    have s2 := hn 2 (by norm_num) (hpow 2 (by norm_num))
    norm_num at s1 s2 h16
    have p1 := half_prime s1 (Nat.dvd_of_mod_eq_zero (by omega))
    have p2 := half_prime s2 (Nat.dvd_of_mod_eq_zero (by omega))
    have key : (n - 2) / 2 = (n - 4) / 2 + 1 := by omega
    rcases Nat.even_or_odd ((n - 4) / 2) with he | ho
    · have := p2.even_iff.1 he
      omega
    · have he1 : Even ((n - 2) / 2) := by rw [key]; exact ho.add_one
      have := p1.even_iff.1 he1
      omega
  have hcov : ∀ k : ℕ, 0 < k → k ≤ 180 →
      ∀ d ∈ ({27, 45, 63, 117, 75, 105, 195, 273, 175, 325, 455} : Finset ℕ),
        ¬ d ∣ n - 2 ^ k := by
    intro k hk hk180 d hd hdvd
    have hlt := hpow k hk180
    exact not_semi_of_dvd (by omega) hdvd (three_factors d hd) (hn k hk hlt)
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with h | h
  · exact Or.inl ⟨hn, h, hcov⟩
  · exact Or.inr ⟨hn, h, hcov⟩

end OMA.R_oeis_a100351_R1
