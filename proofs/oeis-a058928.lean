import OMAStatements.S_oeis_a058928
import Mathlib

/-!
Proof of the (entry-confirmed) conjecture on OEIS A058928.
The coefficient formula follows from (2n+1)! = (2n+1) (2n-1)!! 2^n n!.
For the denominator, the coefficient is mkRat p q with p = (2n+1)^(n-1), q = n! 2^n, whose
denominator is q / gcd(p, q). Since p is odd, gcd(p, q) = gcd(p, n!), and the largest divisor of
n! dividing p is exactly gcd(p, n!).
-/

namespace OMA.A058928Proof

open OMA.S_oeis_a058928

theorem fact_two_mul (n : ℕ) :
    ((Nat.factorial (2 * n + 1) : ℕ) : ℚ) =
      (2 * n + 1 : ℚ) * (Nat.doubleFactorial (2 * n - 1) : ℚ) * 2 ^ n * (Nat.factorial n : ℚ) := by
  rcases n with _ | m
  · simp
  · have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h2 : Nat.factorial (2 * (m + 1)) = Nat.doubleFactorial (2 * (m + 1)) *
        Nat.doubleFactorial (2 * m + 1) := by
      have := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at this
      exact this
    rw [h1, Nat.factorial_succ, h2, Nat.doubleFactorial_two_mul]
    push_cast
    ring

theorem coeff_eq (n : ℕ) :
    coeffS n = ((2 * n + 1 : ℚ) ^ ((n : ℤ) - 1)) / ((Nat.factorial n : ℚ) * 2 ^ n) := by
  unfold coeffS A034940
  rw [fact_two_mul]
  have hb : (2 * n + 1 : ℚ) ≠ 0 := by positivity
  have hd : (Nat.doubleFactorial (2 * n - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hf : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [zpow_sub₀ hb, zpow_natCast, zpow_one]
  push_cast
  field_simp

theorem coeff_eq_nat (n : ℕ) :
    coeffS n = ((A052750 n : ℕ) : ℚ) / ((Nat.factorial n * 2 ^ n : ℕ) : ℚ) := by
  rw [coeff_eq]
  unfold A052750
  rcases n with _ | m
  · simp
  · congr 1
    · push_cast
      rw [show ((m : ℤ) + 1 - 1) = (m : ℤ) by ring, zpow_natCast]
    · push_cast; ring

theorem coeff_eq_A000165 (n : ℕ) :
    coeffS n = (A052750 n : ℚ) / (A000165 n : ℚ) := by
  rw [coeff_eq_nat, A000165, Nat.mul_comm]

theorem odd_coprime (n : ℕ) : Nat.Coprime (2 ^ n) (A052750 n) := by
  unfold A052750
  apply Nat.Coprime.pow
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)

theorem d_eq (n : ℕ) : d n = Nat.gcd (A052750 n) (Nat.factorial n) := by
  unfold d
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    simp only [Finset.mem_filter, Nat.mem_divisors] at hk
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos n))
      (Nat.dvd_gcd hk.2 hk.1.1)
  · apply Finset.le_sup (f := id)
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right _ _, (Nat.factorial_pos n).ne'⟩, Nat.gcd_dvd_left _ _⟩

theorem gcd_eq (n : ℕ) :
    Nat.gcd (Nat.factorial n * 2 ^ n) (A052750 n) = Nat.gcd (A052750 n) (Nat.factorial n) := by
  rw [Nat.Coprime.gcd_mul_right_cancel _ (odd_coprime n), Nat.gcd_comm]

theorem a_eq (n : ℕ) : (a n : ℚ) = (A000165 n : ℚ) / (d n : ℚ) := by
  have hq : Nat.factorial n * 2 ^ n ≠ 0 := by positivity
  have h : coeffS n = mkRat (A052750 n : ℤ) (Nat.factorial n * 2 ^ n) := by
    rw [coeff_eq_nat, Rat.mkRat_eq_div]; push_cast; rfl
  unfold a
  rw [h, Rat.den_mkRat, if_neg hq, Int.natAbs_natCast, gcd_eq, d_eq,
    Nat.cast_div (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right _ _))
      (by exact_mod_cast (Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos n)).ne'),
    A000165, Nat.mul_comm]

end OMA.A058928Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a058928.main :=
  fun n => ⟨OMA.A058928Proof.coeff_eq n, OMA.A058928Proof.coeff_eq_A000165 n,
    OMA.A058928Proof.a_eq n⟩
