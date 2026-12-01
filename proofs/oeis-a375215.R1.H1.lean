import OMAReductions.R_oeis_a375215_R1
import Mathlib

/-!
# oeis-a375215.R1.H1: prime values of p1^n + p2^n force n to be a power of two

Write n = 2^k * m with m odd. If m ≥ 3, put x = p1^(2^k) and y = p2^(2^k).
Then p1^n + p2^n = x^m + y^m is divisible by x + y, and 1 < x + y < x^m + y^m
because x, y ≥ 2. So p1^n + p2^n is not prime, a contradiction. Hence m = 1.
-/

namespace OMA.Proof_oeis_a375215_R1_H1

/-- For an odd exponent m ≥ 3 and bases at least 2, the sum of m-th powers is composite. -/
theorem not_prime_pow_add_pow {x y m : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hm : Odd m)
    (hm3 : 3 ≤ m) : ¬ (x ^ m + y ^ m).Prime := by
  intro hp
  have hdvd : x + y ∣ x ^ m + y ^ m := hm.nat_add_dvd_pow_add_pow x y
  have hx1 : x < x ^ m := by
    calc x = x ^ 1 := (pow_one x).symm
      _ < x ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  have hy1 : y < y ^ m := by
    calc y = y ^ 1 := (pow_one y).symm
      _ < y ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · omega
  · omega

end OMA.Proof_oeis_a375215_R1_H1

open OMA.Proof_oeis_a375215_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a375215_R1.H1 := by
  intro n hn hsol
  obtain ⟨⟨p, q, r⟩, hp, hq, hr, heq⟩ := hsol
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  refine ⟨k, ?_⟩
  by_contra hne
  have hm1 : m ≠ 1 := by
    intro h
    exact hne (by rw [h, mul_one])
  have hm3 : 3 ≤ m := by
    obtain ⟨j, hj⟩ := hm
    omega
  have hx : 2 ≤ p ^ 2 ^ k :=
    le_trans hp.two_le (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) p)
  have hy : 2 ≤ q ^ 2 ^ k :=
    le_trans hq.two_le (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) q)
  apply not_prime_pow_add_pow hx hy hm hm3
  rw [← pow_mul, ← pow_mul]
  simp only at heq
  rw [heq]
  exact hr
