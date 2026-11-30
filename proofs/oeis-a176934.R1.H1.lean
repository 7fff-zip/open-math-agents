import OMAReductions.R_oeis_a176934_R1
import Mathlib

/-!
For each exponent `3 ≤ a ≤ 22` we exhibit an explicit proper divisor `q` of
`7 ^ (2 ^ a) + 10 ^ (2 ^ a)` (known factors of these generalized Fermat numbers, as listed in
FactorDB). Each divisibility is checked by the kernel through `a` modular squarings, so the
huge numbers themselves are never evaluated.
-/

namespace OMA.P_oeis_a176934_R1_H1

/-- `sq q n x = x ^ (2 ^ n) % q`, computed by `n` modular squarings. -/
def sq (q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % q
  | n + 1, x => sq q n (x * x % q)

theorem sq_eq (q : ℕ) : ∀ n x : ℕ, sq q n x = x ^ (2 ^ n) % q
  | 0, x => by simp [sq]
  | n + 1, x => by
    rw [sq, sq_eq q n, ← Nat.pow_mod, ← pow_two, ← pow_mul, ← pow_succ']

theorem dvd_of_check (q a : ℕ) (h : (sq q a 7 + sq q a 10) % q = 0) :
    q ∣ 7 ^ (2 ^ a) + 10 ^ (2 ^ a) := by
  rw [sq_eq, sq_eq, ← Nat.add_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

theorem not_prime_of_check (q a : ℕ) (h : (sq q a 7 + sq q a 10) % q = 0) (h2 : 2 ≤ q)
    (hlt : q < 7 ^ (2 ^ a)) : ¬ (7 ^ (2 ^ a) + 10 ^ (2 ^ a)).Prime := by
  refine Nat.not_prime_of_dvd_of_lt (dvd_of_check q a h) h2 ?_
  have : 0 < 10 ^ (2 ^ a) := by positivity
  omega

/-- For `7 ≤ a`, `7 ^ (2 ^ a) ≥ 7 ^ 128`, which exceeds every factor used below. -/
theorem big (q a : ℕ) (ha : 7 ≤ a) (hq : q < 7 ^ 128) : q < 7 ^ (2 ^ a) := by
  have h1 : 128 ≤ 2 ^ a := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  exact lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) h1)

end OMA.P_oeis_a176934_R1_H1

open OMA.P_oeis_a176934_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a176934_R1.H1 := by
  intro a ha3 ha22
  interval_cases a
  · exact not_prime_of_check 353 3 (by decide +kernel) (by norm_num) (by norm_num)
  · exact not_prime_of_check 7297 4 (by decide +kernel) (by norm_num) (by norm_num)
  · exact not_prime_of_check 193 5 (by decide +kernel) (by norm_num) (by norm_num)
  · exact not_prime_of_check 257 6 (by decide +kernel) (by norm_num) (by norm_num)
  · exact not_prime_of_check 721921 7 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 16509953 8 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 414721 9 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 1057093826561 10 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 40961 11 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 153839173633 12 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 65537 13 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 119603201 14 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 12414656755413027457488191489 15 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 7936925573892515330756507467777 16 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 7358575280129 17 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 70254593 18 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 7340033 19 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 81788929 20 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 3451912193 21 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
  · exact not_prime_of_check 88852135937 22 (by decide +kernel) (by norm_num)
      (big _ _ (by norm_num) (by norm_num))
