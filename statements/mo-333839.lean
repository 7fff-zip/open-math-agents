import Mathlib

/-!
# A primality criterion for N = 4·3^n - 1

Source: https://mathoverflow.net/questions/333839
Credit: @jarrettbranch

The question asks for a proof or counterexample of a Lucas–Lehmer-type primality criterion. Its
final ("correct") formulation: *Let N = 4·3^n - 1 where n ≥ 0. Let S_i = S_{i-1}^3 - 3S_{i-1} with
S_0 = 6. If S_{n-1} ≡ ±2·3^{(n+1)/2} (mod N) then N is prime if and only if S_n ≡ 0 (mod N).*

Conventions:
* `S` is computed in `ℤ`. Since the hypothesis involves `S_{n-1}`, `n ≥ 1`. The exponent
  `(n+1)/2` is natural-number division, as written.
* `main` states the criterion as posed.
-/

namespace OMA.S_mo_333839

/-- `S_0 = 6`, `S_i = S_{i-1}^3 - 3 S_{i-1}`. -/
def S : ℕ → ℤ
  | 0 => 6
  | i + 1 => S i ^ 3 - 3 * S i

/-- The criterion of mo-333839. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (S (n - 1) ≡ 2 * 3 ^ ((n + 1) / 2) [ZMOD 4 * 3 ^ n - 1] ∨
      S (n - 1) ≡ -(2 * 3 ^ ((n + 1) / 2)) [ZMOD 4 * 3 ^ n - 1]) →
    ((4 * 3 ^ n - 1 : ℕ).Prime ↔ (4 * 3 ^ n - 1 : ℤ) ∣ S n) := by
  sorry

end OMA.S_mo_333839
