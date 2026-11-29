import Mathlib

/-!
# OEIS A324037: Collatz conjecture for the modified reduced Collatz map

Source: https://oeis.org/A324037
Credit: @max-otc

Claim: a(n), the least number of iterations of fs from 1+2n to 1, is finite for every n (the Collatz conjecture).
It also equals the least number of iterations of the Vaillant-Delarue map f from n to 0.
Conventions: n starts at 0, and a(0) = 0. Both maps are written as explicit case formulas inferred from the data of A324036 and A324245.
Here f(n) is 3n/4 if n ≡ 0 mod 4, (n-2)/4 if n ≡ 2 mod 4, and (3n+1)/2 if n is odd.
fs(m) is (3m+1)/4 if m ≡ 1 mod 8, (m-1)/4 if m ≡ 5 mod 8, and (3m+1)/2 if m ≡ 3 mod 4. fs is only used on odd m.
Not stated here: the -1 convention for a(n) when 1 is never reached (the statement asserts finiteness instead).
-/

namespace OMA.S_oeis_a324037

/-- The Vaillant-Delarue map f on ℕ (A324245). -/
def f (n : ℕ) : ℕ :=
  if n % 2 = 1 then (3 * n + 1) / 2
  else if n % 4 = 0 then 3 * n / 4
  else (n - 2) / 4

/-- The modified reduced Collatz map fs on odd positive integers (A324036). -/
def fs (m : ℕ) : ℕ :=
  if m % 4 = 3 then (3 * m + 1) / 2
  else if m % 8 = 1 then (3 * m + 1) / 4
  else (m - 1) / 4

/-- The number of iterations of fs from 1+2n needed to reach 1, as the least such k. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | fs^[k] (1 + 2 * n) = 1}

/-- The least number of iterations of f from n needed to reach 0. -/
noncomputable def b (n : ℕ) : ℕ := sInf {k : ℕ | f^[k] n = 0}

theorem main : ∀ n : ℕ, (∃ k, fs^[k] (1 + 2 * n) = 1) ∧ (∃ k, f^[k] n = 0) ∧ a n = b n := by
  sorry

end OMA.S_oeis_a324037
