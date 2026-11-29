import Mathlib

/-!
# OEIS A107926: least k = p + q with p - q = 2n for the nearest symmetric prime pair

Source: https://oeis.org/A107926
Credit: Sudharsan Rajendiran

A107926(n) is the least number k such that there are primes p and q with p - q = 2n, p + q = k,
and p the least such prime >= k/2. By definition A107926 = 2 * A103147, where A103147(n) is the least
c such that c - n and c + n are both prime but c - m and c + m are not both prime for any
0 <= m < n. Robert G. Wilson v observed (Nov 03 2013) that, except for the index 1, a(i) is
divisible by 6 for every index i not divisible by 3, and a(i) is not divisible by 6 for every index
i divisible by 3. We state this observation.

The entry also asserts a(3n) > a(3n-2), a(3n-1), a(3n+1), a(3n+2) for all n > 0 apart from a few
exceptions; as printed this is false already at n = 3 (a(9) = 44 < a(7) = 108), so that claim is not
stated here.

Conventions: the offset is 0. We write k = 2c with center c = k/2, so p = c + n and q = c - n;
natural subtraction is harmless since c - m = 0 is not prime when m >= c. The least element is
taken with `sInf` (junk value 0 if no such c exists).
-/

namespace OMA.S_oeis_a107926

/-- A103147(n): the least c such that c - n and c + n are both prime, but c - m and c + m are not
both prime for any m < n. -/
noncomputable def center (n : ℕ) : ℕ :=
  sInf {c : ℕ | n ≤ c ∧ (c - n).Prime ∧ (c + n).Prime ∧
    ∀ m < n, ¬ ((c - m).Prime ∧ (c + m).Prime)}

/-- A107926(n) = 2 * A103147(n) = p + q for the primes p = c + n, q = c - n. -/
noncomputable def a (n : ℕ) : ℕ := 2 * center n

theorem main :
    ∀ i : ℕ, i ≠ 1 → (¬ 3 ∣ i → 6 ∣ a i) ∧ (3 ∣ i → ¬ 6 ∣ a i) := by
  sorry

end OMA.S_oeis_a107926
