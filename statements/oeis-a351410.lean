import Mathlib

/-!
# OEIS A351410: Numbers m such that the decimal representation of 8^m ends in m.

Source: https://oeis.org/A351410
Credit: @xor2k

Comment of A351410 (entry by Bernard Schott, Feb 10 2022):
  Conjecture: if k(n) is expomorphic relative to base b, then the next one in the sequence,
  k(n+1), consists of the last n+1 digits of b^k(n).
(The entry adds: This conjecture is true. See A133618. - David A. Corneth, Feb 10 2022; no
proof is given there, the formal proof is in the proof file.)

Following the Crux Mathematicorum definition quoted in the entry, a number `k` is an `n`-digit
expomorphic number relative to base `b` if `k` has (at most) `n` decimal digits, leading zeros
allowed, and `b^k` ends in the `n` digits of `k`, i.e. `k < 10^n` and `b^k ≡ k (mod 10^n)`.
The terms of A351410 are those of these numbers (b = 8) that have no leading zero; e.g. the
15-digit expomorphic number is 035416895225856, so it is not a term (as the entry comments).

Reading (same as the merged sibling statement oeis-a306570, there for b = 5): we state the
conjecture for the base of this entry, `b = 8`: for every `n ≥ 1` and every `n`-digit expomorphic
`k`, the number `8^k mod 10^(n+1)` is an `(n+1)`-digit expomorphic number. (There is no 1-digit
expomorphic number for b = 8, so n = 1 is vacuous; for some other bases, e.g. b = 13, n = 1,
k = 7, the claim fails, so it is not stated for general b.)

Numerical check (Python): the numbers m < 10^7 with 8^m ending in m are 56, 856, 5856, 25856,
225856, 5225856 (= the first 6 DATA terms); the n-digit expomorphic numbers for n = 1..5 are
none, 56, 856, 5856, 25856 (unique); iterating k -> 8^k mod 10^(n+1) from 56 and keeping the
values without leading zero reproduces all 21 DATA terms, each iterate being expomorphic.
-/

namespace OMA.S_oeis_a351410

/-- `k` is an `n`-digit expomorphic number relative to base `b` (leading zeros allowed):
`k < 10^n` and `b^k` ends in the last `n` digits `k`. -/
def IsExpomorphic (b n k : ℕ) : Prop :=
  k < 10 ^ n ∧ b ^ k % 10 ^ n = k

theorem main :
    ∀ n k : ℕ, 1 ≤ n → IsExpomorphic 8 n k → IsExpomorphic 8 (n + 1) (8 ^ k % 10 ^ (n + 1)) := by
  sorry

end OMA.S_oeis_a351410
