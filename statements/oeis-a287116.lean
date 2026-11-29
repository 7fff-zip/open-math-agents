import Mathlib

/-!
# A287116: Nonsquare integers that cannot be represented in the form 4M - d

Source: https://oeis.org/A287116
Credit: @trnorga

OEIS A287116 (offset 1) is 288, 336, 4545. The entry records `There are no other terms below
2*10^9` and `If there are no more terms, the Erdos-Straus conjecture would follow`; the conjecture
stated here is that these three are the only terms.

Definition, read literally from the OEIS name: a positive integer `n` is representable when
`n = 4 * M - d` for some positive integers `a, b, M, d` with `a * b ∣ M` and `d ∣ a + b`. The
equation is written `n + d = 4 * M` because subtraction on `ℕ` truncates and would silently accept
witnesses with `d > 4 * M`.

Transcription check (out of band, not part of this file): a brute-force search over all
`a, b, M, d` for `n < 15000` -- finite, since `a * b ∣ M` and `d ∣ a + b` give
`d ≤ a + b ≤ a * b + 1 ≤ M + 1`, hence `3 * d ≤ n + 4` -- returns exactly 288, 336 and 4545 as the
nonsquare positive integers that are not representable, matching the three listed terms.

The related observation in the entry, that this sequence together with the squares and `E(4)`
partitions the nonnegative integers, and the link to the Erdos-Straus conjecture (A073101), are
recorded here but not stated.
-/

namespace OMA.S_oeis_a287116

/-- `Rep n`: `n` is of the form `4 * M - d`, where `a * b ∣ M` and `d ∣ a + b`, for some positive
integers `a`, `b`, `M`, `d` (OEIS A287116). Stated as `n + d = 4 * M` to avoid truncated
subtraction on `ℕ`. -/
def Rep (n : ℕ) : Prop :=
  ∃ a b M d : ℕ, 0 < a ∧ 0 < b ∧ 0 < M ∧ 0 < d ∧ n + d = 4 * M ∧ a * b ∣ M ∧ d ∣ a + b

/-- The nonzero nonsquare integers that are not of the form `4 * M - d` with `(a * b) ∣ M` and
`d ∣ (a + b)` are exactly 288, 336 and 4545; that is, OEIS A287116 has no further terms, which
would imply the Erdos-Straus conjecture. -/
theorem main :
    ({n : ℕ | 0 < n ∧ ¬ IsSquare n ∧ ¬ Rep n} : Set ℕ) = ↑({288, 336, 4545} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a287116
