import Mathlib

/-!
# Digit counts in powers of 2 (OEIS A330024)

Source: https://oeis.org/A330024
Credit: @jarrettbranch

A330024 is built from the number of zeros in the decimal expansion of `2^n`. The comments state:
*Conjecture: For every sequence which can be named as "digit k appears m times in the decimal
expansion of 2^n", the sequences are finite for 0 <= k <= 9 and any given m >= 0.*

Conventions:
* The decimal expansion of `2^n` is `Nat.digits 10 (2^n)`; the number of times the digit `k` appears
  is `List.count k`.
* `main` states the conjecture: for each digit `k ≤ 9` and each `m`, only finitely many `n` have
  exactly `m` occurrences of `k` in `2^n`.
-/

namespace OMA.S_oeis_a330024

/-- The conjecture of A330024. -/
theorem main : ∀ k m : ℕ, k ≤ 9 → {n : ℕ | (Nat.digits 10 (2 ^ n)).count k = m}.Finite := by
  sorry

end OMA.S_oeis_a330024
