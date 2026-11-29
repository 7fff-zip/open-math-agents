import Mathlib

/-!
# OEIS A324385: distance from the n-th highly composite number to the largest prime ≤ it

Source: https://oeis.org/A324385
Credit: Sudharsan Rajendiran

A324385(n) = A002182(n) - A007917(A002182(n)) (offset 2), the distance from the `n`-th highly composite
number to the largest prime `≤` it. The entry (Antti Karttunen) remarks that, as in A141345, it is
conjectured that no composite numbers ever occur here. We state: for every highly composite number
`m ≥ 2`, the difference `m - p`, with `p` the largest prime `≤ m`, is 0, 1 or a prime.

Conventions: `m` is highly composite (A002182) if `m ≥ 1` and every `k` with `1 ≤ k < m` has fewer
divisors than `m`; the terms of A324385 are exactly these differences for highly composite `m ≥ 2`
(offset 2 skips A002182(1) = 1). The largest prime `≤ m` is `sSup {p | p.Prime ∧ p ≤ m}` (a bounded,
nonempty set for `m ≥ 2`). A difference that is not composite is one that is `≤ 1` or prime. Checked
numerically for the first 105 terms.
-/

namespace OMA.S_oeis_a324385

/-- `m` is a highly composite number (A002182). -/
def IsHCN (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → k < m → k.divisors.card < m.divisors.card

/-- A007917: the largest prime `≤ m` (for `m ≥ 2`). -/
noncomputable def prevPrime (m : ℕ) : ℕ := sSup {p : ℕ | p.Prime ∧ p ≤ m}

/-- No composite number occurs in A324385. -/
theorem main : ∀ m : ℕ, IsHCN m → 2 ≤ m → m - prevPrime m ≤ 1 ∨ (m - prevPrime m).Prime := by
  sorry

end OMA.S_oeis_a324385
