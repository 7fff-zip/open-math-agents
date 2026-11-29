import FormalConjectures.ErdosProblems.«382»

/-!
# Erdős Problem 382 (ii): split off the gaps up to 8

The question asks whether the gap `v - u` of a pair with `LargestPrimeRepeated u v` can be
arbitrarily large. A pair with gap `g` also witnesses every smaller `k`, so a single pair with
a large gap settles all smaller `k` at once.

A sieve for the largest prime factor up to `1.5 * 10^8` finds, for each gap, a first pair:
* gap 2: `[48, 50]` (largest prime 7, `49 = 7^2`), the example quoted in the module;
* gap 3: `[1680, 1683]` (41); gap 4: `[76725, 76729]` (277); gap 5: `[332925, 332930]` (577);
* gap 7: `[4541154, 4541161]` (2131); gap 6: `[7474752, 7474758]` (1367);
* gap 8: `[75047565, 75047573]`, around `8663^2 = 75047569`; every other integer of this
  interval has all its prime factors below 8663 (the largest is 7321).

So H1, the range `k ≤ 8`, is settled by the explicit pair `(75047565, 75047573)`, while H2,
`k ≥ 9`, is the open remainder (Cambie's heuristic suggests it is true).
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1

open Erdos382

/-- Gaps up to 8 are realised (by the pair `(75047565, 75047573)`). -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 8 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

/-- Every gap `k ≥ 9` is realised. -/
def H2 : Prop :=
  ∀ k : ℕ, 9 ≤ k → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

theorem main : H1 → H2 → type_of% @Erdos382.erdos_382.parts.ii := by
  intro h1 h2 k
  rcases Nat.lt_or_ge k 9 with hk | hk
  · exact h1 k (by omega)
  · exact h2 k hk

end OMA.R_Erdos382_erdos_382_parts_ii_R1
