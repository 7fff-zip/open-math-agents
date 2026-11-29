import Mathlib

/-!
# OEIS A269363: lexicographically first injection from a(1) = 3 with fibbinary products

Source: https://oeis.org/A269363
Credit: Sudharsan Rajendiran

A269363 (offset 1) is the lexicographically first injection of natural numbers beginning with
`a(1) = 3` such that `a(n) a(n+1)` is a fibbinary number (A003714: no two adjacent 1's in its
binary representation) for all `n >= 1`. The entry conjectures that the sequence is a permutation
of A091067, the numbers whose odd part is of the form `4k+3`. Since the sequence is injective by
construction, we state that its set of values equals `{m ≥ 1 | oddPart(m) % 4 = 3}`.

Conventions: `IsFibbinary x` says no two consecutive binary digits of `x` are both 1
(`Nat.testBit`). The sequence is built greedily: `a(n+1)` is the least positive integer not used
before such that `a(n) a(n+1)` is fibbinary. This is the lexicographically first injection,
since every positive integer has infinitely many fibbinary multiples (so every prefix extends).
`terms k` lists `a(k+1), ..., a(1)` (newest first). The odd part of `m ≥ 1` is
`m / 2^(v_2(m))`, with `v_2(m) = m.factorization 2`.
-/

namespace OMA.S_oeis_a269363

/-- `x` is fibbinary: no two adjacent 1's in its binary representation. -/
def IsFibbinary (x : ℕ) : Prop := ∀ i : ℕ, ¬ (x.testBit i = true ∧ x.testBit (i + 1) = true)

/-- The next term after the list `l` (newest first): the least unused positive `k` with
`head * k` fibbinary. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ IsFibbinary (l.headD 0 * k)}

/-- `terms k = [a(k+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3]
  | k + 1 => next (terms k) :: terms k

/-- A269363(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- The odd part of `m`. -/
def oddPart (m : ℕ) : ℕ := m / 2 ^ (m.factorization 2)

theorem main :
    {m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a n = m} = {m : ℕ | 1 ≤ m ∧ oddPart m % 4 = 3} := by
  sorry

end OMA.S_oeis_a269363
