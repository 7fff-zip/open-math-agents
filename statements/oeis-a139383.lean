import Mathlib

/-!
# A139383: a(n) ~ exp(-1) * A261280(n)

Source: https://oeis.org/A139383

Credit: @max-otc

Claim: Kotesovec's conjecture a(n) ~ exp(-1) * A261280(n), where a = A139383 (offset 0) and A261280(n) is the number of chains of n successive refinements, starting from a set of size n.
Conventions: A139383 uses Kruchinin's recurrence T(n,1)=1, T(n,m)=sum_{i=1..n} S2(n,i) T(i,m-1), a(n)=T(n,n) for n ≥ 1, and a(0)=1. A261280(n) is the number of ways to apply 'partition each set into subsets' n times to {1..n}; it is computed by a block-containing-the-last-element recurrence, with a fuel parameter for termination.
Not stated here: the asymptotic a(n) ~ c n^(2n-5/6)/(2^(n-1) e^n) with c = 2.86539..., since c is only given numerically.
-/

namespace OMA.S_oeis_a139383

/-- Stirling numbers of the second kind. -/
def S2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * S2 n (k + 1) + S2 n k

/-- `Tl m n` is Kruchinin's T(n, m+1). -/
def Tl : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, n => ∑ i ∈ Finset.Icc 1 n, S2 n i * Tl m i

/-- A139383 with offset 0. -/
def a (n : ℕ) : ℕ := if n = 0 then 1 else Tl (n - 1) n

/-- Fuel version: sum over set partitions of an m-set of the product of `prev` of block sizes
(the block containing the last element has i+1 elements). -/
def PF (prev : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | _ + 1, 0 => 1
  | f + 1, m + 1 => ∑ i ∈ Finset.range (m + 1), Nat.choose m i * prev (i + 1) * PF prev f (m - i)

/-- `F k m`: number of chains of k successive refinements of an m-set. -/
def F : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | k + 1 => fun m => PF (F k) m m

/-- A261280 with offset 0. -/
def b (n : ℕ) : ℕ := F n n

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => Real.exp (-1) * (b n : ℝ)) := by
  sorry

end OMA.S_oeis_a139383
