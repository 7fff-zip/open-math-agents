import Mathlib

/-!
# OEIS A344020: Euclid-Mullin variant with sums of squares of subset products

Source: https://oeis.org/A344020

Credit: @max-otc

Claim (Wang–Alekseyev conjecture): for n > 1, a(n) = p, where p is the least prime with p ≡ 1 (mod 4)
such that a(2)*a(3)*...*a(n-1) is a nonzero square modulo p. This implies the stated bound a(n) ≥ p.
Conventions: offset 1, a(1)=2; a(n+1) is the minimum over all subsets S of {1..n} (the empty set included)
of the least prime factor of prod_{S} a(i)^2 + prod_{not S} a(i)^2. The claim covers n ≥ 2.
-/

namespace OMA.S_oeis_a344020

/-- Value for a subset `S` of the index set of the list `l`: least prime factor of
the sum of the squared product over `S` and the squared product over the complement. -/
def val (l : List ℕ) (S : Finset ℕ) : ℕ :=
  Nat.minFac ((∏ i ∈ S, (l.getD i 0) ^ 2) +
    (∏ i ∈ (Finset.range l.length) \ S, (l.getD i 0) ^ 2))

/-- Next term: minimum of `val` over all subsets of the indices of the list. -/
def next (l : List ℕ) : ℕ :=
  (Finset.powerset (Finset.range l.length)).fold min (val l ∅) (val l)

/-- The list of the first `k+1` terms. -/
def seqList : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => seqList k ++ [next (seqList k)]

/-- A344020 with offset 1. -/
def a (n : ℕ) : ℕ := (seqList (n - 1)).getD (n - 1) 0

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ q % 4 = 1 ∧
      IsSquare (((∏ i ∈ Finset.Icc 2 (n - 1), a i : ℕ) : ZMod q)) ∧
      (((∏ i ∈ Finset.Icc 2 (n - 1), a i : ℕ) : ZMod q)) ≠ 0} p ∧ a n = p := by
  sorry

end OMA.S_oeis_a344020
