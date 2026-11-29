import Mathlib

/-!
# OEIS A362855: least novel multiple of the primes of a(n-2) not dividing a(n-1)

Source: https://oeis.org/A362855
Credit: Sudharsan Rajendiran

A362855 (offset 1): `a(n) = n` for `n ≤ 3`; for `n > 3`, `a(n)` is the least positive integer not
already in the sequence that is a multiple of `k`, the product of all distinct prime factors of
`a(n-2)` that do not divide `a(n-1)` (`k = 1` if there are none). The comments record three
conjectures:
(1) all primes appear eventually (Michael De Vlieger, May 2023);
(2) the sequence is a permutation of the natural numbers (Michael De Vlieger, Apr 2024);
(3) the smallest missing number is always either prime or a powerful number (Michael De Vlieger,
Apr 2024).
We state all three as a conjunction. For (2), natural numbers means positive integers (the
sequence only takes positive values). For (3), the smallest missing number after `n` terms is the
least positive integer different from `a(1), ..., a(n)`, and `m` is powerful when `p^2 ∣ m` for
every prime `p ∣ m`; we state it for every `n ≥ 1`.

Conventions: the first `N + 3` terms are built as a list `tab N`; `a n = (tab n).getD (n - 1) 0`.
-/

namespace OMA.S_oeis_a362855

/-- The product of the distinct prime factors of `x` that do not divide `y`. -/
def kOf (x y : ℕ) : ℕ := ((Nat.primeFactors x).filter fun p => ¬ p ∣ y).prod id

/-- The next term after the list `L` of earlier terms: the least novel positive multiple of
`kOf (second-to-last term) (last term)`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧
    kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ m}

/-- The first `N + 3` terms of the sequence. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | N + 1 => tab N ++ [next (tab N)]

/-- A362855(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

/-- `m` is powerful: every prime factor of `m` divides it at least twice. -/
def Powerful (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

theorem main :
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p) ∧
    ((∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ n : ℕ, 1 ≤ n →
      (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m}).Prime ∨
        Powerful (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m})) := by
  sorry

end OMA.S_oeis_a362855
