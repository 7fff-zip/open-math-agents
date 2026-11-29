import Mathlib

/-!
# OEIS A398130: the conjectured unique infinite branch of the tree of primes of the form 6k+1

Source: https://oeis.org/A398130
Credit: Sudharsan Rajendiran

Every prime `n > 3` is (conjecturally, by a strong form of Goldbach's conjecture) the middle term of
primes `p < n < q` with `n = p + d = q - d`. Choosing `d > 0` minimal and setting `parent(n) = p`
gives a rooted tree on the primes `≥ 3` with root 3; it consists of two subtrees, the primes of the
form `6k-1` and those of the form `6k+1`, and each subtree is conjectured to have only one
infinite branch. A398130 lists the primes of the infinite branch of the subtree of primes of the form
6k+1. We state the conjecture for this subtree: there is exactly one infinite branch starting at
the root 3 whose first prime is of the form 6k+1, and it begins with the data terms
7, 19, 43, 61, ..., 421.

Conventions: `parent n = n - d` with `d` the least `d` with `0 < d < n` and `n - d`, `n + d` both
prime (`sInf`; the junk value `n` when no such `d` exists is excluded by requiring the branch to
increase). An infinite branch is `b : ℕ → ℕ` with `b 0 = 3`, every `b (i+1)` prime,
`b i < b (i+1)` and `parent (b (i+1)) = b i`; it lies in this subtree when `b 1 % 6 = 1` (all later
terms are then also `≡ 1 (mod 6)`). The sequence is `b 1, b 2, ...` (offset 1).
-/

namespace OMA.S_oeis_a398130

/-- The parent of a prime `n > 3`: `n - d` for the least `d > 0` with `n - d`, `n + d` prime. -/
noncomputable def parent (n : ℕ) : ℕ :=
  n - sInf {d : ℕ | 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime}

/-- `b` is an infinite branch from the root 3 into the subtree of primes `≡ 1 (mod 6)`. -/
def IsBranch (b : ℕ → ℕ) : Prop :=
  b 0 = 3 ∧ b 1 % 6 = 1 ∧ ∀ i : ℕ, (b (i + 1)).Prime ∧ b i < b (i + 1) ∧ parent (b (i + 1)) = b i

/-- The listed data terms of A398130. -/
def data : List ℕ := [7, 19, 43, 61, 67, 97, 103, 127, 163, 181, 229, 283, 307, 337, 367, 373, 397, 409, 421]

/-- Conjecture: the subtree of primes of the form 6k+1 has exactly one infinite branch, and its
primes begin with the data of A398130. -/
theorem main : ∃ b : ℕ → ℕ, IsBranch b ∧ (∀ c : ℕ → ℕ, IsBranch c → c = b) ∧
    ∀ i : ℕ, i < data.length → b (i + 1) = data.getD i 0 := by
  sorry

end OMA.S_oeis_a398130
