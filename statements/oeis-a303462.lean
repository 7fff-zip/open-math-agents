import Mathlib

/-!
# OEIS A303462: digit succession unchanged when every second digit is erased

Source: https://oeis.org/A303462
Credit: Sudharsan Rajendiran

A303462 is the lexicographically earliest sequence of distinct positive terms such that the
succession of digits (of all terms written in base 10, concatenated) stays the same if every second
digit is erased. The sequence starts with `a(1) = 1` and is always extended with the smallest
positive integer not used so far that does not lead to a contradiction. The entry conjectures that the
sequence is a permutation of the integers `> 0`; we state that conjecture.

Conventions: for a digit string `D = d_0 d_1 d_2 ...` (0-indexed), keeping the digits at positions
`0, 2, 4, ...` gives the same string exactly when `d_(2i) = d_i` for every `i`; for a finite prefix
we require this whenever `2i` is a position of the prefix. A sequence `f : ℕ → ℕ` (with `f i` playing
the role of `a(i+1)`) is valid if it is injective, positive, and every finite prefix of its digit
string satisfies this condition. Lexicographically earliest is encoded literally: a finite list is
extendable if some valid sequence begins with it, and each term is the least value keeping the
prefix extendable. The permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a303462

/-- The concatenated base-10 digits (most significant first) of `f 0, ..., f (N-1)`. -/
def digitStr (f : ℕ → ℕ) (N : ℕ) : List ℕ :=
  ((List.range N).map fun i => (Nat.digits 10 (f i)).reverse).flatten

/-- Erasing every second digit of `D` (positions `1, 3, 5, ...`) leaves an initial part of `D`
itself: `d_(2i) = d_i` whenever `2i` is a position of `D`. -/
def SelfSimilar (D : List ℕ) : Prop :=
  ∀ i, 2 * i < D.length → D.getD (2 * i) 0 = D.getD i 0

/-- `f` has distinct positive terms and the digit condition holds for all prefixes. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ (∀ i, 0 < f i) ∧ ∀ N, SelfSimilar (digitStr f N)

/-- The list `l` (read as `a(1), a(2), ...`) is the beginning of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f i = l.getD i 0

/-- `terms k = [a(1), ..., a(k)]`: each term is the least value keeping the prefix extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A303462(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a303462
