import Mathlib

/-!
# MO 489584: a sumset characterization of the powers of two

Source: https://mathoverflow.net/questions/489584
Credit: Sudharsan Rajendiran

Let `S` be a set of positive integers with elements `a_1 < a_2 < ...`. A simplest sum
representation (SSR) of `n ≥ 1` is a representation of `n` as a sum of elements of `S`
(repetition allowed) with the minimum number of summands. Suppose
(1) `a_{k+1} ≤ 2 a_k` for all `k ≥ 1`;
(2) the gaps `a_{k+1} - a_k` are unbounded;
(3) every positive integer has an SSR, and it is unique up to permutation.
The question asks whether then necessarily `S = {1, 2, 4, 8, ...}`; we state that it is.

Conventions: `S : Set ℕ` with all elements positive; a representation of `n` is a multiset of
elements of `S` with sum `n` (so representations up to permutation are multisets).
(1) is stated as: every `a ∈ S` has some `b ∈ S` with `a < b ≤ 2a` (equivalent to the bound on the
next element; it also makes `S` infinite). (2) is stated as: for every `D` there is `a ∈ S` such
that every larger element of `S` exceeds `a + D`. The conclusion is `S = {2^k | k ∈ ℕ}`.
-/

namespace OMA.S_mo_489584

/-- `M` is a representation of `n` as a sum of elements of `S`. -/
def IsRep (S : Set ℕ) (n : ℕ) (M : Multiset ℕ) : Prop :=
  (∀ x ∈ M, x ∈ S) ∧ M.sum = n

/-- Every positive integer has an SSR, unique up to permutation. -/
def UniqueSSR (S : Set ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ M : Multiset ℕ, IsRep S n M ∧
    (∀ M' : Multiset ℕ, IsRep S n M' → Multiset.card M ≤ Multiset.card M') ∧
    (∀ M' : Multiset ℕ, IsRep S n M' → Multiset.card M' = Multiset.card M → M' = M)

theorem main :
    ∀ S : Set ℕ, (∀ a ∈ S, 0 < a) →
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) →
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c) →
      UniqueSSR S →
      S = Set.range (fun k : ℕ => 2 ^ k) := by
  sorry

end OMA.S_mo_489584
