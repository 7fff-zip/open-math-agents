import Mathlib

/-!
# OEIS A337648: odd primes p whose first multiple in A336957 is 2p

Source: https://oeis.org/A337648
Credit: Sudharsan Rajendiran

A336957 (the Enots Wolley sequence) is the lexicographically earliest infinite sequence of distinct
positive numbers such that, for `n > 2`, `a(n)` has a common factor with `a(n-1)` but not with
`a(n-2)`. A337648 lists the odd primes `p` such that the first term of A336957 divisible by `p` is
`2p`; A337649 lists the primes `p` such that the first term of `A336957(i)`, `i ≥ 3`, divisible by `p`
is `3p`. The entry (N. J. A. Sloane et al., Sep 2020) conjectures:
1. A337648 contains all primes `> 367`;
2. the set of odd primes is partitioned into A337648, A337649 and `{7}`.

Conventions: indexed from 1; a sequence is modelled as `f : ℕ → ℕ` whose value at `0` is ignored. A
common factor means `gcd > 1`. Lexicographically earliest infinite sequence is encoded literally: each
term is the least value such that the prefix so far extends to an infinite valid sequence (same
encoding as for A337645). `FirstMultiple p i0 v` says that some term of A336957 with index `≥ i0` is
divisible by `p`, and the first such term equals `v`. For odd `p` the first terms 1, 2 are not
divisible by `p`, so starting at index 1 or 3 is the same. Since A337648 and A337649 require first
multiples `2p` and `3p`, and `7` first divides A336957(5) = 35, the three sets are automatically
disjoint; the partition claim says every odd prime lies in one of them. The definitions reproduce the
listed data of A336957 and A337648 (checked numerically).
-/

namespace OMA.S_oeis_a337648

/-- `f` (on indices `n ≥ 1`) has distinct positive terms and, for `n > 2`, `f n` has a common
factor with `f (n - 1)` but not with `f (n - 2)`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧ Set.InjOn f {n | 1 ≤ n} ∧
    ∀ n, 2 < n → 1 < Nat.gcd (f n) (f (n - 1)) ∧ Nat.gcd (f n) (f (n - 2)) = 1

/-- The list `l`, read as `a(1), a(2), ...`, is the beginning of some valid infinite sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f (i + 1) = l.getD i 0

/-- `terms k = [A336957(1), ..., A336957(k)]`: each term is the least value keeping the prefix
extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A336957(n) for `n ≥ 1`. -/
noncomputable def A336957 (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Some term `A336957(i)` with `i ≥ i0` is divisible by `p`, and the first such term is `v`. -/
def FirstMultiple (p i0 v : ℕ) : Prop :=
  ∃ i, i0 ≤ i ∧ p ∣ A336957 i ∧ A336957 i = v ∧ ∀ j, i0 ≤ j → j < i → ¬ p ∣ A336957 j

/-- Membership in A337648: an odd prime `p` whose first multiple in A336957 is `2p`. -/
def InA337648 (p : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ FirstMultiple p 1 (2 * p)

/-- Membership in A337649: a prime `p` whose first multiple among `A336957(i)`, `i ≥ 3`, is `3p`. -/
def InA337649 (p : ℕ) : Prop := p.Prime ∧ FirstMultiple p 3 (3 * p)

theorem main :
    (∀ p : ℕ, p.Prime → 367 < p → InA337648 p) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → InA337648 p ∨ InA337649 p ∨ p = 7) := by
  sorry

end OMA.S_oeis_a337648
