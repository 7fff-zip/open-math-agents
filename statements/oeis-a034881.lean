import Mathlib

/-!
# A034881: greedy sequence with pairwise a(i)*a(j) + 1 prime

Source: https://oeis.org/A034881
Credit: @gaudinfrederic

Definition (OEIS): `a(1) = 1`; for `n > 1`, `a(n)` is the smallest
integer `> a(n-1)` such that `a(n) * a(i) + 1` is prime for all
`1 ≤ i ≤ n-1`.

Conjecture (verbatim in the entry, Charles R. Greathouse IV): "a(n)
exists for every n if Dickson's conjecture is true." `main` states the
conjectured conclusion: `a(n)` exists for every `n`.

## Encoding

* The sequence is 0-indexed here: `a 0 = 1` and `a (n+1)` is the
  smallest `m > a n` with `m * a i + 1` prime for all `i ≤ n`. Since
  each term depends on all previous ones, the definition uses
  `Nat.strongRec`; the `sInf` makes it total even where the set is
  empty (`sInf ∅ = 0`), but `main` asserts the nonemptiness directly,
  so no junk value is ever used by the conjecture.
* `main`: for every `n` there is an `m > a n` with all pairwise
  values `m * a i + 1`, `i ≤ n`, prime; i.e. the next term of the
  greedy sequence always exists.
-/

namespace OMA.S_oeis_a034881

/-- The greedy sequence: `a 0 = 1` and `a (k+1)` is the least `m > a k`
making all `m * a i + 1`, `i ≤ k`, prime (`0` if no such `m` exists). -/
noncomputable def a : ℕ → ℕ :=
  fun n => Nat.strongRec (fun n ih =>
    match n with
    | 0 => 1
    | k + 1 =>
      sInf {m : ℕ | ih k (Nat.lt_succ_self k) < m ∧
        ∀ i : ℕ, (h : i < k + 1) → Nat.Prime (m * ih i h + 1)}) n

/-- The conjecture in A034881: every step of the greedy sequence
exists. -/
theorem main : ∀ n : ℕ, ∃ m : ℕ, a n < m ∧
    ∀ i : ℕ, (h : i < n + 1) → Nat.Prime (m * a i + 1) := by
  sorry

end OMA.S_oeis_a034881
