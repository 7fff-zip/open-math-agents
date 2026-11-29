import Mathlib

/-!
# OEIS A377027: every positive integer occurs infinitely often

Source: https://oeis.org/A377027
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(1) = 1`. For `n > 1`: if `a(n-1)` is a novel term, `a(n) = a(a(n-1))`; if `a(n-1)` has been
seen `k > 1` times (including `a(n-1)` itself) and `k * a(n-1) < n`, then `a(n) = k * a(n-1)`;
otherwise `a(n) = 1` (`1, 1, 2, 1, 3, 2, 4, 1, 4, 8, 1, 5, 3, 6, …`).
The entry conjectures that the last clause (`a(n) = 1` because `k * a(n-1) ≥ n`) is used
infinitely many times, and consequently that every positive integer occurs infinitely many
times in the sequence. Both conjectures are stated here.

Conventions:
* The sequence is `a : ℕ → ℕ` with offset `1`; the value `a 0` is irrelevant and ignored.
* "`a(n-1)` seen `k` times (including `a(n-1)`)" means
  `k = #{i : 1 ≤ i ≤ n-1, a i = a (n-1)}`; `a(n-1)` is novel exactly when `k = 1`.
* The recursion is stated relationally. It determines `a` uniquely: a novel value can only be
  produced by the clause `a(n) = k * a(n-1)` with `k * a(n-1) < n` (the other two clauses give
  an earlier value or `1`), so in the novel case `a(n-1) < n` and `a(a(n-1))` is already defined.
-/

namespace OMA.S_oeis_a377027

/-- Number of `i` with `1 ≤ i ≤ N` and `a i = v`. -/
def count (a : ℕ → ℕ) (N v : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun i => a i = v).card

/-- `a` satisfies the defining recursion of A377027 (offset 1). -/
def IsA377027 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n →
      (count a (n - 1) (a (n - 1)) = 1 → a n = a (a (n - 1))) ∧
      (2 ≤ count a (n - 1) (a (n - 1)) → count a (n - 1) (a (n - 1)) * a (n - 1) < n →
        a n = count a (n - 1) (a (n - 1)) * a (n - 1)) ∧
      (2 ≤ count a (n - 1) (a (n - 1)) → n ≤ count a (n - 1) (a (n - 1)) * a (n - 1) →
        a n = 1)

/-- The two conjectures of the entry: the reset clause `a(n) = 1` (forced by
`k * a(n-1) ≥ n`) is used infinitely often, and every positive integer occurs infinitely
many times. -/
theorem main : ∀ a : ℕ → ℕ, IsA377027 a →
    {n : ℕ | 2 ≤ n ∧ 2 ≤ count a (n - 1) (a (n - 1)) ∧
        n ≤ count a (n - 1) (a (n - 1)) * a (n - 1)}.Infinite ∧
      ∀ m : ℕ, 1 ≤ m → {n : ℕ | 1 ≤ n ∧ a n = m}.Infinite := by
  sorry

end OMA.S_oeis_a377027
