import Mathlib

/-!
# OEIS A164901: no two consecutive primes are missing (except 3, 5)

Source: https://oeis.org/A164901
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(1) = 1`, `a(2) = 2`; for `n ≥ 3`, `a(n)` is the smallest integer `> a(n-1)` that is coprime
to every sum of two distinct earlier terms (`1, 2, 4, 7, 13, 19, 29, 37, 43, 53, …`).
Conjecture (R. L. Shepherd): no two consecutive primes are absent from this sequence other
than `3` and `5`. (Equivalently: if `p < q < r` are consecutive primes and `q > 5` is not a
term, then `p` and `r` are terms.)

Conventions:
* The sequence is `a : ℕ → ℕ` with offset `1`; the value `a 0` is irrelevant and ignored.
* "Two distinct earlier terms" of `a(n)` means `a i, a j` with `1 ≤ i < j < n` (the sequence
  is strictly increasing, so distinct indices give distinct terms).
* The recursion is stated relationally: `a n` is the least `m > a (n-1)` coprime to all such
  sums. Such an `m` always exists (a large prime works), so the sequence is uniquely determined.
* Consecutive primes are `Nat.nth Nat.Prime k` and `Nat.nth Nat.Prime (k+1)`
  (`Nat.nth Nat.Prime 0 = 2`).
-/

namespace OMA.S_oeis_a164901

/-- `a` satisfies the defining recursion of A164901 (offset 1). -/
def IsA164901 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧
    ∀ n : ℕ, 3 ≤ n →
      IsLeast {m : ℕ | a (n - 1) < m ∧
          ∀ i j : ℕ, 1 ≤ i → i < j → j < n → Nat.Coprime m (a i + a j)} (a n)

/-- `x` occurs in the sequence. -/
def IsTerm (a : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ a n = x

/-- If two consecutive primes are both absent from A164901, they are `3` and `5`. -/
theorem main : ∀ a : ℕ → ℕ, IsA164901 a → ∀ k : ℕ,
    ¬ IsTerm a (Nat.nth Nat.Prime k) → ¬ IsTerm a (Nat.nth Nat.Prime (k + 1)) →
      Nat.nth Nat.Prime k = 3 ∧ Nat.nth Nat.Prime (k + 1) = 5 := by
  sorry

end OMA.S_oeis_a164901
