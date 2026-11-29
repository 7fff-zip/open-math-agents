import Mathlib

/-!
# OEIS A331272: the Collatz-like triangle of the `m = 5` map

Source: https://oeis.org/A331272 (OEIS Foundation, CC BY-SA 4.0).

A330073 studies the map `C(n,5)` on positive integers,

  `C(n,5) = n/5` if `5 ∣ n`, and `C(n,5) = 5 * (n/5 + n + 1)` otherwise,

and tabulates its iterates: `T n 0 = n`, `T n (k+1) = C(T n k, 5)`.  Row `n` of the
irregular triangle A331272 lists exactly the numbers `m` with `T m n = 1`; the entry
states (comment, quoted verbatim) that `The conjecture in A330073 claims that every
positive integer appears in this triangle`, and A330073 in turn states
`For any initial value n >= 1, there is a number k such that f^k(n) = 1`.

Both formulations say the same thing: every `m ≥ 1` reaches `1` after finitely many
iterations of `C(-,5)`.  This is the `m = 5` case of the generalized Collatz problem of
Bruschi, *A generalization of the Collatz problem and conjecture*, arXiv:0810.5169, and
it is open.  It is checked by hand below the claim only for `m ≤ 300000` (all of them
reach `1`, in at most 667 steps), which is why the statement stays a conjecture.

Credit: @trnorga
-/

namespace OMA.S_oeis_a331272

/-- The `m = 5` case of the map `C(n,m)` of A330073: `n / 5` if `5 ∣ n`, else
`5 * (n / 5 + n + 1)`. -/
def f (n : ℕ) : ℕ :=
  if 5 ∣ n then n / 5 else 5 * (n / 5 + n + 1)

/-- The `k`-th iterate `T n k` of A330073: `T n 0 = n` and `T n (k+1) = f (T n k)`. -/
def T (n k : ℕ) : ℕ := f^[k] n

/-- Every positive integer `m` occurs in the triangle A331272: `m` lies in row `n`
exactly when `T m n = 1`, so the conjecture of A330073 is that some row contains `m`. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, T m n = 1 := by
  sorry

end OMA.S_oeis_a331272
