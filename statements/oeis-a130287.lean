import Mathlib

/-!
# OEIS A130287: difference of two descending dungeons

Source: https://oeis.org/A130287
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = A121296(n) - A121263(n)` (offset 10: `0, 0, 0, 0, 0, 3, 14, 35, 87, 293, 4878, …`). Writing
`N_b` for "`N` written in base 10, read in base `b`":
* A121263 (descending dungeon, nested upwards): `10, 10_11, 10_(11_12), 10_(11_(12_13)), …`, i.e.
  `A121263(n) = 10_(11_(⋯ ((n-1)_n)))`;
* A121296 (like A121295 but reading the subscripts from the top downwards):
  `A121296(n) = (⋯((n_(n-1))_(n-2))⋯)_10`, e.g. `A121296(13) = ((13_12)_11)_10 = 16`.
The entry states the conjecture: all terms are `≥ 0`, i.e. `A121296(n) ≥ A121263(n)`.

Conventions:
* `N_b` is `Nat.ofDigits b (Nat.digits 10 N)`; all bases involved are at least `10`, so every
  decimal digit is a valid digit.
* `A121263(n)`: start with `V = n` and, for `k = n-1, n-2, …, 10`, replace `V` by `k_V`.
  `A121296(n)`: start with `W = n` and, for `b = n-1, n-2, …, 10`, replace `W` by `W_b`.
* The indices are `n ≥ 10`.
-/

namespace OMA.S_oeis_a130287

/-- `N_b`: the decimal digits of `N` read in base `b`. -/
def readIn (b N : ℕ) : ℕ :=
  Nat.ofDigits b (Nat.digits 10 N)

/-- The numbers `n-1, n-2, …, 10` (empty for `n ≤ 10`). -/
def downFrom (n : ℕ) : List ℕ :=
  (List.range (n - 10)).map fun i => n - 1 - i

/-- A121263: `10_(11_(⋯ ((n-1)_n)))`. -/
def a121263 (n : ℕ) : ℕ :=
  (downFrom n).foldl (fun V k => readIn V k) n

/-- A121296: `(⋯((n_(n-1))_(n-2))⋯)_10`. -/
def a121296 (n : ℕ) : ℕ :=
  (downFrom n).foldl (fun W b => readIn b W) n

/-- The conjecture stated in the entry: `A121296(n) - A121263(n) ≥ 0` for every `n ≥ 10`. -/
theorem main : ∀ n : ℕ, 10 ≤ n → a121263 n ≤ a121296 n := by
  sorry

end OMA.S_oeis_a130287
