import Mathlib

/-!
# Finite orbits of a binary-to-Zeckendorf bijection

Source: https://mathoverflow.net/questions/397234
Credit: @jarrettbranch

The bijection `φ` of the positive integers (OEIS A048680): write `n` in binary `d_N ⋯ d_0`, substitute
`1 → 10`, `0 → 0`, remove the final digit `0`, and read the resulting word `e_M ⋯ e_1` (whose `1`s are
isolated) as a Zeckendorf expansion `φ(n) = Σ e_i f_i` with `f_1 = 1, f_2 = 2, f_3 = 3, f_4 = 5, …`.
For example `φ(13) = 19`. The asker lists the finite orbits `(1), (2), (3,4),
(5,6,7,12,11,17,14,20,16,8), (9), (10)` and writes: *I suspect that this is the complete list of
finite orbits.*

Conventions:
* `f_i = Nat.fib (i + 1)`. Reading the word from its last letter, the letter at position `i`
  (from `0`) has weight `f_{i+1} = Nat.fib (i + 2)`.
* Since `φ` is a bijection, an orbit is finite iff it is periodic: `φ^[k] n = n` for some `k ≥ 1`.
* `main` states that the listed orbits are all the finite ones.
-/

namespace OMA.S_mo_397234

/-- The word obtained from the binary digits of `n` (most significant first). -/
def word (n : ℕ) : List ℕ :=
  ((Nat.digits 2 n).reverse.flatMap fun b => if b = 1 then [1, 0] else [0]).dropLast

/-- The bijection `φ`. -/
def φ (n : ℕ) : ℕ :=
  ((word n).reverse.zipIdx.map fun p => p.1 * Nat.fib (p.2 + 2)).sum

/-- The finite orbits of `φ` are exactly the six listed ones. -/
theorem main : {n : ℕ | 0 < n ∧ ∃ k, 0 < k ∧ φ^[k] n = n} =
    {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20} := by
  sorry

end OMA.S_mo_397234
