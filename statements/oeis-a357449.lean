import Mathlib

/-!
# A binary-string avoiding permutation using the largest term (OEIS A357449)

Source: https://oeis.org/A357449
Credit: @jarrettbranch

A357449: *a(0) = 0; for n > 0, a(n) is the smallest positive number not occurring earlier such that
the binary string of a(n) plus the largest previous term does not appear in the binary string
concatenation of a(0)..a(n-1).* It begins `0, 1, 2, 3, 4, 5, 10, 6, 7, 9, 14, …`. The comments:
*The sequence is conjectured to be a permutation of the positive integers.*

Conventions:
* The binary string of `x` is its big-endian list of bits, with `0 ↦ [0]`. "Appears in" is
  `List.IsInfix` (a contiguous substring). The largest previous term is `l.foldr max 0`.
* `pre n` is the list of the first `n` terms `a(0), …, a(n-1)`; `next l` is the next term after
  `l`, taken as `sInf` of the admissible numbers (so it is `0` if there were none, which `main`
  excludes). `a n = next (pre n)`, so `a 0 = 0` as in OEIS.
* Permutation of the positive integers: the terms `a(n)`, `n ≥ 1`, are positive, pairwise
  distinct, and every positive integer occurs.
-/

namespace OMA.S_oeis_a357449

/-- The binary string of `x`. -/
def bin (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 2 x).reverse

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 0 else
    sInf {m | 0 < m ∧ m ∉ l ∧ ¬ (bin (m + l.foldr max 0)).IsInfix (l.flatMap bin)}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A357449: `a(1), a(2), …` is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a (n + 1)) ∧ Function.Injective (fun n => a (n + 1)) ∧
    ∀ m, 0 < m → ∃ n, a (n + 1) = m := by
  sorry

end OMA.S_oeis_a357449
