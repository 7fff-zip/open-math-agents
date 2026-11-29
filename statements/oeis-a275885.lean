import Mathlib

/-!
# A275885: run lengths in A199134 take only the values 1, 2, 3

Source: https://oeis.org/A275885
Credit: @max-otc

Claim: every term of A275885 (lengths of maximal runs of consecutive integers among the terms of A199134) is 1, 2 or 3, so 4 never appears.
Conventions: greedy queens (A065188) place in row n (n ≥ 1) the smallest column c ≥ 1 not attacked by earlier queens. A199134 is the set of n ≥ 1 with a(n) < n. The n-th run (n ≥ 1) starts at the n-th element t of A199134 with t-1 not in A199134.
Run length is the least k ≥ 1 with start + k not in A199134.
Not stated here: the claim that the first 3 appears at n = 1390 and the computational check up to 14000 terms.
-/

namespace OMA.S_oeis_a275885

/-- Columns of the greedy queens placed in rows 1..n (list index i is row i+1). -/
noncomputable def placed : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    placed n ++ [sInf {c : ℕ | 1 ≤ c ∧ ∀ i < (placed n).length,
      ((placed n).getD i 0 : ℤ) ≠ c ∧
      (c : ℤ) - ((placed n).getD i 0 : ℤ) ≠ ((n : ℤ) - i) ∧
      ((placed n).getD i 0 : ℤ) - (c : ℤ) ≠ ((n : ℤ) - i)}]

/-- A065188: column of the queen in row n (n ≥ 1). -/
noncomputable def q (n : ℕ) : ℕ := (placed n).getD (n - 1) 0

/-- Membership in A199134: queen of row n lies below the main diagonal. -/
def S (t : ℕ) : Prop := 1 ≤ t ∧ q t < t

/-- Start of a run: element of A199134 whose predecessor is not in it. -/
def IsStart (t : ℕ) : Prop := S t ∧ ¬ S (t - 1)

/-- A275885 (offset 1): length of the n-th maximal run of consecutive terms of A199134. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ¬ S (Nat.nth IsStart (n - 1) + k)}

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 1 ∨ a n = 2 ∨ a n = 3 := by
  sorry

end OMA.S_oeis_a275885
