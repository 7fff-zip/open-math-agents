import Mathlib

/-!
# OEIS A174979: smallest prime showing n^3 embedded among the cubic digits 0, 1, 8

Source: https://oeis.org/A174979
Credit: Sudharsan Rajendiran

A174979(n) (offset 1) is the smallest prime that is a concatenation of `n^3` and the cubic digits
`0, 1, 8`: its decimal representation shows `n^3` as a block, all other digits being among
`0, 1, 8` (the data, e.g. `181 = 1//8//1` for `n = 2` and `127 = 1//27` for `n = 3`, show that
digits may be placed both before and after the block; compare A174926). The entry conjectures
that the sequence is infinite, i.e. that `a(n)` exists for every `n >= 1`. We state this.

Conventions: a prime of this shape is `Nat.ofDigits 10 (v.reverse ++ Nat.digits 10 (n^3) ++ u.reverse)`
for digit lists `u` (written before the block) and `v` (written after it), most significant digit
first, all of whose entries are `0`, `1` or `8`.
-/

namespace OMA.S_oeis_a174979

/-- The number with decimal digits `u`, then `n^3`, then `v` (most significant first). -/
def concat (u : List ℕ) (n : ℕ) (v : List ℕ) : ℕ :=
  Nat.ofDigits 10 (v.reverse ++ Nat.digits 10 (n ^ 3) ++ u.reverse)

/-- All entries are cubic digits `0`, `1`, `8`. -/
def CubicDigits (w : List ℕ) : Prop := ∀ x ∈ w, x = 0 ∨ x = 1 ∨ x = 8

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ u v : List ℕ, CubicDigits u ∧ CubicDigits v ∧ (concat u n v).Prime := by
  sorry

end OMA.S_oeis_a174979
