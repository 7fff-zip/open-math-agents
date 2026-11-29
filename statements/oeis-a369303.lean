import Mathlib

/-!
# OEIS A369303: smallest unused number containing the comma transform of the previous two terms

Source: https://oeis.org/A369303
Credit: Sudharsan Rajendiran

A369303: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused number whose string
value contains the comma transform (cf. A367360) of the previous two terms. The entry conjectures
that the sequence is a permutation of the positive integers, and lists the fixed points as beginning
`1, 2, 10, 11, 2863, 3164, 3545, 3947, 6835, 6947, 7052`. We state the permutation conjecture together
with the finite claim that these are exactly the fixed points `n <= 7052`.

Conventions: the comma transform of `x, y` is the number `10 * (last digit of x) + (first digit of y)`
(as in the programs of A367360), so a leading zero is dropped: the comma transform of `210, 120` is
`1`, giving `a(10) = 10`. Containment of decimal strings is infix containment of digit lists
(`Nat.digits 10` is little-endian; reversal preserves infixes). `terms k` is the list
`[a(1), ..., a(k+2)]`, and `a` has offset 1. This reproduces all 66 listed terms and the listed
fixed points (checked numerically).
-/

namespace OMA.S_oeis_a369303

/-- The first (most significant) decimal digit of `y`. -/
def lead (y : ℕ) : ℕ := (Nat.digits 10 y).getLastD 0

/-- The comma transform of `x, y`: last digit of `x` followed by the first digit of `y`. -/
def ct (x y : ℕ) : ℕ := 10 * (x % 10) + lead y

/-- The decimal string of `m` contains the decimal string of `c`. -/
def Contains (m c : ℕ) : Prop := Nat.digits 10 c <:+: Nat.digits 10 m

/-- The next term after the list `L` of terms so far. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ∉ L ∧ Contains m (ct (L.getD (L.length - 2) 0) (L.getLastD 0))}

/-- `terms k = [a(1), ..., a(k+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A369303(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    {n : ℕ | 1 ≤ n ∧ n ≤ 7052 ∧ a n = n} =
      {1, 2, 10, 11, 2863, 3164, 3545, 3947, 6835, 6947, 7052} := by
  sorry

end OMA.S_oeis_a369303
