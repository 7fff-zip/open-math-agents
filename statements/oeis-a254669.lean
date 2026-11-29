import Mathlib

/-!
# OEIS A254669: even terms of the Yellowstone permutation up to the position of 2 prime(n)

Source: https://oeis.org/A254669
Credit: Sudharsan Rajendiran

Let Y = A098550 be the Yellowstone permutation: Y(n) = n for n ≤ 3, and otherwise Y(n) is the
smallest number not occurring earlier having a common factor with Y(n-2) but none with Y(n-1).
Let x_n be the position with Y(x_n) = 2 prime(n). A254669(n) (offset 1) is the number of even
terms Y(i) ≤ 2 prime(n) with i ≤ x_n. The OEIS entry conjectures lim a(n)/prime(n) = 1.

Conventions: `ytab k` is the list of the first k + 3 terms of Y (built by structural recursion);
the next term is an `sInf` over the admissible numbers (the set is nonempty). Positions are
1-based, `Y 0 = 0` is a placeholder. x_n is the `sInf` of the positions i ≥ 1 with
Y(i) = 2 prime(n) (Y is a permutation, so such a position exists). prime(n) is
`Nat.nth Nat.Prime (n - 1)`. The limit is `Filter.Tendsto ... Filter.atTop (nhds 1)` over n.
-/

namespace OMA.S_oeis_a254669

/-- The next Yellowstone term after the list `l` of earlier terms: the least number not in `l`
sharing a factor with the second-to-last term and coprime to the last term. -/
noncomputable def nextY (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ l ∧ 1 < Nat.gcd m (l.getD (l.length - 2) 0) ∧
    Nat.gcd m (l.getD (l.length - 1) 0) = 1}

/-- `ytab k`: the first k + 3 terms of the Yellowstone permutation A098550. -/
noncomputable def ytab : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => ytab k ++ [nextY (ytab k)]

/-- A098550(i) for i ≥ 1 (1-based positions). -/
noncomputable def Y (i : ℕ) : ℕ :=
  (ytab i).getD (i - 1) 0

/-- The n-th prime, prime(1) = 2. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- x_n: the position i ≥ 1 with Y(i) = 2 prime(n). -/
noncomputable def x (n : ℕ) : ℕ :=
  sInf {i : ℕ | 1 ≤ i ∧ Y i = 2 * prime n}

/-- A254669(n): the number of positions i ≤ x_n with Y(i) even and Y(i) ≤ 2 prime(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (x n)).filter (fun i => Even (Y i) ∧ Y i ≤ 2 * prime n)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (prime n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a254669
