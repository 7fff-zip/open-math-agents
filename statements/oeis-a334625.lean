import Mathlib

/-!
# OEIS A334625: cyclic arrangements with every three neighbours in arithmetic progression

Source: https://oeis.org/A334625

Credit: @max-otc

a(n), for n ≥ 3, is the maximal size of a subset T of {1..n} that has a cyclic arrangement in which every three cyclically consecutive entries can be reordered into an arithmetic progression.
Conventions: offset 3. The arrangement is a duplicate-free list of length k ≥ 3 with entries in 1..n, and indices are taken mod k.
The claim is the conjunction of Barker's two conjectures: the generating function identity (as a power series over ℤ, with a(0..2) set to 0), and a(n) = a(n-1) + a(n-6) - a(n-7) for n > 15 (written without subtraction as a n + a (n-7) = a (n-1) + a (n-6)).
-/

namespace OMA.S_oeis_a334625

/-- Three naturals can be reordered into an arithmetic progression. -/
def AP3 (x y z : ℕ) : Prop := 2 * y = x + z ∨ 2 * x = y + z ∨ 2 * z = x + y

/-- Every three cyclically consecutive entries of the list form an AP in some order. -/
def Good (l : List ℕ) : Prop :=
  ∀ i < l.length, AP3 (l.getD i 0) (l.getD ((i + 1) % l.length) 0) (l.getD ((i + 2) % l.length) 0)

/-- Maximal size of a valid cyclic arrangement of a subset of {1..n}. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ l : List ℕ, l.Nodup ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ n) ∧ l.length = k ∧ 3 ≤ k ∧ Good l}

theorem main :
    (PowerSeries.mk (fun n => if n < 3 then (0 : ℤ) else (a n : ℤ)) *
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2))
      = (3 : PowerSeries ℤ) * PowerSeries.X ^ 3 *
        (1 + PowerSeries.X ^ 6 + PowerSeries.X ^ 10 - PowerSeries.X ^ 12)) ∧
    (∀ n, 15 < n → a n + a (n - 7) = a (n - 1) + a (n - 6)) := by
  sorry

end OMA.S_oeis_a334625
