import Mathlib

/-!
# OEIS A078719: number of odd terms in the Collatz trajectory of n

Source: https://oeis.org/A078719
Credit: Sudharsan Rajendiran

A078719(n) (`n ≥ 1`) is the number of odd terms among `n, f(n), f(f(n)), ..., 1` for the Collatz
function `f(n) = n/2` (`n` even), `f(n) = 3n + 1` (`n` odd), counted until 1 is reached for the first
time (the starting value counts if odd), or -1 if 1 is never reached. M. F. Hasler (Oct 2026)
conjectures that there are no fixed points other than 1, 3 and 41. We state: for `n ≥ 1`,
A078719(n) = n if and only if `n ∈ {1, 3, 41}`.

Conventions: the value is an integer; if `J` is the least `j` with `f^[j](n) = 1`, the count is the
number of `i ∈ {0, ..., J}` with `f^[i](n)` odd.
-/

namespace OMA.S_oeis_a078719

/-- The Collatz function. -/
def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

open Classical in
/-- A078719(n): the number of odd terms in the trajectory of `n` up to the first 1, or -1 if 1 is
never reached. -/
noncomputable def a (n : ℕ) : ℤ :=
  if ∃ j : ℕ, collatz^[j] n = 1 then
    (((Finset.range (sInf {j : ℕ | collatz^[j] n = 1} + 1)).filter
      (fun i => collatz^[i] n % 2 = 1)).card : ℤ)
  else -1

/-- Conjecture (Hasler): the only fixed points of A078719 are 1, 3 and 41. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n = n ↔ n = 1 ∨ n = 3 ∨ n = 41) := by
  sorry

end OMA.S_oeis_a078719
