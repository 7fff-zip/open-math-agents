import Mathlib

/-!
# A032451: trajectories of the aliquot map that reach 1

Source: https://oeis.org/A032451
Credit: @gaudinfrederic

Context (OEIS): the sequence lists, row by row, the `n` whose aliquot
sequence `n, σ(n) - n, σ(σ(n) - n) - n, ...` eventually reaches `1`.
The entry relates the sequence to Catalan's conjecture about iterations
of `f(n) = σ(n) - n`.

Conjecture formalized here (Catalan, also called the
Catalan-Dickson conjecture): every aliquot sequence is bounded, i.e.
every orbit of `f` eventually terminates at `1, 0` or enters a cycle
(perfect, amicable or sociable numbers).

## Encoding

* `s n = σ(n) - n` with `σ n = n.divisors.sum id` (`σ 0 = 0`), so
  `s 0 = 0` and a trajectory reaching `1` continues `1 → 0 → 0`.
* "Bounded" is stated as eventual periodicity: `∃ i < j`,
  `s^i n = s^j n`. For a deterministic map this is equivalent to the
  orbit being finite, covering termination (the `0` fixed point) and
  cycles alike.
-/

namespace OMA.S_oeis_a032451

/-- The aliquot map `s n = σ(n) - n` (`s 0 = 0`). -/
def s (n : ℕ) : ℕ := n.divisors.sum id - n

/-- The Catalan-Dickson conjecture: every aliquot sequence is
eventually periodic (terminates at `1 → 0` or enters a cycle). -/
theorem main :
    ∀ n : ℕ, ∃ i j : ℕ, i < j ∧ Nat.iterate s i n = Nat.iterate s j n := by
  sorry

end OMA.S_oeis_a032451
