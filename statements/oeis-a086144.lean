import Mathlib

/-!
# OEIS A086144: a(n) = 2*A071640(n) - n

Source: https://oeis.org/A086144
Credit: Sudharsan Rajendiran

A071640(n) is the number of `i` in `1..n` for which the partition number `p(i)` is odd (the partial
sums of A040051, the parity of `p`), and A086144(n) = 2*A071640(n) - n. Benoit Cloitre records the
conjecture that A071640(n)/n tends to 1/2 (equivalently A086144(n)/n tends to 0); this is the
Parkin-Shanks conjecture that `p(n)` is odd with density 1/2. We state it as a limit over `ℝ`.

Conventions: `p(i)` is `Fintype.card (Nat.Partition i)`.
-/

namespace OMA.S_oeis_a086144

/-- A071640(n): the number of `i` with `1 ≤ i ≤ n` such that the partition number `p(i)` is odd. -/
def A071640 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun i => Odd (Fintype.card (Nat.Partition i))).card

/-- A086144(n) = 2*A071640(n) - n (over `ℤ`). -/
def a (n : ℕ) : ℤ := 2 * (A071640 n : ℤ) - n

theorem main :
    Filter.Tendsto (fun n : ℕ => (A071640 n : ℝ) / n) Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_oeis_a086144
