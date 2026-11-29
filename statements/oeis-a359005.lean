import Mathlib

/-!
# OEIS A359005: Jane Street's infinite sidewalk's greedy walk

Source: https://oeis.org/A359005
Credit: Sudharsan Rajendiran

On Jane Street's infinite sidewalk (A358838) the forward jump from slab n goes to
n + floor(n/2) + 1 and the backward jump goes to n - floor(n/2) - 1. The greedy walk A359005 starts
on slab 0 and always jumps backwards in preference to forwards, never visiting a slab twice
(the entry notes that the walk never ends and never repeats). It is conjectured that the sequence
visits all nonnegative integers. We state exactly this.

Conventions: `walk n` is the list of slabs visited after n jumps, most recent first; a backward jump
from x is allowed when x ≥ 1 (so the target is a slab, i.e. ≥ 0) and its target is unvisited;
otherwise the walk jumps forwards. `a n` is the slab after n jumps (offset 0, a(0) = 0).
-/

namespace OMA.S_oeis_a359005

/-- Forward jump from slab n. -/
def fwd (n : ℕ) : ℕ := n + n / 2 + 1

/-- Backward jump from slab n (for n ≥ 1). -/
def bwd (n : ℕ) : ℕ := n - n / 2 - 1

/-- The slabs visited after n jumps, most recent first. -/
def walk : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let L := walk n
    let x := L.headD 0
    (if 1 ≤ x ∧ bwd x ∉ L then bwd x else fwd x) :: L

/-- A359005(n): the slab reached after n jumps. -/
def a (n : ℕ) : ℕ := (walk n).headD 0

/-- Conjecture: the greedy walk visits every nonnegative integer. -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a359005
