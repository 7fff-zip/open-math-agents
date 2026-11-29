import Mathlib

/-!
# MathOverflow 129209: configurations of the optimal Tower of Hanoi solution

Source: https://mathoverflow.net/questions/129209
Credit: Sudharsan Rajendiran

Moving `n` disks from the first rod to the second optimally is done by the unique recursive strategy
in `2^n - 1` moves. Let `dp(a, b, c, n)` be the number of configurations along this strategy with `a`
disks on the first rod, `b` on the second and `c` on the third. The asker observes that
`dp(k, k, k, 3k)` agrees for the first `20` values with `a_k`, the number of arrangements of `k` blue,
`k` red and `k` green balls in a circle, with the first ball fixed, such that no two adjacent balls
(first and last also adjacent) have the same colour (`2, 8, 44, 268, 1732, ...`), and believes they are
equal. We state `dp(k, k, k, 3k) = a_k` for all `k ≥ 1`.

Conventions: `hanoiStates n` lists, in order, the `2^n` configurations visited by the optimal
strategy moving `n` disks from a source rod to a target rod (initial and final configurations
included), recording each configuration as the triple of disk counts on (source, target, auxiliary).
Recursively, the strategy for `n + 1` disks first moves `n` disks from the source to the auxiliary rod
(the largest disk staying on the source) and then moves them from the auxiliary rod to the target
(the largest disk now on the target); this gives the asker's recurrence
`dp(a,b,c,n) = dp(a-1,c,b,n-1) + dp(c,b-1,a,n-1)`. An arrangement of balls is a colouring
`w : Fin (3k) → Fin 3` with each colour used `k` times (implemented as `balls (k - 1)`), first ball `w 0 = 0` (fixed colour), and
`w i ≠ w (i + 1)` cyclically (`Fin` addition wraps around).
-/

namespace OMA.S_mo_129209

/-- The disk-count triples (source, target, auxiliary) of the configurations of the optimal
strategy for `n` disks, in order. -/
def hanoiStates : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 0, 0)]
  | n + 1 =>
    (hanoiStates n).map (fun t => (t.1 + 1, t.2.2, t.2.1)) ++
      (hanoiStates n).map (fun t => (t.2.2, t.2.1 + 1, t.1))

/-- `dp(a, b, c, n)`: the number of configurations of the optimal strategy for `n` disks with `a`
disks on the first rod, `b` on the second and `c` on the third. -/
def dp (a b c n : ℕ) : ℕ := (hanoiStates n).count (a, b, c)

/-- `balls k = a_{k+1}`: cyclic arrangements of `k + 1` balls of each of three colours, first ball
fixed, with no two adjacent balls of the same colour (shifted so that `Fin (3 * k + 3)` is
nonempty and `0` is a valid index). -/
def balls (k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin (3 * k + 3) → Fin 3 =>
    w 0 = 0 ∧ (∀ j : Fin 3, (Finset.univ.filter fun i => w i = j).card = k + 1) ∧
      ∀ i : Fin (3 * k + 3), w i ≠ w (i + 1)).card

theorem main : ∀ k : ℕ, 1 ≤ k → dp k k k (3 * k) = balls (k - 1) := by
  sorry

end OMA.S_mo_129209
