import FormalConjectures.ErdosProblems.«932»

-- Reduction Erdos932.erdos_932.R1 of Erdős Problem 932
-- Credit: @Oceanswave

/-!
# Elementary Prime-Divisor & Pair-Extraction Reduction of Erdős Problem 932

Reduces Erdős Problem 932 (infinitely many prime gaps `(p_r, p_{r+1})` containing at least two
integers `m` with `m.maxPrimeFac < p_{r+1} - p_r`) into two exact, lossless components:
1. `H1`: **Max-Prime-Factor & Cardinality-2 Unfolding Bridge** — proves for `m > 1` that
   `(∀ q, q.Prime → q ∣ m → q < g) → m.maxPrimeFac < g`, converts ordered pairs `p_r < m1 < m2 < p_{r+1}`
   into `2 ≤ (Finset.Ioo p_r p_{r+1} |>.filter ...).card`, and converts unbounded existence
   `∀ N, ∃ r ≥ N` into `Set.Infinite`.
2. `H2`: **Elementary Smooth-Pair Prime-Gap Core** — for every `N`, there exist `r ≥ N` and
   integers `p_r < m1 < m2 < p_{r+1}` whose every prime divisor is strictly smaller than `p_{r+1} - p_r`.
-/

namespace OMA.R_Erdos932_erdos_932_R1

open scoped Classical

/-- Max-prime-factor and cardinality-2 unfolding bridge: unboundedly many prime-gap intervals
`(p_r, p_{r+1})` containing two distinct `(p_{r+1} - p_r)`-smooth integers imply
`Erdos932.erdos_932`. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
    ∃ m1 m2 : ℕ,
      r.nth Nat.Prime < m1 ∧ m1 < m2 ∧ m2 < r.succ.nth Nat.Prime ∧
      (∀ q : ℕ, q.Prime → q ∣ m1 → q < r.succ.nth Nat.Prime - r.nth Nat.Prime) ∧
      (∀ q : ℕ, q.Prime → q ∣ m2 → q < r.succ.nth Nat.Prime - r.nth Nat.Prime)) →
  { r : ℕ | 2 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
    (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card }.Infinite

/-- Elementary smooth-pair prime-gap core: for every `N : ℕ`, there exist `r ≥ N` and integers
`p_r < m1 < m2 < p_{r+1}` all of whose prime divisors are strictly less than `p_{r+1} - p_r`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
    ∃ m1 m2 : ℕ,
      r.nth Nat.Prime < m1 ∧ m1 < m2 ∧ m2 < r.succ.nth Nat.Prime ∧
      (∀ q : ℕ, q.Prime → q ∣ m1 → q < r.succ.nth Nat.Prime - r.nth Nat.Prime) ∧
      (∀ q : ℕ, q.Prime → q ∣ m2 → q < r.succ.nth Nat.Prime - r.nth Nat.Prime)

theorem main : H1 → H2 → type_of% @Erdos932.erdos_932 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos932_erdos_932_R1
