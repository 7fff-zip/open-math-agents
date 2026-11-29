import Mathlib

/-!
# OEIS A268343: hermit primes have relative density 1/4 among the primes

Source: https://oeis.org/A268343
Credit: Sudharsan Rajendiran

A268343 lists the hermit primes: primes which are not a nearest neighbor of another prime. The
entry conjectures that the asymptotic probability of a prime being in this list is 1/4. We state
this as: `#{p ≤ x : p hermit} / π(x)` tends to `1/4` as `x → ∞`.

Conventions: a prime `p` is a nearest neighbor of a prime `q ≠ p` when `|q - p| ≤ |q - r|` for
every prime `r ≠ q` (so a balanced prime `q` has both adjacent primes as nearest neighbors).
A prime is a hermit when it is not a nearest neighbor of any other prime. Distances are taken
in `ℤ`. The prime counting function is `Nat.primeCounting`.
-/

namespace OMA.S_oeis_a268343

/-- The prime `p` is a nearest neighbor of the prime `q ≠ p`: no other prime is closer to `q`. -/
def IsNearestNeighbor (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ q ∧
    ∀ r : ℕ, r.Prime → r ≠ q → |(q : ℤ) - p| ≤ |(q : ℤ) - r|

/-- Hermit primes (A268343): primes that are not a nearest neighbor of another prime. -/
def IsHermit (p : ℕ) : Prop := p.Prime ∧ ∀ q : ℕ, ¬ IsNearestNeighbor p q

/-- The number of hermit primes not exceeding `x`. -/
noncomputable def hermitCount (x : ℕ) : ℕ := Set.ncard {p : ℕ | p ≤ x ∧ IsHermit p}

theorem main :
    Filter.Tendsto (fun x : ℕ => (hermitCount x : ℝ) / (Nat.primeCounting x : ℝ)) Filter.atTop
      (nhds (1 / 4)) := by
  sorry

end OMA.S_oeis_a268343
