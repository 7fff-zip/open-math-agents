import FormalConjectures.Wikipedia.BrocardConjecture

/-!
# Brocard's conjecture: split off the first 39 indices

H1 is Brocard's conjecture for the indices `1 ≤ n < 40` (consecutive primes up to 179): each
interval `(p_n^2, p_{n+1}^2)` contains at least four primes, verified by exhibiting four
explicit primes in each interval. H2 is the conjecture for `n ≥ 40`.
-/

-- Credit: @dogaozden

open Finset

namespace OMA.R_Brocard_brocard_conjecture_R2

/-- The indices below 40. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 40 →
    letI prev := n.nth Nat.Prime;
    letI next := (n+1).nth Nat.Prime;
    4 ≤ ((Ioo (prev^2) (next^2)).filter Nat.Prime).card

/-- The open part: indices from 40 on. -/
def H2 : Prop := ∀ n : ℕ, 40 ≤ n →
    letI prev := n.nth Nat.Prime;
    letI next := (n+1).nth Nat.Prime;
    4 ≤ ((Ioo (prev^2) (next^2)).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @Brocard.brocard_conjecture := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 40 with h | h
  · exact h1 n hn h
  · exact h2 n h

end OMA.R_Brocard_brocard_conjecture_R2
