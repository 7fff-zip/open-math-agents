import Mathlib

/-!
# Bouayoun's next-prime comparison

The next prime is taken inclusively. Mohammed Bouayoun asks whether the sets
A(q) are nested in A(p) for primes q<p and whether their pointwise limit on
the positive integers consists of the composites, with B(p) tending to the
primes. A117098 is the case p=5 of A. The listed first term is 1.
-/

namespace OMA.S_oeis_a117098

noncomputable def nextPrime (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes n)

def A (p : ℕ) : Set ℕ := {n | 0 < n ∧ nextPrime (p*n) < nextPrime p * nextPrime n}

def B (p : ℕ) : Set ℕ := {n | 0 < n ∧ nextPrime p * nextPrime n < nextPrime (p*n)}

def composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

/-- Eventual membership of each fixed positive integer as the prime parameter increases. -/
def Pointwise (s : ℕ → Set ℕ) (target : ℕ → Prop) : Prop :=
  ∀ n, 0 < n → ∃ K, ∀ p, K ≤ p → p.Prime → (n ∈ s p ↔ target n)

theorem main :
    (∀ q p : ℕ, q.Prime → p.Prime → q < p → A q ⊆ A p) ∧
    Pointwise A composite ∧ Pointwise B Nat.Prime := by
  sorry

end OMA.S_oeis_a117098
