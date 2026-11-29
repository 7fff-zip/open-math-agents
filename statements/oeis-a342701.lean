import Mathlib

/-!
# OEIS A342701: second smallest k with phi(n+k) = phi(k)

Source: https://oeis.org/A342701
Credit: Sudharsan Rajendiran

A342701(n) is the second smallest `k` such that `φ(n+k) = φ(k)`, or 0 if no such second solution
exists (offset 1). The entry records that Schinzel (1958) observed that, under the prime k-tuple
conjecture, there is a second solution for all even `n`. We state this as a conditional: the prime
k-tuple conjecture (in Dickson's form for linear forms) implies that for every even `n ≥ 1` the
equation `φ(n+k) = φ(k)` has at least two solutions `k ≥ 1` (equivalently `a(n) ≠ 0`).

Conventions: `φ` is `Nat.totient`; solutions `k` are positive integers (matching the data, e.g.
`a(1) = 3` with solutions `k = 1, 3`). Dickson's conjecture: for linear forms `c_i n + b_i` with
`c_i ≥ 1` such that no prime divides their product for every integer `n`, infinitely many natural
`n` make all the forms (positive) primes.
-/

namespace OMA.S_oeis_a342701

/-- The prime k-tuple conjecture, in Dickson's form for linear forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, 0 < c i * n + b i ∧ (c i * n + b i).natAbs.Prime}

theorem main :
    Dickson →
      ∀ n : ℕ, 0 < n → Even n →
        ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧
          Nat.totient (n + k₁) = Nat.totient k₁ ∧ Nat.totient (n + k₂) = Nat.totient k₂ := by
  sorry

end OMA.S_oeis_a342701
