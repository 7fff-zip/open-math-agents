import Mathlib

namespace OMA.S_arxiv_2110_02654

def codegrees (G : Type) [Group G] : Set ℕ :=
  {q | ∃ (d : ℕ), 0 < d ∧
    ∃ ρ : Representation ℂ G (Fin d → ℂ),
      Representation.IsIrreducible ρ ∧ q * d = ρ.ker.index}

/-- Section 3, linear bounds for codegrees and prime divisors in all finite groups. -/
theorem main :
    ∃ (A B : ℕ),
      ∀ (G : Type) [Group G] [Finite G] (k : ℕ), 0 < k →
        (∀ p : ℕ, p.Prime → {q ∈ codegrees G | p ∣ q}.ncard ≤ k) →
          (codegrees G).ncard ≤ A * k ∧ (Nat.card G).primeFactors.card ≤ B * k := by
  sorry

end OMA.S_arxiv_2110_02654
