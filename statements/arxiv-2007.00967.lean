import Mathlib

/-!
# Number of p-elements in a finite group

Source: https://arxiv.org/abs/2007.00967
Credit: @max-otc

Claim: for every finite group G and prime p, the ratio (number of p-elements of G) / |Sylow p-subgroup|
is at least (number of Sylow p-subgroups of G) raised to the real power (1 - 1/p).
Conventions: a p-element is an element whose order is p^k for some k (including the identity).
The Sylow order is p^(v_p(|G|)). The exponent 1 - 1/p is a real number.
-/

namespace OMA.S_arxiv_2007_00967

/-- The number of p-elements of G: elements whose order is a power of p. -/
noncomputable def numPElements (p : ℕ) (G : Type) [Group G] : ℕ :=
  Nat.card {g : G // ∃ k : ℕ, orderOf g = p ^ k}

/-- Order of a Sylow p-subgroup of G, namely the p-part of |G|. -/
noncomputable def sylowOrder (p : ℕ) (G : Type) [Group G] : ℕ :=
  p ^ (Nat.card G).factorization p

theorem main : ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
    (numPElements p G : ℝ) / (sylowOrder p G : ℝ) ≥
      (Nat.card (Sylow p G) : ℝ) ^ (1 - 1 / (p : ℝ)) := by
  sorry

end OMA.S_arxiv_2007_00967
