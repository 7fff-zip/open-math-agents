import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2

-- Reduction Erdos1052.erdos_1052.R6.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R6.H2.R2.H2
-- Credit: @bennybuoy

/-!
Split the simple-3 2-adic bound into:
* `H1`: in the simple-3 regime (`3 ∥ n`, at most one prime `p ≡ 2 (mod 3)` with odd
  exponent), unitary perfect numbers have a uniformly bounded number of distinct prime factors.
* `H2`: Dickson-type finiteness for unitary perfect numbers with a bounded number of distinct
  prime factors: the identity `∏ (1 + p^(-a_p)) = 2` has finitely many solutions with at most
  `K` prime-power factors, so the 2-adic valuation is bounded in terms of `K`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R2

/-- Bounded number of distinct prime factors in the simple-3 regime. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 = 1 →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 1 →
    n.primeFactors.card ≤ K

/-- Dickson-type bound: for unitary perfect numbers with at most `K` distinct prime factors,
the 2-adic valuation is bounded. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R2.H2 := by
  rintro ⟨K, hK⟩ h2
  obtain ⟨A, hA⟩ := h2 K
  exact ⟨A, fun n hn h3 hc => hA n hn (hK n hn h3 hc)⟩

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R2
