import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2

/-!
# Prime-power vs composite-exponent split for 3-free Fermat-seed gcd

Let a = v2(n) for a unitary perfect number n (so a >= 1).
Whenever a <= 1 or a is a prime power q^k:
- for q = 2, ordCompl[3] a = 2^k is coprime to the odd number 2^a + 1;
- for q = 3, ordCompl[3] a = 1 gives gcd = 1;
- for prime q >= 5, ord_q(2) divides gcd(2 * q^k, q - 1), which divides 2,
  forcing q | 3 and contradicting q >= 5, so again gcd(ordCompl[3] a, 2^a + 1) = 1.
Thus the uniform gcd bound reduces to composite 2-adic exponents a >= 2 with at least
two distinct prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.factorization 2 ≤ 1 ∨ IsPrimePow (n.factorization 2)) →
    Nat.gcd (ordCompl[3] (n.factorization 2)) (2 ^ n.factorization 2 + 1) ≤ 1

def H2 : Prop :=
  ∃ G : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    2 ≤ n.factorization 2 → ¬ IsPrimePow (n.factorization 2) →
    Nat.gcd (ordCompl[3] (n.factorization 2)) (2 ^ n.factorization 2 + 1) ≤ G

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨G, hG⟩ := h2
  refine ⟨max G 1, fun n hn hcard => ?_⟩
  by_cases hpp : n.factorization 2 ≤ 1 ∨ IsPrimePow (n.factorization 2)
  · exact le_trans (h1 n hn hpp) (le_max_right G 1)
  · rw [not_or] at hpp
    exact le_trans (hG n hn hcard (by omega) hpp.2) (le_max_left G 1)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2
