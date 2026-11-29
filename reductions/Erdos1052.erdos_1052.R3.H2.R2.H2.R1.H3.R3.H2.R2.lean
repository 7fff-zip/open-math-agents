import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3

/-!
# Odd-prime-factor count split for non-squarefree unitary perfect numbers

For any unitary perfect number n with odd part m = n / 2 ^ v2(n), if m has at most
two distinct prime factors then v2(n) <= 2 (since each odd prime power p ^ e >= 3,
and with two distinct odd primes one is at least 5, forcing 1 + 2 ^ (-v2(n)) >= 5 / 4).
Thus bounding v2(n) for non-squarefree odd parts reduces to the case where the odd part
has at least three distinct prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n / 2 ^ n.factorization 2).primeFactors.card ≤ 2 →
    n.factorization 2 ≤ 2

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ n.factorization 2) →
    3 ≤ (n / 2 ^ n.factorization 2).primeFactors.card →
    n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3.H2 := by
  intro hsmall hlarge
  obtain ⟨A, hA⟩ := hlarge
  refine ⟨max A 2, fun n hn hnsq => ?_⟩
  by_cases hcard : (n / 2 ^ n.factorization 2).primeFactors.card ≤ 2
  · exact le_trans (hsmall n hn hcard) (le_max_right A 2)
  · exact le_trans (hA n hn hnsq (by omega)) (le_max_left A 2)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2
