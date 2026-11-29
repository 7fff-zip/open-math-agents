import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3

open scoped BigOperators

/-- Bound the number of odd primes occurring to an odd exponent at least three. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ q ^ 3 ∣ n ∧ Odd (n.factorization q))).card ≤ C

/-- Exclude one fixed residue class modulo a power of two for individual such primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 3 ∣ n → Odd (n.factorization q) →
      ¬ 2 ^ (B + 1) ∣ 1 + q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H3 := by
  rintro ⟨C, hC⟩ ⟨B, hB⟩
  refine ⟨C * B, fun n hn hs => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
  let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ q ^ 3 ∣ n ∧ Odd (n.factorization q))
  have hsub : S ⊆ T := by
    intro q hq
    obtain ⟨hp, hne, hle, ho⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hp, hne, ?_, ho⟩
    apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.2.ne').mpr
    obtain ⟨k, hk⟩ := ho
    omega
  calc
    ∑ q ∈ S, (1 + q).factorization 2 ≤ ∑ _q ∈ S, B := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hp, hne, hd, ho⟩ := Finset.mem_filter.mp (hsub hq)
      have hx := hB n hn hs q (Nat.prime_of_mem_primeFactors hp) hne hd ho
      rw [Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1 + q ≠ 0)] at hx
      omega
    _ = S.card * B := by simp
    _ ≤ C * B := Nat.mul_le_mul_right B ((Finset.card_le_card hsub).trans (hC n hn hs))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3
