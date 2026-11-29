import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1

open scoped BigOperators

/-- Bound the number of odd primes occurring to odd exponent at least three. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧
      Odd (n.factorization q))).card ≤ C

/-- In one fixed residue class modulo a power of two, any prime whose cube
divides a unitary perfect number must occur to even exponent. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    q ^ 3 ∣ n → 2 ^ (K + 1) ∣ 1 + q → Even (n.factorization q)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H3 := by
  rintro ⟨C, hC⟩ ⟨K, hK⟩
  refine ⟨C * K, fun n hn _ => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
    Odd (n.factorization q))
  have hthree {q : ℕ} (hq : q ∈ S) : 3 ≤ n.factorization q := by
    obtain ⟨_, _, hmin, k, hk⟩ := Finset.mem_filter.mp hq
    omega
  have hcard : S.card ≤ C := by
    apply le_trans (Finset.card_le_card ?_) (hC n hn)
    intro q hq
    obtain ⟨hp, hne, _, hodd⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hp, hne, hthree hq, hodd⟩
  have hweight (q : ℕ) (hq : q ∈ S) : (1 + q).factorization 2 ≤ K := by
    obtain ⟨hp, hne, _, hodd⟩ := Finset.mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hcube := (hprime.pow_dvd_iff_le_factorization hn.2.ne').2 (hthree hq)
    by_contra! h
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization
      (by positivity : 1 + q ≠ 0)).2 (show K + 1 ≤ (1 + q).factorization 2 by omega)
    exact (Nat.not_even_iff_odd.mpr hodd) (hK n q hn hprime hne hcube hd)
  calc
    ∑ q ∈ S, (1 + q).factorization 2 ≤ ∑ _q ∈ S, K := Finset.sum_le_sum hweight
    _ = S.card * K := by simp
    _ ≤ C * K := Nat.mul_le_mul_right K hcard

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1
