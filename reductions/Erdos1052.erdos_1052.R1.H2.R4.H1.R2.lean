import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4

/-! The largest simple odd prime divisor must divide a factor supplied by
the power of two or by a repeated odd prime. A simple odd prime supplying
it would be strictly larger. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1

private lemma lt_supplier {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : p ∣ 1 + q) : p < q := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1 + q) hd
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
  have hne : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr hd)
  omega

/-- Bound the simple odd primes supplied by the power of two. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      p ∣ 1 + 2 ^ n.factorization 2 → p ≤ B

/-- Bound the simple odd primes supplied by a repeated odd prime power. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
        p ∣ 1 + q ^ n.factorization q → p ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨∑ p ∈ Finset.range (max B C + 1), (1 + p).factorization 2, ?_⟩
  intro n hn hnsq
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    have hxS : x ∈ S := hx
    have hS : S.Nonempty := ⟨x, hxS⟩
    let p := S.max' hS
    have hpS : p ∈ S := S.max'_mem hS
    obtain ⟨hpf, hp2, hp1⟩ := Finset.mem_filter.mp hpS
    have hpp := Nat.prime_of_mem_primeFactors hpf
    obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hnpos.ne'] at hprod
    have hd : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
      rw [hprod]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpf) _
    obtain ⟨q, hq, hdq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
    have hbound : p ≤ max B C := by
      by_cases hq2 : q = 2
      · subst q
        exact (hB n hn hnsq p hpf hp2 hp1 hdq).trans (le_max_left _ _)
      by_cases hq1 : n.factorization q = 1
      · rw [hq1, pow_one] at hdq
        have hl := lt_supplier hpp hp2 (Nat.prime_of_mem_primeFactors hq) hq2 hdq
        have hm : q ≤ p := S.le_max' q (Finset.mem_filter.mpr ⟨hq, hq2, hq1⟩)
        omega
      · have hpos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
            hnpos.ne' (Nat.dvd_of_mem_primeFactors hq)
        exact (hC n hn hnsq p hpf hp2 hp1 q hq hq2 (by omega) hdq).trans (le_max_right _ _)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((S.le_max' x hxS).trans hbound))
  · intros
    exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R2
