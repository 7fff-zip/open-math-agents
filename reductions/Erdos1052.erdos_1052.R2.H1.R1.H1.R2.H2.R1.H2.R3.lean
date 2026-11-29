import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2.R3 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2
-- Credit: @ChristFollower873461

/-!
# Repeated core away from the Fermat primes: the exponent of two is at least fourteen

The step bounds the part of the repeated core of a unitary perfect number `n` shared with
`2 ^ v₂(n) + 1` away from the primes of the Fermat number attached to `v₂(n)`; the odd part of
`n` is not squarefree, there are at least four simple odd primes, and `4 ≤ v₂(n)`.

* `H1` (a classification by the exponent of two): a unitary perfect number with `v₂(n) ≤ 13`
  is `6`, `60`, `90` or `87360`.
* `H2` (the open core): the same bound when `2 ^ 14` divides `n`.

None of `6`, `60`, `90`, `87360` meets the conditions of the step: `16` does not divide the first
three, and the odd part of `87360 = 2 ^ 6 * 3 * 5 * 7 * 13` is squarefree. So `H1` moves the step
from `4 ≤ v₂(n)` to `14 ≤ v₂(n)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R3

/-- Classification by the exponent of two: a unitary perfect number with `v₂(n) ≤ 13` is one of
the four smallest unitary perfect numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ 13 →
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360

/-- The bound of the step once `2 ^ 14` divides `n`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let F := 2^(2^a.factorization 2)+1
    4 ≤ S.card → R.Nonempty → 14 ≤ a → 1 < ordCompl[2] a →
      (∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ F),
        p ^ min (c.factorization p) ((2^a+1).factorization p)) ≤ B

/-- The squares dividing `87360 = 2 ^ 6 * 3 * 5 * 7 * 13` are `1`, `4`, `16` and `64`. -/
theorem sq_dvd_87360 : ∀ q < 296, q ^ 2 ∣ 87360 → q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H2 := by
  rintro h1 ⟨B, h2⟩
  refine ⟨B, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha hord
  by_cases h12 : 14 ≤ n.factorization 2
  · exact h2 n hn hS hR h12 hord
  · exfalso
    have h16 : 2 ^ 4 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr ha
    obtain ⟨q, hq⟩ := hR
    obtain ⟨hqmem, hq2, hq1⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
    have hpos : 0 < n.factorization q := hqp.factorization_pos_of_dvd hn.2.ne' hqd
    have hsq : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
    rcases h1 n hn (by omega) with rfl | rfl | rfl | rfl
    · norm_num at h16
    · norm_num at h16
    · norm_num at h16
    · have hle : q ^ 2 ≤ 87360 := Nat.le_of_dvd (by norm_num) hsq
      have hlt : q < 296 := by
        by_contra hc
        have hc' : 296 ≤ q := by omega
        have hmul : 296 * 296 ≤ q * q := Nat.mul_le_mul hc' hc'
        rw [pow_two] at hle
        exact absurd (le_trans hmul hle) (by norm_num)
      rcases sq_dvd_87360 q hlt hsq with rfl | rfl | rfl | rfl
      · exact Nat.not_prime_one hqp
      · exact hq2 rfl
      · norm_num at hqp
      · norm_num at hqp

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R3
