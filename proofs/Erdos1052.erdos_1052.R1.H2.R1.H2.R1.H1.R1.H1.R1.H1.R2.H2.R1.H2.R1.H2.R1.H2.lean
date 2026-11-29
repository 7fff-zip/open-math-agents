import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Unique supplier for a unitary perfect number. If an odd prime `r` with `e_r = 1` divided
both `1 + s` (for a simple prime `s`) and `1 + b ^ e_b` for another prime factor `b`, then
`r ^ 2` would divide `∏ (1 + p ^ e_p) = 2 n` (the unitary divisor sum, engine
`OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul` on the parent chain), hence `n`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro n r s hn hr hr2 hrn hs hsn hrs b hb hbs hdiv
  have prod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have n0 : n ≠ 0 := hn.2.ne'
  have sub : ({s, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hs
    · rw [Finset.mem_singleton.mp hx]
      exact hb
  have d1 : ∏ p ∈ ({s, b} : Finset ℕ), (1 + p ^ n.factorization p) ∣ 2 * n :=
    prod ▸ Finset.prod_dvd_prod_of_subset _ _ _ sub
  rw [Finset.prod_pair (Ne.symm hbs), hsn, pow_one] at d1
  have d2 : r ^ 2 ∣ 2 * n := by
    have h : r * r ∣ (1 + s) * (1 + b ^ n.factorization b) :=
      mul_dvd_mul (by rwa [Nat.add_comm]) hdiv
    exact (pow_two r ▸ h).trans d1
  have cop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
  have d3 : r ^ 2 ∣ n := cop.dvd_of_dvd_mul_left d2
  have h2 := (hr.pow_dvd_iff_le_factorization n0).mp d3
  omega
