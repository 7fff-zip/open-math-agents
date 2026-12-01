import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
For a unitary perfect number n, the unitary divisor sum is the product of (1 + p^e) over p^e || n
and equals 2n (lemmas of the merged reduction Erdos1052.erdos_1052.R2). Fix an odd prime q with
q^e || n. Splitting off the factor of q gives (1 + q^e) * X = 2n = q^e * (2 * (n / q^e)), where X is
the product over the other primes. Since 1 + q^e and q^e are coprime, q^e divides X and 1 + q^e
divides 2 * (n / q^e).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro n hn q hq
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
    exact hsum
  have hqf : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hsplit : (1 + q ^ n.factorization q) *
      ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqf]
    exact hprod
  have hdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have hn_eq : n = q ^ n.factorization q * (n / q ^ n.factorization q) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    rw [Nat.coprime_comm, Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  have h2n : 2 * n = q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by
    calc 2 * n = 2 * (q ^ n.factorization q * (n / q ^ n.factorization q)) :=
          congrArg (fun x => 2 * x) hn_eq
      _ = q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by ring
  refine ⟨?_, ?_⟩
  · apply hcop.dvd_of_dvd_mul_left
    rw [hsplit, h2n]
    exact Dvd.intro _ rfl
  · apply hcop.symm.dvd_of_dvd_mul_left
    rw [← h2n, ← hsplit]
    exact Dvd.intro _ rfl
