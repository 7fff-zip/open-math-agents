import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H1

`1 ≤ v₂(n)`, the rational abundancy identity split over `2`, `R`, `S`, and the lower bound
`4 / 3 ≤ prod_R * prod_S` (from `1 + 2^(-a) ≤ 3 / 2`).

The statement is the same as `H1` of the merged reduction `Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2`.
The main proof is Jiho Lee's merged proof of that step, run on this chain's engine
(Salofe's `ucnt1052_formula`) and Mathlib's `Nat.prod_factorization_pow_eq_self`.
-/

namespace ProofR3H2R2H2R3H3R2H1
-- one_le_two_adic is copied from desk-4's accepted proof of Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R3.H1
-- (PR 67902).
theorem one_le_two_adic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hform := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  by_contra h0
  have hv0 : padicValNat 2 n = 0 := by omega
  have hnot2 : 2 ∉ n.primeFactors := by
    intro hm
    have hd : 2 ∣ n := Nat.dvd_of_mem_primeFactors hm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le (p := 2) (n := 1) hpos.ne').mp (by rw [pow_one]; exact hd)
    omega
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 : p ≠ 2 := fun h => hnot2 (h ▸ hp)
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hform, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty] at hform
    rcases Nat.primeFactors_eq_empty.mp hemp with h | h <;> omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hpmem : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    rw [hp, Finset.prod_singleton] at hform
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have he : 1 ≤ n.factorization p := by
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact hpmem))
      omega
    have hdv : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle2 : p ^ n.factorization p ≤ n := Nat.le_of_dvd hpos hdv
    have hge : p ≤ p ^ n.factorization p := Nat.le_self_pow (by omega) p
    have := hpp.two_le
    omega

-- The proof below is Jiho Lee's merged proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H1
-- (proofs/Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H1.lean), with the R1-chain engines replaced by
-- one_le_two_adic, Salofe's ucnt1052_formula and Mathlib's Nat.prod_factorization_pow_eq_self.
theorem h1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have ha1 : 1 ≤ padicValNat 2 n := one_le_two_adic hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun p hpR hpS =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  have hpow : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast hpow
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2mem, haeq, hodd_part, Finset.prod_union hdisj, ← mul_assoc] at hratio
  have hS1 : ∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS1] at hratio
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 3 / 2 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 1)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha1)
    norm_num at hinv
    linarith
  have hrest_nn : (0 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hratio' : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹))) = 2 := by
    simpa [mul_assoc] using hratio
  exact ⟨ha1, hratio, by nlinarith only [hratio', h2le, hrest_nn]⟩

end ProofR3H2R2H2R3H3R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2.H1 :=
  ProofR3H2R2H2R3H3R2H1.h1
