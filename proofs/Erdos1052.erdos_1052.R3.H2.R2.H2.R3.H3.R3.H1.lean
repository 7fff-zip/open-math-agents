import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R3.H1

`1 ≤ v₂(n)`, the 2-adic balance of `∏ (1 + p ^ e) = 2 n` split over `R` and `S`, and
`4 ∣ 1 + q ^ (2k + 1)` for `q % 4 = 3`.

The statement is the same as `H1` of the merged reduction `Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3`.
The main proof is Jiho Lee's merged proof of that step, run on this chain's engine
(Salofe's `ucnt1052_formula`); `one_le_two_adic` is new.
-/

namespace ProofR3H2R2H2R3H3R3H1

/-- A unitary perfect number is even: with `v₂(n) = 0` every prime factor is odd, so
`2 ^ card primeFactors ∣ ∏ (1 + p ^ e) = 2 n` forces at most one prime factor, and both
`n = 1` and `n = p ^ e` contradict `∏ (1 + p ^ e) = 2 n`. -/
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

open OMA.R_Erdos1052_erdos_1052_R3_H2_R2

-- The rest is Jiho Lee's merged proof `proofs/Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H1.lean`
-- (same statement), with its two engines from the R1 chain replaced: the balance
-- `∏ (1 + p ^ e) = 2 n` is Salofe's `ucnt1052_formula` (merged reduction
-- `Erdos1052.erdos_1052.R3.H2.R2`), and `1 ≤ v₂(n)` is `one_le_two_adic` above.
theorem h1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R3.H1 := by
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
  have hv := congrArg (fun m : ℕ => m.factorization 2) (ucnt1052_formula n hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, haeq, ← Finset.add_sum_erase _ _ h2mem, haeq] at hv
  have hodd2 : (1 + 2 ^ padicValNat 2 n).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  rw [hodd2, zero_add, hodd_part, Finset.sum_union hdisj] at hv
  have hS_eq : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS_eq] at hv
  have hgeR : ∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q hq
    obtain ⟨hpf, hq2, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hq2).pow
      (n := n.factorization q)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hgeS : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hR3 : ∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q _ hq4 ⟨k, hk⟩
    rw [hk]
    have hpow4 : q ^ (2 * k + 1) % 4 = 3 := by
      have hsq : (q * q) % 4 = 1 := by rw [Nat.mul_mod, hq4]; try norm_num
      rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hq4]
      try norm_num
    have h4dvd : 2 ^ 2 ∣ 1 + q ^ (2 * k + 1) := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
  exact ⟨ha1, by omega, hgeR, hgeS, hR3⟩

end ProofR3H2R2H2R3H3R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R3.H1 :=
  ProofR3H2R2H2R3H3R3H1.h1
