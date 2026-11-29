import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2: the 2-adic balance.
-- Its statement is the same as step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H3,
-- and this file is the proof submitted for that step in PR 69060 (fleet lane desk-4), with the import and
-- the target renamed.
-- Take the 2-adic valuation of prod_eq_two_mul (the product of 1 + p^(e_p) over the primes of n is 2n).
-- The factor at 2 is odd. Split the odd primes into F = {3, 5, 7, 19, 31, 223, 607}, the repeated set S
-- and the rest. F and S are disjoint since every prime of S is at least 2100, and every odd prime outside
-- S has exponent 1, so F contributes 2+1+3+2+5+5+5 = 23 and the rest contribute v2(1 + p).
-- The valuation split is adapted from desk-2's accepted proof of
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2.H1 and the merged
-- proofs/Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H1.lean (DPS0340).

namespace Desk3R69225H2

theorem fact2 (k m : ℕ) (hm : ¬ 2 ∣ m) : (2 ^ k * m).factorization 2 = k := by
  have m0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 2)
  rw [Nat.factorization_mul (by positivity) m0, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem seven : ∑ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (1 + p).factorization 2 = 23 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [show (1 + 3 : ℕ) = 2 ^ 2 * 1 by norm_num, show (1 + 5 : ℕ) = 2 ^ 1 * 3 by norm_num,
    show (1 + 7 : ℕ) = 2 ^ 3 * 1 by norm_num, show (1 + 19 : ℕ) = 2 ^ 2 * 5 by norm_num,
    show (1 + 31 : ℕ) = 2 ^ 5 * 1 by norm_num, show (1 + 223 : ℕ) = 2 ^ 5 * 7 by norm_num,
    show (1 + 607 : ℕ) = 2 ^ 5 * 19 by norm_num]
  rw [fact2 _ _ (by decide), fact2 _ _ (by decide), fact2 _ _ (by decide), fact2 _ _ (by decide),
    fact2 _ _ (by decide), fact2 _ _ (by decide), fact2 _ _ (by decide)]
  norm_num

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hn S hS low h3 h5 h7 h19 h31 h223 h607 age
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, F = {3, 5, 7, 19, 31, 223, 607} := ⟨_, rfl⟩
  rw [← hF]
  have n0 : n ≠ 0 := hn.2.ne'
  have Fsub : F ⊆ n.primeFactors.erase 2 := by
    intro p hp
    have key : p.Prime ∧ p ∣ n ∧ p ≠ 2 := by
      simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, h3, by decide⟩
      · exact ⟨by norm_num, h5, by decide⟩
      · exact ⟨by norm_num, h7, by decide⟩
      · exact ⟨by norm_num, h19, by decide⟩
      · exact ⟨by norm_num, h31, by decide⟩
      · exact ⟨by norm_num, h223, by decide⟩
      · exact ⟨by norm_num, h607, by decide⟩
    exact Finset.mem_erase.mpr ⟨key.2.2, Nat.mem_primeFactors.mpr ⟨key.1, key.2.1, n0⟩⟩
  clear h3 h5 h7 h19 h31 h223 h607
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat age, n0⟩
  -- a prime factor outside S, other than 2, is simple
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (pS : p ∉ S) :
      n.factorization p = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have nsq : ¬ p ^ 2 ∣ n := fun sq => pS ((hS p).mpr ⟨pp, p2, sq⟩)
    have lo1 := pp.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hp)
    have hi : ¬ 2 ≤ n.factorization p := fun le => nsq ((pp.pow_dvd_iff_le_factorization n0).mpr le)
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo1
  have FlowS : ∀ p ∈ F, p ∉ S := by
    intro p hp pS
    have := low p pS
    simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  have Ssub : S ⊆ n.primeFactors.erase 2 := by
    intro q hq
    obtain ⟨qp, q2, sq⟩ := (hS q).mp hq
    exact Finset.mem_erase.mpr ⟨q2, Nat.mem_primeFactors.mpr
      ⟨qp, (Dvd.intro_left _ (pow_two q).symm |>.trans sq), n0⟩⟩
  have FSdisj : Disjoint F S := Finset.disjoint_left.mpr FlowS
  have FSsub : F ∪ S ⊆ n.primeFactors.erase 2 := Finset.union_subset Fsub Ssub
  have Rset : n.primeFactors \ insert 2 (F ∪ S) = n.primeFactors.erase 2 \ (F ∪ S) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  -- the valuation of the product formula
  have hv := congrArg (fun m : ℕ => m.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) n0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2mem] at hv
  have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  rw [hodd2, zero_add, ← Finset.sum_sdiff FSsub, Finset.sum_union FSdisj] at hv
  have hR : ∑ p ∈ n.primeFactors.erase 2 \ (F ∪ S), (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2 \ (F ∪ S), (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpe, hpFS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨p2, hpf⟩ := Finset.mem_erase.mp hpe
    rw [simple p hpf p2 (fun h => hpFS (Finset.mem_union_right _ h)), pow_one]
  have hFv : ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 2 = 23 := by
    rw [← seven]
    refine Finset.sum_congr hF fun p hp0 => ?_
    have hp : p ∈ F := hF ▸ hp0
    obtain ⟨p2, hpf⟩ := Finset.mem_erase.mp (Fsub hp)
    rw [simple p hpf p2 (FlowS p hp), pow_one]
  rw [hR, hFv] at hv
  rw [Rset]
  omega

end Desk3R69225H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H2 :=
  Desk3R69225H2.h3
