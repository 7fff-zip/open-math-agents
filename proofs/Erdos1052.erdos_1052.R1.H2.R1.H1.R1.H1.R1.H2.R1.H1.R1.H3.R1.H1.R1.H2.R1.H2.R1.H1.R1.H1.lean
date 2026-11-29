import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! The two residue conditions force the class excluded by the sieve at 34648. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @asieke
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →     n.factorization 3 = 11 →     padicValNat 2 n % 16 = 8 →     262 ≤ padicValNat 2 n →     (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →       padicValNat 2 n % (2 * d) ≠ d) →     padicValNat 2 n % 1136 = 568 →     (∀ k ∈ ({18353, 18427, 18467, 18503, 18517, 18553, 18583, 18587, 18719, 18727, 18743, 18757, 18769, 18793, 18899, 18919, 19043, 19079, 19121, 19181, 19211, 19213, 19231, 19267, 19319, 19381, 19387, 19421, 19429, 19451, 19477, 19541, 19543, 19553, 19559, 19603, 19637, 19699, 19709, 19727} ∪       {19739, 19753, 19759, 19763, 19793, 19801, 19843, 19883, 19891, 19919, 19949, 19951, 19973, 19991, 20047, 20093, 20129, 20143, 20231, 20233, 20323, 20341, 20347, 20393, 20411, 20431, 20521, 20543, 20549, 20591, 20641, 20681, 20693, 20747, 20759, 20773, 20803, 20807, 20929, 21023} ∪       {21031, 21059, 21061, 21121, 21227, 21251, 21319, 21401, 21407, 21419, 21433, 21503, 21557, 21577, 21611, 21613, 21751, 21767, 21787, 21821, 21839, 21893, 21899, 21943, 21961, 22013, 22031, 22037, 22063, 22073, 22091, 22093, 22229, 22247, 22259, 22327, 22343, 22361, 22409, 22441} ∪       {22447, 22483, 22499, 22531, 22571, 22613, 22699, 22703, 22709, 22717, 22727, 22783, 22849, 22853, 22877, 22901, 22943, 22963, 22993, 23011, 23017, 23027, 23059, 23143, 23173, 23189, 23213, 23267, 23339, 23371, 23417, 23447, 23489, 23563, 23599, 23663, 23743, 23747, 23761, 23767} ∪       {23801, 23873, 23893, 23909, 23929, 23971, 23977, 24019, 24103, 24121, 24137, 24329, 24337, 24413, 24419, 24473, 24533, 24671, 24779, 24809, 24821, 24841, 24851, 24907, 24943, 24967, 24977, 25031, 25037, 25057, 25169, 25183, 25189, 25219} : Finset ℕ),       padicValNat 2 n % (16 * k) ≠ 8 * k) →     padicValNat 2 n % 976 = 488 →     padicValNat 2 n % 944 ≠ 472 →     padicValNat 2 n % 48 = 8 →     padicValNat 2 n % 848 ≠ 424 →     padicValNat 2 n ≤ A  -- H2: a is bounded when a mod 1136 <> 568.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1 (y72_sieve)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hrepeated h11 _ _ _ h568 _ h488 _ _ _
  have hn0 := hn.2.ne'
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hsmall : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hrepeated p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn h3 (by decide) hsimple
  rw [h11, Nat.factorization_def n Nat.prime_two] at hbalance
  have hexcluded := y72_sieve hP (by simp) hbalance 34648 (by
    iterate 7 apply Finset.mem_union_left
    apply Finset.mem_union_right
    simp)
  exact (hexcluded (Nat.mod_lcm (b := 34648) (n := 1136) (m := 976) h568 h488)).elim

