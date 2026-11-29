import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1
import Mathlib.Tactic.ReduceModChar

/- The order factors and previous balance-level exclusions appear in @stubbi's #42629,
   lines 1658–1680 and 1792. @Acelogic also excluded level ten in #55832, line 409. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one five_dvd_two_pow_add_one
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

private theorem prime_25995071489 : Nat.Prime 25995071489 := by
  apply prime_of_cert 25995071489 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 59, 263, 409] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

private theorem divisor53 : 25995071489 ∣ 1 + 53 ^ 2048 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hS ha4 _ _ _ he _ _ _ _ _ hbar
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h53n, hs⟩ := simple_of_unique_repeated hn0 hS
  have h53pf : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h53n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h53pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨child, _, _, lock, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 53) (by norm_num : Nat.Prime 53)) E
  have avoid {p : ℕ} (hp : p ≠ 53) : p ∉ ({53} : Finset ℕ) := fun h => hp (Finset.mem_singleton.mp h)
  have hroot := seed 25995071489 prime_25995071489 (by decide) (avoid (by decide))
    (divisor53.trans (one_add_pow_dvd_of_odd_mul (z := 53) he))
  exact lock 5 (by norm_num) (by decide) (avoid (by decide)) (five_dvd_two_pow_add_one ha4) _ hroot (by decide)
