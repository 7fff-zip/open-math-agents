import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

/-! Two modular witnesses close the bounded-valuation branch for prime 41. -/

open Erdos1052 Erdos1052.Local
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1 (fac_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
/-- Cunningham tables, 41^32 + 1; cf. stubbi, PR #42629. -/
private theorem witness5 : (41 : ZMod 31468795771145892353) ^ (2 ^ 5 : ℕ) = -1 := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 31468795771145892353 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 32 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%31468795771145892353) 1 = 31468795771145892352 := by decide +kernel
  have he := (congrArg (fun z : ℕ => ((41 : ℕ) : ZMod 31468795771145892353)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 31468795771145892353)) hr))
  rw [show (2^5 : ℕ) = 32 by decide, show (41 : ZMod 31468795771145892353)^32 =
    (31468795771145892352 : ℕ) by exact he]
  exact cast_neg41 (r := 31468795771145892352) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
/-- ZenithRains, FactorDB witness, PR #60350. -/
private theorem witness16 : (41 : ZMod 132287621890049) ^ (2 ^ 16 : ℕ) = -1 := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 132287621890049 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 65536 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%132287621890049) 1 = 132287621890048 := by decide +kernel
  have he := (congrArg (fun z : ℕ => ((41 : ℕ) : ZMod 132287621890049)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 132287621890049)) hr))
  rw [show (2^16 : ℕ) = 65536 by decide, show (41 : ZMod 132287621890049)^65536 =
    (132287621890048 : ℕ) by exact he]
  exact cast_neg41 (r := 132287621890048) (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ _ _ _ _ hr _ hcase
  have h41data := (hS 41).mpr rfl
  have h41p : 41 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h41data.1, (dvd_pow_self 41 (by decide : 2 ≠ 0)).trans h41data.2.2, hn.2.ne'⟩
  have hval : 2 ≤ n.factorization 41 :=
    (h41data.1.pow_dvd_iff_le_factorization hn.2.ne').mp h41data.2.2
  obtain ⟨hP, E⟩ := kernel_balance_one hn h41p (by decide) (fun p hp hp2 hp41 =>
    fac_one hn.2.ne' hS hp hp2 hp41)
  let e := n.factorization 41
  let k := padicValNat 2 e
  have he0 : e ≠ 0 := by dsimp [e]; omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, hEt⟩ := (pow_padicValNat_dvd : 2^k ∣ e)
  have hOt : Odd t := by
    rw [← Nat.not_even_iff_odd]
    intro hbad
    obtain ⟨d, hd⟩ := even_iff_two_dvd.mp hbad
    apply (pow_succ_padicValNat_not_dvd he0 : ¬ 2^(k+1) ∣ e)
    exact ⟨d, hEt.trans (by rw [hd, pow_succ, mul_assoc])⟩
  have hres : ∀ x ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({41} : Finset ℕ)),
      x ≠ 3 → x ≠ 5 → x ≠ 41 → x % 3 = 1 ∧ x % 5 ≠ 4 := by
    intro x hx hx3 hx5 hx41
    have h := Finset.mem_erase.mp (Finset.mem_filter.mp hx).1
    exact hr x h.2 h.1 hx3 hx5 hx41
  change padicValNat 2 e = 5 ∨ padicValNat 2 e = 16 at hcase
  change k = 5 ∨ k = 16 at hcase
  exfalso
  rw [show n.factorization 41 = 2^k*t from hEt] at E
  rcases hcase with h | h
  · rw [h] at E
    exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 hOt witness5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [h] at E
    exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 hOt witness16)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
