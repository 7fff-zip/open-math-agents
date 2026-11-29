import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3
import Mathlib

/-! A bound on the slice with k + 1 prime factors bounds the slice with k odd factors. -/

-- Credit: @DPS0340 (#42767).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H1 := by
  choose F hF using fun k : ℕ =>
    (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors (k + 1)).bddAbove
  refine ⟨F, fun n hn ha => ?_⟩
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (pow_dvd_pow 2 ha).trans pow_padicValNat_dvd, hn.2.ne'⟩
  exact hF _ ⟨hn, (Finset.card_erase_add_one h2).symm⟩
