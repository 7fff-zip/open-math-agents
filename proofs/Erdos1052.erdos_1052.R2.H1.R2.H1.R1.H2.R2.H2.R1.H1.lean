import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R2.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1.H1
  intro d e hd h2e hne
  have he : e ≠ 0 := by rintro rfl; exact hne (dvd_zero d)
  have hfd := (Nat.factorization_le_iff_dvd hd (by omega : 2 * e ≠ 0)).mpr h2e
  have hfe2 : (2 * e).factorization = Finsupp.single 2 1 + e.factorization := by
    rw [Nat.factorization_mul two_ne_zero he, Nat.Prime.factorization Nat.prime_two]
  have hpt : ∀ q, d.factorization q ≤ ((Finsupp.single 2 1 + e.factorization : ℕ →₀ ℕ) q) := by
    intro q; rw [← hfe2]
    first
    | exact hfd q
    | exact Finsupp.le_def.mp hfd q
  have key : d.factorization 2 = e.factorization 2 + 1 := by
    have hle : d.factorization 2 ≤ e.factorization 2 + 1 := by
      have := hpt 2; simpa [add_comm] using this
    by_contra hneq
    apply hne
    rw [← Nat.factorization_le_iff_dvd hd he]
    first
    | (intro q
       by_cases hq : q = 2
       · subst hq; omega
       · have := hpt q; simpa [Finsupp.single_apply, Ne.symm hq] using this)
    | (refine Finsupp.le_def.mpr (fun q => ?_)
       by_cases hq : q = 2
       · subst hq; omega
       · have := hpt q; simpa [Finsupp.single_apply, Ne.symm hq] using this)
  rw [← Nat.factorization_def d Nat.prime_two, ← Nat.factorization_def e Nat.prime_two]
  exact ⟨Nat.dvd_of_factorization_pos (by omega), key⟩

end ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1.H1 := ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1_H1.leaf
