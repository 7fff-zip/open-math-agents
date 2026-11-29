import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3

/-!
The original window argument in this reduction averages over translations.
It still applies when a window crosses the end of a period several times:
a positive step in a progression in [1,M] satisfies (k-1)d < M.
The two interval lemmas below come from the previously merged R2 reductions.
-/

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

namespace CyclicWindow

/-- A cyclic set with no nonzero-step k-AP bounds the density in windows
of length at most (k-1)p. The modulus can be any positive integer. -/
theorem density {k p M : ℕ} [NeZero p] (hk : 2 ≤ k) (width : M ≤ (k-1)*p)
    (E : Finset (ZMod p))
    (free : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i*d ∈ E) :
    M * E.card ≤ p * r k M := by
  classical
  let window (t : ZMod p) := (Icc 1 M).filter (fun i : ℕ => t+i ∈ E)
  have bound (t : ZMod p) : (window t).card ≤ r k M := by
    apply card_le_maxCard (filter_subset _ _) (free_of_noAP hk _)
    rintro ⟨a,d,hd,run⟩
    have left := (mem_Icc.mp (mem_filter.mp (run 0 (by omega))).1).1
    have right := (mem_Icc.mp (mem_filter.mp (run (k-1) (by omega))).1).2
    have small : d < p := by
      by_contra! large
      have := Nat.mul_le_mul_left (k-1) large
      omega
    apply free
    refine ⟨t+a,d,mt (ZMod.natCast_eq_zero_iff d p).mp
      (Nat.not_dvd_of_pos_of_lt hd small),?_⟩
    intro i hi
    simpa [Nat.cast_add,Nat.cast_mul,add_assoc] using (mem_filter.mp (run i hi)).2
  have incidence : ∑ t : ZMod p, (window t).card = M * E.card := by
    simp only [window,card_filter]
    rw [sum_comm]
    have per (i : ℕ) : (∑ t : ZMod p, if t+i ∈ E then 1 else 0) = E.card :=
      (Equiv.sum_comp (Equiv.addRight (i : ZMod p))
        (fun x => if x ∈ E then (1 : ℕ) else 0)).trans (by simp)
    simp [per]
  rw [←incidence]
  simpa [ZMod.card] using sum_le_sum (s := (univ : Finset (ZMod p))) (fun t _ => bound t)

end CyclicWindow

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3.H1 := by
  intro k p M hk hp _ hM E free
  let : NeZero p := ⟨hp.ne_zero⟩
  exact CyclicWindow.density (by omega) (hM.trans (Nat.le_mul_of_pos_left p (by omega))) E free
