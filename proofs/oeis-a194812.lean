import OMAStatements.S_oeis_a194812
import Mathlib

/-!
# Sums of k successive terms in column k of A194812

Adjoining a part k is a bijection from the partitions of m onto the partitions of m + k that
contain k, and it raises the number of parts k by one. So F(k, m + k) = F(k, m) + p(m). The sum
of k successive terms T(n + j, k) = F(k, n + j) - F(k, n + j - 1) telescopes to
F(k, n + k) - F(k, n) = p(n).
-/

namespace OMA.P_oeis_a194812

open OMA.S_oeis_a194812

/-- Adjoin a part `k`. -/
def addPart (k m : ℕ) (hk : 0 < k) (ν : Nat.Partition m) : Nat.Partition (m + k) where
  parts := k ::ₘ ν.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.1 hi with rfl | h
    · exact hk
    · exact ν.parts_pos h
  parts_sum := by rw [Multiset.sum_cons, ν.parts_sum, Nat.add_comm]

/-- Remove one part `k`. -/
def remPart (k m : ℕ) (μ : Nat.Partition (m + k)) (h : k ∈ μ.parts) : Nat.Partition m where
  parts := μ.parts.erase k
  parts_pos := fun hi => μ.parts_pos (Multiset.mem_of_mem_erase hi)
  parts_sum := by
    have h1 := Multiset.sum_erase h
    rw [μ.parts_sum] at h1
    omega

theorem key (k m : ℕ) (hk : 0 < k) :
    F k (m + k) = F k m + Fintype.card (Nat.Partition m) := by
  unfold F
  rw [← Finset.sum_filter_of_ne (p := fun μ : Nat.Partition (m + k) => k ∈ μ.parts)
    (fun μ _ h => Multiset.count_ne_zero.1 h)]
  rw [Finset.card_univ.symm, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_bij' (fun μ h => remPart k m μ (Finset.mem_filter.1 h).2)
    (fun ν _ => addPart k m hk ν)
    (fun μ h => Finset.mem_univ _)
    (fun ν _ => by simp [addPart])
    (fun μ h => by
      apply Nat.Partition.ext
      simp [addPart, remPart, Multiset.cons_erase (Finset.mem_filter.1 h).2])
    (fun ν _ => by
      apply Nat.Partition.ext
      simp [addPart, remPart])
    (fun μ h => by
      have hm := (Finset.mem_filter.1 h).2
      have : μ.parts = k ::ₘ μ.parts.erase k := (Multiset.cons_erase hm).symm
      simp only [remPart]
      conv_lhs => rw [this]
      rw [Multiset.count_cons_self])

theorem telescope (g : ℕ → ℤ) (n k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (g (n + j) - g (n + j - 1)) = g (n + k) - g n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, show n + (k + 1) - 1 = n + k by omega]
    ring

end OMA.P_oeis_a194812

theorem OMA.solution : type_of% @OMA.S_oeis_a194812.main := by
  intro n k hk
  simp only [OMA.S_oeis_a194812.T]
  rw [OMA.P_oeis_a194812.telescope (fun m => (OMA.S_oeis_a194812.F k m : ℤ)) n k,
    OMA.P_oeis_a194812.key k n hk]
  push_cast
  ring
