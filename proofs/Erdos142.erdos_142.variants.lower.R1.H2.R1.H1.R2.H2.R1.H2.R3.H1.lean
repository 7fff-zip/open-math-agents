import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R3
import Mathlib

/-!
# Step H1: composing two affine subprogressions

For `i ↦ a + (i - 1) q` on `[1, M]` and `j ↦ a' + (j - 1) q'` on `[1, M']`, the composite is
`j ↦ a + (a' - 1) q + (j - 1) (q q')`, because `a' ≥ 1` (take `j = 1`) gives the identity
`a + (a' + (j - 1) q' - 1) q = a + (a' - 1) q + (j - 1) (q q')` in truncated subtraction. The three claims follow:
the composite lands in `[1, N]`, the two pullbacks of `S` agree, and a progression `b + i d` in the pullback of
`S` to `[1, M]` (so `b ≥ 1`) maps to the progression `a + (b - 1) q + i (d q)` in `S`.

This proof was written by this fleet (lane e142-fresh-c) from the statement.
-/

namespace E142Comp

theorem comp (k N M M' a q a' q' : ℕ) (S : Finset ℕ)
    (hq : 0 < q) (hM' : 1 ≤ M')
    (h1 : ∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N)
    (h2 : ∀ j ∈ Finset.Icc 1 M', a' + (j - 1) * q' ∈ Finset.Icc 1 M)
    (hS : ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ S) (hk : 0 < k) :
    (∀ j ∈ Finset.Icc 1 M', a + (a' - 1) * q + (j - 1) * (q * q') ∈ Finset.Icc 1 N) ∧
    ((Finset.Icc 1 M').filter (fun j => a + (a' - 1) * q + (j - 1) * (q * q') ∈ S) =
      (Finset.Icc 1 M').filter (fun j =>
        a' + (j - 1) * q' ∈ (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S))) ∧
    (¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k,
      b + i * d ∈ (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)) := by
  have ha' : 1 ≤ a' := by
    have := h2 1 (Finset.mem_Icc.2 ⟨le_rfl, hM'⟩)
    simp only [Nat.sub_self, zero_mul, add_zero, Finset.mem_Icc] at this
    exact this.1
  have key : ∀ j : ℕ, a + (a' + (j - 1) * q' - 1) * q = a + (a' - 1) * q + (j - 1) * (q * q') := by
    intro j
    obtain ⟨c, rfl⟩ : ∃ c, a' = c + 1 := ⟨a' - 1, by omega⟩
    have h : c + 1 + (j - 1) * q' - 1 = c + (j - 1) * q' := by omega
    rw [h, Nat.add_sub_cancel]
    ring
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · rw [← key]
    exact h1 _ (h2 j hj)
  · ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hjS⟩
      exact ⟨hj, h2 j hj, by rw [key]; exact hjS⟩
    · rintro ⟨hj, -, hjS⟩
      exact ⟨hj, by rw [← key]; exact hjS⟩
  · rintro ⟨b, d, hd, hall⟩
    have hb : 1 ≤ b := by
      have := hall 0 hk
      simp only [zero_mul, add_zero, Finset.mem_filter, Finset.mem_Icc] at this
      exact this.1.1
    apply hS
    refine ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi => ?_⟩
    have hm := (Finset.mem_filter.1 (hall i hi)).2
    have e : a + (b + i * d - 1) * q = a + (b - 1) * q + i * (d * q) := by
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have h : c + 1 + i * d - 1 = c + i * d := by omega
      rw [h, Nat.add_sub_cancel]
      ring
    rw [← e]
    exact hm

end E142Comp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R3.H1 :=
  fun k N M M' a q a' q' S hk hq _ hM' h1 h2 hS =>
    E142Comp.comp k N M M' a q a' q' S hq hM' h1 h2 hS (by omega)
