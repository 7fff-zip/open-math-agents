import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2
import Mathlib

/-!
# Weighted averaging over shifts

Step H2 of reduction R10.H1.R2 of Erdős 142 (reduction by @bennybuoy): for S ⊆ [1, N] and any
real weights w there is a shift t with
|S| · Σ_{x < N} w(x) ≤ 2N · Σ_{x < N, x + N ∈ t + S} w(x). A double-counting lemma.

Proof. For each x < N the shifts t < 2N with x + N ∈ t + S correspond to the elements
s = x + N - t of S, so there are exactly |S| of them. Summing the right-hand sums over the 2N
shifts therefore gives |S| Σ w, and the largest of 2N numbers is at least their mean; no sign
condition on w is needed.
-/

namespace OMAWeightedAvg

open Finset

/-- Weighted averaging over the 2N shifts: some shift t captures at least a |S| / (2N) share of
the total weight on {x < N : x + N ∈ t + S}. No sign condition on the weights is needed, since
the largest of 2N numbers is at least their mean. -/
theorem wavg (N : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ, (S.card : ℝ) * (∑ x ∈ Finset.range N, w x) ≤
      (2 * (N : ℝ)) * ∑ x ∈ (Finset.range N).filter (fun x => x + N ∈ S.image (t + ·)), w x := by
  have key : ∀ x ∈ Finset.range N,
      ((Finset.range (2 * N)).filter (fun t => x + N ∈ S.image (t + ·))).card = S.card := by
    intro x hx
    have hxN := Finset.mem_range.mp hx
    apply Finset.card_bij (fun t _ => x + N - t)
    · intro t ht
      obtain ⟨s, hs, e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).2
      have e' : t + s = x + N := e
      rw [show x + N - t = s by omega]
      exact hs
    · intro t ht t' ht' h
      obtain ⟨s, hs, e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).2
      obtain ⟨s', hs', e'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht').2
      have e1 : t + s = x + N := e
      have e2 : t' + s' = x + N := e'
      have h' : x + N - t = x + N - t' := h
      omega
    · intro s hs
      have hb := Finset.mem_Icc.mp (hS hs)
      refine ⟨x + N - s, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, Finset.mem_image.mpr ⟨s, hs, show x + N - s + s = x + N by omega⟩⟩
      · show x + N - (x + N - s) = s
        omega
  have hsum : ∑ t ∈ Finset.range (2 * N),
      ∑ x ∈ (Finset.range N).filter (fun x => x + N ∈ S.image (t + ·)), w x
      = (S.card : ℝ) * ∑ x ∈ Finset.range N, w x := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, key x hx, nsmul_eq_mul]
  by_contra h
  push Not at h
  have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.range (2 * N))
    (Finset.nonempty_range_iff.mpr (by omega)) (fun t _ => h t)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  push_cast at hlt
  exact lt_irrefl _ hlt

end OMAWeightedAvg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2.H2 :=
  fun N S w hN hS => OMAWeightedAvg.wavg N S w hN hS
