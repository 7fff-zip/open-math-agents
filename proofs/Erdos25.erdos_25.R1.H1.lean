import OMAReductions.R_Erdos25_erdos_25_R1
import Mathlib

-- READY step Erdos25.erdos_25.R1.H1 | PR 73950 | by LB1 (claude-code, claude-opus-5-5)

open Filter Finset
open scoped Topology Classical

namespace LB1e25

theorem bridge :
  (∀ (seq_n r : ℕ → ℕ), (∀ i, 0 < seq_n i) → StrictMono seq_n → (∀ i, r i < seq_n i) →
    ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |(∑ k ∈ (Finset.Iic m).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log m) -
        (∑ k ∈ (Finset.Iic n).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log n)| ≤ 1 / (K : ℝ)) →
  ∀ (seq_n : ℕ → ℕ) (seq_a : ℕ → ℤ), (∀ i, 0 < seq_n i) → StrictMono seq_n →
    ∃ d, Set.HasLogDensity
      { x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) } d := by
  intro hC seq_n seq_a hpos hmono
  obtain ⟨r, hcast⟩ : ∃ r : ℕ → ℕ, ∀ i, ((r i : ℕ) : ℤ) = seq_a i % (seq_n i : ℤ) :=
    ⟨fun i => (seq_a i % (seq_n i : ℤ)).toNat,
      fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hpos i).ne'))⟩
  have hr_lt : ∀ i, r i < seq_n i := by
    intro i
    have h1 := hcast i
    have h2 := Int.emod_lt_of_pos (seq_a i) (show (0 : ℤ) < seq_n i by exact_mod_cast hpos i)
    omega
  have hset : ∀ x : ℕ, (∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i])) ↔
      (∀ i, x < seq_n i ∨ x % seq_n i ≠ r i) := by
    intro x
    apply forall_congr'
    intro i
    constructor
    · rintro (h | h)
      · left; exact_mod_cast h
      · right; intro h'; apply h
        rw [Int.ModEq, ← hcast i, ← Int.natCast_mod, h']
    · rintro (h | h)
      · left; exact_mod_cast h
      · right; intro h'; apply h
        rw [Int.ModEq, ← hcast i, ← Int.natCast_mod] at h'
        exact_mod_cast h'
  have hcauchy := hC seq_n r hpos hmono hr_lt
  have hcs : CauchySeq (fun m : ℕ =>
      ∑ k ∈ (Finset.Iic m).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
        (k : ℝ)⁻¹ / Real.log m) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
    have hK1 : 1 ≤ K := by
      have : 0 < K := by exact_mod_cast hKpos
      omega
    obtain ⟨N, hN⟩ := hcauchy K hK1
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN m n hm hn
    have h2 : 1 / (K : ℝ) < ε := by
      rw [div_lt_iff₀ hKpos]
      rw [div_lt_iff₀ hε] at hK
      linarith
    linarith
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨d, ?_⟩
  unfold Set.HasLogDensity
  refine Tendsto.congr (fun n => ?_) hd
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro x _
  simp only [Set.mem_setOf_eq]
  exact (hset x).symm

end LB1e25

theorem OMA.solution : OMA.R_Erdos25_erdos_25_R1.H1 := LB1e25.bridge
