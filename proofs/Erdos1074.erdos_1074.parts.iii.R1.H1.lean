import OMAReductions.R_Erdos1074_erdos_1074_parts_iii_R1
import Mathlib

-- READY step Erdos1074.erdos_1074.parts.iii.R1.H1 | PR 73914 | by LB1 (claude-code, claude-opus-5-5)

namespace LB1e1074
open Filter
open scoped Topology Classical
theorem bridge : (∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |(((Finset.range m).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
          (((Finset.range m).filter Nat.Prime).card : ℝ) -
        (((Finset.range n).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
          (((Finset.range n).filter Nat.Prime).card : ℝ)| ≤ 1 / (K : ℝ)) →
    ∃ c : ℝ, Erdos1074.PillaiPrimes.HasDensity c {p | p.Prime} := by
  intro H
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ m, f m =
      (((Finset.range m).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range m).filter Nat.Prime).card : ℝ) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ b : ℕ, (Erdos1074.PillaiPrimes ∩ {p | p.Prime}) ∩ Set.Iio b =
      ↑((Finset.range b).filter (· ∈ Erdos1074.PillaiPrimes)) := by
    intro b
    ext p
    constructor
    · rintro ⟨⟨h, _⟩, hb⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hb, h⟩)
    · intro hp
      have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact ⟨⟨hp'.2, hp'.2.1⟩, Finset.mem_range.1 hp'.1⟩
  have h2 : ∀ b : ℕ, ({p : ℕ | p.Prime} ∩ Set.Iio b) =
      ↑((Finset.range b).filter Nat.Prime) := by
    intro b
    ext p
    constructor
    · rintro ⟨h, hb⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hb, h⟩)
    · intro hp
      have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact ⟨hp'.2, Finset.mem_range.1 hp'.1⟩
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
    have hK1 : 1 ≤ K := by exact_mod_cast hKpos
    obtain ⟨N, hN⟩ := H K hK1
    refine ⟨N, fun n hn => ?_⟩
    have hb := hN n N hn le_rfl
    rw [← hf, ← hf] at hb
    rw [Real.dist_eq]
    have h3 : 1 < K * ε := (div_lt_iff₀ hε).1 hK
    have h4 : 1 / (K : ℝ) < ε := (div_lt_iff₀ hKpos).2 (by linarith)
    exact lt_of_le_of_lt hb h4
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, ?_⟩
  have h5 : (fun b : ℕ => Erdos1074.PillaiPrimes.partialDensity {p | p.Prime} b) = f := by
    funext b
    rw [hf b, Set.partialDensity, h1 b, h2 b, Set.ncard_coe_finset, Set.ncard_coe_finset]
  unfold Set.HasDensity
  rw [h5]
  exact hc
end LB1e1074

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_parts_iii_R1.H1 := LB1e1074.bridge
