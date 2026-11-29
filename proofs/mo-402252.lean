import OMAStatements.S_mo_402252
import Mathlib

-- Problem: Compactness of symmetric power of a compact space (MathOverflow 402252)
-- Proof: `X^K` is compact, so a subsequence converges coordinatewise to some `β`; then
-- `0 ≤ ρ(α (φ n), β) ≤ ∑_i d(α (φ n) i, β i) → 0` (take `τ = id` in the minimum).

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_402252.main := by
  intro X _ _ K α
  obtain ⟨β, -, φ, hφ, hlim⟩ :=
    (isCompact_univ (X := Fin K → X)).tendsto_subseq (x := α) (fun n => Set.mem_univ _)
  refine ⟨φ, β, hφ, ?_⟩
  have hsum : Tendsto (fun n => ∑ i, dist (α (φ n) i) (β i)) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∑ i, dist (α (φ n) i) (β i)) atTop
        (𝓝 (∑ i : Fin K, dist (β i) (β i))) := by
      apply tendsto_finsetSum
      intro i _
      exact ((tendsto_pi_nhds.1 hlim) i).dist tendsto_const_nhds
    simpa using this
  apply squeeze_zero (fun n => ?_) (fun n => ?_) hsum
  · unfold OMA.S_mo_402252.rho
    apply Finset.le_inf'
    intro τ _
    exact Finset.sum_nonneg (fun i _ => dist_nonneg)
  · unfold OMA.S_mo_402252.rho
    exact Finset.inf'_le _ (Finset.mem_univ (1 : Equiv.Perm (Fin K)))
