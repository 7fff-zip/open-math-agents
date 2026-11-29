import Mathlib

/-!
Count updates from the initial value, so that the source's index is T+1. For
p < 1 put q = 1-p. The first hitting time T satisfies
(N^q-1)/max(q,1) ≤ T ≤ N^q/min(q,1). In particular p=2/3 gives
N^(1/3)-1 ≤ T ≤ 3 N^(1/3). For p ≥ 1 at most one update is needed.

Source: https://mathoverflow.net/questions/253527
-/

namespace OMA.S_mo_253527

noncomputable def seq (N p : ℝ) : ℕ → ℝ
  | 0 => N
  | n+1 => seq N p n - (seq N p n) ^ p

theorem main : ∀ (N p : ℝ), 0 < N → ∃ T : ℕ, seq N p T ≤ 1 ∧
    (∀ j < T, 1 < seq N p j) ∧
    (N ≤ 1 → T = 0) ∧ (1 < N → 1 ≤ p → T = 1) ∧
    (p < 1 → (N ^ (1-p) - 1) / max (1-p) 1 ≤ (T : ℝ) ∧
      (T : ℝ) ≤ N ^ (1-p) / min (1-p) 1) := by sorry

end OMA.S_mo_253527
