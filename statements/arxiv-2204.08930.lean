import Mathlib

namespace OMA.S_arxiv_2204_08930

def HasDaisy {n : ℕ} (t r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ (s : Finset (Fin n)) (u : Fin (2 * t) ↪ Fin n),
    s.card + t = r ∧ (∀ i, u i ∉ s) ∧
    ∀ p : Finset (Fin (2 * t)), p.card = t → s ∪ p.map u ∈ F

noncomputable def extremal (t r n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun F : Finset (Finset (Fin n)) =>
    (∀ s ∈ F, s.card = r) ∧ ¬ HasDaisy t r F)).sup Finset.card

noncomputable def density (t r : ℕ) : ℝ :=
  ⨅ n : {k : ℕ // r ≤ k}, (extremal t r n : ℝ) / n.val.choose r

theorem main : ∀ t : ℕ, 2 ≤ t →
    Filter.Tendsto (density t) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2204_08930
