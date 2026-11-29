import OMAReductions.R_arxiv_1804_07104_R1
import Mathlib

/-! Two translated twin-prime pairs give a prime-sum cycle without requiring
`2*n+1` to be prime. The odd entries advance in increasing cyclic order;
between them the even entries descend cyclically from `2*t+2`. For example
`t=0` covers every `n ≥ 2` for which `2*n+3` and `2*n+5` are prime. -/
namespace OMA.R_arxiv_1804_07104_R1_H2_R1

def H1 : Prop := ∀ n t : ℕ, t+1 < n →
    (2*t+3).Prime → (2*t+5).Prime → (2*n+2*t+3).Prime → (2*n+2*t+5).Prime →
    ∃ a : Fin (2*n) ≃ Fin (2*n), ∀ k, ((a k).val + 1 + ((a (finRotate (2*n) k)).val + 1)).Prime

def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
    (¬ ∃ s < n, n.Coprime s ∧ (2*n+1).Prime ∧ (2*s+1).Prime ∧ (2*n+2*s+1).Prime) →
    (¬ ∃ t : ℕ, t+1 < n ∧ (2*t+3).Prime ∧ (2*t+5).Prime ∧ (2*n+2*t+3).Prime ∧ (2*n+2*t+5).Prime) →
    ∃ a : Fin (2*n) ≃ Fin (2*n), ∀ k, ((a k).val + 1 + ((a (finRotate (2*n) k)).val + 1)).Prime

theorem main : H1 → H2 → OMA.R_arxiv_1804_07104_R1.H2 := by
  intro h1 h2 n hn hp
  by_cases h : ∃ t : ℕ, t+1 < n ∧ (2*t+3).Prime ∧ (2*t+5).Prime ∧ (2*n+2*t+3).Prime ∧ (2*n+2*t+5).Prime
  · obtain ⟨t, ht, p, q, r, s⟩ := h
    exact h1 n t ht p q r s
  · exact h2 n hn hp h
end OMA.R_arxiv_1804_07104_R1_H2_R1
