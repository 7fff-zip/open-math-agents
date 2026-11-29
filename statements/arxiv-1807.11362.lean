import Mathlib

namespace OMA.S_arxiv_1807_11362

/-- Directed adjacency, including loops, in D(q;m,n). -/
def arc {K : Type} [Field K] (m n : ℕ) (x y : K × K) : Prop :=
  x.2 + y.2 = x.1 ^ m * y.1 ^ n

theorem main : ∀ (K : Type) [Field K] [Fintype K] (m₁ n₁ m₂ n₂ : ℕ),
    let N := Fintype.card K - 1
    m₁ ∈ Set.Icc 1 N → n₁ ∈ Set.Icc 1 N →
    m₂ ∈ Set.Icc 1 N → n₂ ∈ Set.Icc 1 N →
    ((∃ f : K × K ≃ K × K, ∀ x y, arc m₁ n₁ x y ↔ arc m₂ n₂ (f x) (f y)) ↔
      ∃ k : Fin N, Nat.Coprime k.val N ∧
        m₂ ≡ k.val * m₁ [MOD N] ∧ n₂ ≡ k.val * n₁ [MOD N]) := by sorry

end OMA.S_arxiv_1807_11362
