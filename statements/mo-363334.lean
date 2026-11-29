import Mathlib

/-!
# MO 363334: is a group determined by the number of orderings multiplying to the identity?

Source: https://mathoverflow.net/questions/363334
Credit: Sudharsan Rajendiran

For a group `G` and an ordered `n`-tuple `(g_1, …, g_n)` of elements of `G`, let `f_n(g_1, …, g_n)`
be the number of permutations `σ ∈ S_n` with `g_{σ(1)} g_{σ(2)} ⋯ g_{σ(n)} = e`. The question asks
whether the group is determined up to isomorphism by the functions `f_n`: if two group structures
on the same set `G` give rise to the same functions `f_n` for every `n`, must the two groups be
isomorphic? The asker notes the answer is yes for abelian groups, and the comments list many
invariants recoverable from the `f_n` as evidence for a positive answer. The question is open in
the thread; we state the positive answer, for arbitrary groups.

Conventions: the two group structures are `M₁ M₂ : Group G`; `f M n g` counts the permutations
`σ : Equiv.Perm (Fin n)` with `(List.ofFn (g ∘ σ)).prod = 1` computed in `M`; isomorphism is a
multiplicative equivalence between `(G, M₁)` and `(G, M₂)`.
-/

namespace OMA.S_mo_363334

/-- `f M n g`: the number of permutations `σ` of `Fin n` such that `g (σ 0) * ⋯ * g (σ (n-1)) = 1`
in the group structure `M` on `G`. -/
noncomputable def f {G : Type*} (M : Group G) (n : ℕ) (g : Fin n → G) : ℕ := by
  classical
  letI := M
  exact (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (List.ofFn (g ∘ σ)).prod = 1).card

theorem main :
    ∀ (G : Type) (M₁ M₂ : Group G), (∀ (n : ℕ) (g : Fin n → G), f M₁ n g = f M₂ n g) →
      Nonempty (@MulEquiv G G M₁.toMul M₂.toMul) := by
  sorry

end OMA.S_mo_363334
