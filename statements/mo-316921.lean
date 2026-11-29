import Mathlib

/-!
# MathOverflow 316921: A new combinatorial problem for finite groups

Source: https://mathoverflow.net/questions/316921
Credit: Sudharsan Rajendiran

Conjecture (Zhi-Wei Sun, 2018). Let `G` be a finite group with `|G| > 1` and let `p(G)` be the
smallest prime factor of `|G|`. If `A ⊆ G` with `0 < |A| = n < p(G) - 1`, then `A` can be written as
`{a_1, ..., a_n}` so that `a_1, a_2^2, ..., a_n^n` are pairwise distinct. (Sun verified it for
`n ≤ 3`, and for `4 ≤ n ≤ 9` for cyclic groups of small order.)

Conventions: an ordering of `A` is an injective `a : Fin n → G` with image `A`; the index `k : Fin n`
stands for `k + 1`, so the condition is injectivity of `k ↦ a k ^ (k + 1)`; `p(G)` is
`(Nat.card G).minFac`.
-/

namespace OMA.S_mo_316921

theorem main :
    ∀ (G : Type) [Group G] [Fintype G], 1 < Fintype.card G → ∀ A : Finset G,
      0 < A.card → A.card + 1 < (Fintype.card G).minFac →
        ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
          Function.Injective (fun k : Fin A.card => a k ^ ((k : ℕ) + 1)) := by
  sorry

end OMA.S_mo_316921
