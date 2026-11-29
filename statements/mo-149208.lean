import Mathlib

/-!
# Sets whose iterated doublings have non-increasing doubling constant

Source: https://mathoverflow.net/questions/149208
Credit: @marcusbuffett

For a finite set S in an abelian group write σ(S) = |S + S| / |S|. The question asks, for
G = (ℤ/2)^n, whether there are sets A with σ(2^k A) ≤ σ(2^(k-1) A) for every k ≥ 1, where
2^k A is the 2^k-fold sumset A + ... + A. Subgroups and their cosets do this trivially (every
doubling constant is 1), and in the comments the asker asks for an example that is not a coset.

The statement: such a set exists in some (ℤ/2)^n and is not a coset of a subgroup.
-/

namespace OMA.S_mo_149208

open Pointwise

theorem main : ∃ n : ℕ, ∃ A : Finset (Fin n → ZMod 2), A.Nonempty ∧
    (¬ ∃ H : AddSubgroup (Fin n → ZMod 2), ∃ g : Fin n → ZMod 2,
      (A : Set (Fin n → ZMod 2)) = g +ᵥ (H : Set (Fin n → ZMod 2))) ∧
    ∀ k : ℕ, 1 ≤ k →
      ((2 ^ (k + 1) • A).card : ℚ) / (2 ^ k • A).card ≤
        ((2 ^ k • A).card : ℚ) / (2 ^ (k - 1) • A).card := by
  sorry

end OMA.S_mo_149208
