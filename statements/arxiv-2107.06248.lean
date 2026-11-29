import Mathlib

/-!
# Abelian sections of the symmetric groups with respect to their index

Source: https://arxiv.org/abs/2107.06248
Credit: @max-otc

Claim: there is an absolute constant α > 0 such that for every k ≥ 3 and every subgroup H of
Sym(k) of index at least 3, |H/[H,H]| ≤ |G:H|^(α / log log |G:H|).
Conventions: Sym(k) is Equiv.Perm (Fin k); H/[H,H] is Abelianization H; logs are natural logs
and the power is a real power.
Not stated here: the conjecture that this bound is best possible for every family of
arbitrarily large finite groups (not precise), and the sharpness for symmetric groups.
-/

namespace OMA.S_arxiv_2107_06248

/-- The bound `|H/[H,H]| ≤ index ^ (α / log log index)` for subgroups of index at least 3
of `Sym(k)`, with `α` independent of `k` and `H`. -/
theorem main : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 3 ≤ k →
    ∀ H : Subgroup (Equiv.Perm (Fin k)), 3 ≤ H.index →
      (Nat.card (Abelianization H) : ℝ) ≤
        (H.index : ℝ) ^ (α / Real.log (Real.log (H.index : ℝ))) := by
  sorry

end OMA.S_arxiv_2107_06248
