import Mathlib

/-!
# OEIS A337705: sums of element orders, simple vs soluble groups

Source: https://oeis.org/A337705
Credit: @max-otc

Conjecture: if S is a simple group and G is a soluble group with |S| = |G|, then psi(S) < psi(G), where psi(G) is the sum of the orders of all elements of G.
Conventions: S and G are finite groups. S is taken to be non-abelian simple, because for S cyclic of prime order the group G is also cyclic of that order and the inequality would fail (equality).
Not stated here: the other comments (bounds on psi for noncyclic groups, multiplicativity for coprime orders).
-/

namespace OMA.S_oeis_a337705

/-- The sum of the orders of all elements of a finite group. -/
noncomputable def psi (G : Type) [Group G] [Fintype G] : ℕ := ∑ g : G, orderOf g

/-- For non-abelian simple S and soluble G of the same order, psi S < psi G. -/
theorem main : ∀ (S G : Type) [Group S] [Group G] [Fintype S] [Fintype G],
    IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) → IsSolvable G →
    Fintype.card S = Fintype.card G → psi S < psi G := by
  sorry

end OMA.S_oeis_a337705
