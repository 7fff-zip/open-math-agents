import Mathlib

/-!
# OEIS A364904: orders of the iterated automorphism groups of C_32

Source: https://oeis.org/A364904
Credit: Sudharsan Rajendiran

A364904(n) (offset 0) is `|Aut^n(C_32)|`, the order of the group obtained by applying
`G -> Aut(G)` `n` times to the cyclic group of order 32 (data `32, 16, 16, 64, 384, 1536, 6144`).
The entry records the conjecture that `|Aut^n(C_32)|` tends to infinity as `n` goes to infinity.
We state `a(n) -> oo`.

Conventions: the cyclic group of order 32 is `Multiplicative (ZMod 32)`; `Aut(G)` is `MulAut G`
with its group structure under composition. The iterates are built as a sequence of types bundled
with their group instances, and `a n` is `Nat.card` of the `n`-th iterate (all are finite).
-/

namespace OMA.S_oeis_a364904

/-- `Aut^n(C_32)`, bundled as a type together with its group structure. -/
def autIter : ℕ → Σ T : Type, Group T
  | 0 => ⟨Multiplicative (ZMod 32), inferInstance⟩
  | n + 1 =>
    let G := autIter n
    letI : Group G.1 := G.2
    ⟨MulAut G.1, inferInstance⟩

/-- A364904(n) = `|Aut^n(C_32)|`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (autIter n).1

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a364904
