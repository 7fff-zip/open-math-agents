import Mathlib

/-!
# Common basis property

Source: https://mathoverflow.net/questions/395531/common-basis-property
Credit: @xor2k

The question (MathOverflow 395531) reads, in full:
  Let F be a field and let $U_1, \ldots, U_k$ be subspaces of $F^n$. Say that $U_1, \ldots, U_k$
  has a common basis if there is a basis $b_1,\ldots,b_n$ of $F^n$ such that each $U_i$ is a span
  of some subset of $\{b_1,\ldots,b_n\}$. Suppose $V_1,\ldots,V_p$ and $W_1,\ldots,W_q$ are
  subspaces such that:
  For all $i$, $V_1,\ldots,V_p,W_i$ has a common basis.
  $W_1 < W_2< \ldots < W_q$.
  Is it true that $V_1,\ldots,V_p, W_1,\ldots,W_q$ has a common basis?

What is stated: the answer YES to the only question of the post, for every field F and all
n, p and q >= 1: `main` is the assertion that V_1, ..., V_p, W_1, ..., W_q has a common basis.

Where it is settled: the page has no answer post. Before formalizing, the claim was tested by
exhaustive search (a family U_1, ..., U_k has a common basis iff the numbers
dim(U_S) - dim(sum of the U_T, T strictly containing S), U_S the intersection of the U_i with i in S,
add up to n over all subsets S): no counterexample in F_2^3, F_3^3, F_2^4 for
(p, q) = (2,2), (2,3), (3,2), (3,3), (4,2), nor in F_3^4 for (p, q) = (2,2), (2,3), (3,2);
the same search finds failures at once when the chain condition is dropped.

Reading choices:
* F^n is `Fin n → F`, for any field `F` and any `n : ℕ` (n = 0 allowed).
* A basis b_1, ..., b_n of F^n is a `Module.Basis (Fin n) F (Fin n → F)`. A subset of
  {b_1, ..., b_n} is the image `b '' S` of a set `S` of indices (every subset of the set of basis
  vectors has this form); the span of the empty subset is the zero subspace.
* `HasCommonBasis` takes the set of the subspaces of the family: the property does not depend on
  the order or on repetitions. The family V_1, ..., V_p, W_i is `insert (W i) (Set.range V)`, the
  family V_1, ..., V_p, W_1, ..., W_q is `Set.range V ∪ Set.range W`.
* W_1 < W_2 < ... < W_q is strict inclusion of consecutive subspaces, stated as `StrictMono W` for
  `W : Fin q → Submodule F (Fin n → F)` (equivalent, since inclusion is transitive).
* q >= 1 (`0 < q`) is assumed, as the list W_1, ..., W_q suggests: for q = 0 the first hypothesis
  is empty and the claim would say that every finite family of subspaces has a common basis, which
  is false (three distinct lines in a plane). p is arbitrary (p = 0 allowed).
-/

namespace OMA.S_mo_395531

/-- The subspaces in `𝒰` have a common basis: there is a basis `b_1, ..., b_n` of `F^n` such
that each member of `𝒰` is the span of some subset of `{b_1, ..., b_n}`. -/
def HasCommonBasis {F : Type*} [Field F] {n : ℕ} (𝒰 : Set (Submodule F (Fin n → F))) : Prop :=
  ∃ b : Module.Basis (Fin n) F (Fin n → F),
    ∀ U ∈ 𝒰, ∃ S : Set (Fin n), U = Submodule.span F (b '' S)

/-- If `W_1 < W_2 < ... < W_q` (`q ≥ 1`) and for every `i` the family `V_1, ..., V_p, W_i` has a
common basis, then `V_1, ..., V_p, W_1, ..., W_q` has a common basis. -/
theorem main : ∀ {F : Type*} [Field F] {n p q : ℕ}, 0 < q →
    ∀ (V : Fin p → Submodule F (Fin n → F)) (W : Fin q → Submodule F (Fin n → F)),
      (∀ i : Fin q, HasCommonBasis (insert (W i) (Set.range V))) →
      StrictMono W →
      HasCommonBasis (Set.range V ∪ Set.range W) := by
  sorry

end OMA.S_mo_395531
