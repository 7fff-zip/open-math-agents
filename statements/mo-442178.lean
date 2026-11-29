import Mathlib

/-!
# Hamming representation number of a graph

Source: https://mathoverflow.net/questions/442178
Credit: Sudharsan Rajendiran

For `n ≥ k ≥ 1`, the graph `H(n,k)` has vertex set `{0,1}^n`, with distinct `x, y` adjacent iff their
Hamming distance is at most `k`. Every finite simple graph `G` is an induced subgraph of some
`H(n,k)`; `h(G)` is the least `n ≥ 1` such that `G` is isomorphic to an induced subgraph of `H(n,k)`
for some `1 ≤ k ≤ n`. The question asks whether there is `n_0` with `h(G) ≤ |V(G)|` for every finite
simple graph `G` with at least `n_0` vertices. The question has no conjectured answer; we state the
affirmative answer (the one the question is hoping for).

Conventions: a graph with `m` vertices is `G : SimpleGraph (Fin m)` (every finite graph is isomorphic
to one of these); `{0,1}^n` is `Fin n → Bool` with Mathlib's `hammingDist`. Since `h(G)` is a least
element, `h(G) ≤ m` is equivalent to the existence of a representation with some `1 ≤ n ≤ m`. An
induced embedding is an injective vertex map `f` such that distinct `i, j` are adjacent in `G` iff
`hammingDist (f i) (f j) ≤ k`.
-/

namespace OMA.S_mo_442178

/-- `G` is isomorphic to an induced subgraph of the Hamming-type graph `H(n,k)`. -/
def IsInducedHamming {m : ℕ} (G : SimpleGraph (Fin m)) (n k : ℕ) : Prop :=
  ∃ f : Fin m → (Fin n → Bool), Function.Injective f ∧
    ∀ i j : Fin m, i ≠ j → (G.Adj i j ↔ hammingDist (f i) (f j) ≤ k)

/-- `h(G) ≤ N`: some `H(n,k)` with `1 ≤ k ≤ n ≤ N` contains `G` as an induced subgraph. -/
def HammingNumLE {m : ℕ} (G : SimpleGraph (Fin m)) (N : ℕ) : Prop :=
  ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n ≤ N ∧ IsInducedHamming G n k

theorem main :
    ∃ n₀ : ℕ, ∀ m : ℕ, n₀ ≤ m → ∀ G : SimpleGraph (Fin m), HammingNumLE G m := by
  sorry

end OMA.S_mo_442178
