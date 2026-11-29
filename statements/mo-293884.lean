import Mathlib

/-!
# MathOverflow 293884: the conjecture `2^τ(G) ≤ A(n, g(G))`

Source: https://mathoverflow.net/questions/293884
Credit: Sudharsan Rajendiran

For a directed graph `G` of order `n`, let `τ(G)` be the minimum size of a vertex set `I` such that
`G ∖ I` is acyclic (a minimum feedback vertex set), let `g(G)` be the girth of `G` (the minimum
length of a directed cycle, with `g(G) = n + 1` if `G` is acyclic), and let `A(n, d)` be the maximum
size of a set `X ⊆ {0,1}^n` whose distinct elements have pairwise Hamming distance at least `d`.
The conjecture presented in the question (from a course on finite dynamical systems) is that
`2^τ(G) ≤ A(n, g(G))` for every directed graph `G` of order `n`.

Conventions: a directed graph of order `n` is a `Digraph (Fin n)` (loops allowed, as in the
interaction graphs of finite dynamical systems; a loop is a cycle of length `1`). A directed cycle
of length `k ≥ 1` is given by `c : ℕ → Fin n` injective on `0, ..., k-1` with an arc from `c i` to
`c ((i+1) % k)` for every `i < k`. Words of `{0,1}^n` are functions `Fin n → Bool` and the Hamming
distance is Mathlib's `hammingDist`.
-/

namespace OMA.S_mo_293884

/-- `c` traces a directed cycle of length `k` in `G` avoiding the vertex set `I`. -/
def IsCycleAvoiding {n : ℕ} (G : Digraph (Fin n)) (I : Set (Fin n)) (k : ℕ) (c : ℕ → Fin n) :
    Prop :=
  0 < k ∧ (∀ i < k, ∀ j < k, c i = c j → i = j) ∧ (∀ i < k, c i ∉ I) ∧
    ∀ i < k, G.Adj (c i) (c ((i + 1) % k))

/-- `G` minus the vertex set `I` is acyclic. -/
def AcyclicOff {n : ℕ} (G : Digraph (Fin n)) (I : Set (Fin n)) : Prop :=
  ∀ k c, ¬ IsCycleAvoiding G I k c

/-- `τ(G)`: the minimum size of a feedback vertex set of `G`. -/
noncomputable def tau {n : ℕ} (G : Digraph (Fin n)) : ℕ :=
  sInf {m | ∃ I : Finset (Fin n), I.card = m ∧ AcyclicOff G (I : Set (Fin n))}

/-- `g(G)`: the girth of `G` (minimum directed cycle length), or `n + 1` if `G` is acyclic. -/
noncomputable def girth {n : ℕ} (G : Digraph (Fin n)) : ℕ := by
  classical
  exact if AcyclicOff G ∅ then n + 1 else sInf {k | ∃ c, IsCycleAvoiding G ∅ k c}

/-- `A(n, d)`: the maximum size of a binary code of length `n` with minimum distance at least `d`. -/
noncomputable def A (n d : ℕ) : ℕ :=
  sSup {m | ∃ X : Finset (Fin n → Bool), X.card = m ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → d ≤ hammingDist x y}

theorem main : ∀ (n : ℕ) (G : Digraph (Fin n)), 2 ^ tau G ≤ A n (girth G) := by
  sorry

end OMA.S_mo_293884
