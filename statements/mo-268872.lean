import Mathlib

/-!
# Edge-coloring number of a linear hypergraph

Source: https://mathoverflow.net/questions/268872
Credit: @ivillar

Status: open question (MathOverflow, Dominic van der Zypen, 2017-05-03).

A linear hypergraph is a hypergraph $H=(V,E)$ such that $|e|\geq 2$ for all $e\in E$, and
$|e_1\cap e_2|\leq 1$ for all $e_1, e_2\in E$ with $e_1\neq e_2$. An edge coloring of $H$ is a
function $c:E\to \{1,\ldots,n\}$ for some integer $n$ such that whenever $e_1\neq e_2 \in E$
with $e_1\cap e_2 \neq \emptyset$ then $c(e_1)\neq c(e_2)$. The edge coloring number of $H$ is
the smallest positive integer $n$ such that there is an edge coloring $c:E\to \{1,\ldots,n\}$.
$H$ is a near-pencil if there is $v_0$ in $V$ such that
$E = \{\{v_0, v\}: v\in V\setminus \{v_0\}\}\cup \{V\setminus \{v_0\}\}$.

Question. If $H=(V,E)$ is a linear hypergraph such that $|V| = 2n$ for some positive
$n\in\mathbb{N}$ and edge coloring number $|V|$, does this imply that $H$ is a near-pencil?

`main` states that the answer is yes. A disproof is a counterexample.

Formalization notes:
* `V` is a finite type (`|V| = 2n`), the edges form a `Finset` of finite subsets of `V`.
* A colouring is any function `c : Finset V → ℕ` whose values on the edges lie in
  `Finset.Icc 1 k`; only its values on `E` matter, so this is the same as a map
  `E → {1, …, k}`.
* `edgeColoringNumber E` is the least `k > 0` admitting such a colouring (a colouring with
  `|E| + 1` colours always exists, so the set is nonempty).
-/

namespace OMA.S_mo_268872

/-- `E` is a linear hypergraph: every edge has at least two vertices, and two distinct edges
share at most one vertex. -/
def IsLinearHypergraph {V : Type*} [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  (∀ e ∈ E, 2 ≤ e.card) ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- The edge coloring number: the least positive `k` such that some `c` with values in
`{1, …, k}` on the edges gives distinct colours to distinct intersecting edges. -/
noncomputable def edgeColoringNumber {V : Type*} [DecidableEq V] (E : Finset (Finset V)) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ c : Finset V → ℕ, (∀ e ∈ E, c e ∈ Finset.Icc 1 k) ∧
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂}

/-- `E` is a near-pencil: for some `v₀`, the edges are the pairs `{v₀, v}` with `v ≠ v₀`
together with `V \ {v₀}`. -/
def IsNearPencil {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  ∃ v₀ : V, E = (Finset.univ.erase v₀).image (fun v => ({v₀, v} : Finset V)) ∪
    {Finset.univ.erase v₀}

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
    IsLinearHypergraph E → (∃ n : ℕ, 0 < n ∧ Fintype.card V = 2 * n) →
    edgeColoringNumber E = Fintype.card V → IsNearPencil E := by
  sorry

end OMA.S_mo_268872
