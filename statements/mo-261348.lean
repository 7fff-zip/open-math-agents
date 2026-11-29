import Mathlib

/-!
# Hypergraphs with edge coloring number equalling number of vertices

Source: https://mathoverflow.net/questions/261348
Credit: @ivillar

Status: open question (MathOverflow, Dominic van der Zypen, 2017-02-04).

A linear hypergraph is a pair $\pi=(\{1,\ldots,n\}, L)$ where $n\geq 2$ and
$L\subseteq {\cal P}(\{1,\ldots,n\})$ satisfies: $|e|\geq 2$ for $e\in L$, and
$|e_1\cap e_2|\leq 1$ for $e_1\neq e_2 \in L$. The graph $G_\pi$ has vertex set $L$, two
distinct members of $L$ being adjacent when they intersect. The only examples of a linear
hypergraph with $\chi(G_\pi) = n$ known to the asker are:
(1) near-pencils: for some $j^*$, $L$ consists of the pairs $\{j^*,x\}$ ($x\neq j^*$) together
with $\{1,\ldots,n\}\setminus \{j^*\}$;
(2) the line graph of $K_n$, i.e. $L$ is the set of all two-element subsets;
(3) projective planes.
Are there any other examples of a linear hypergraph with $\chi(G_\pi) = n$?

`main` states that the answer is yes: some linear hypergraph with $\chi(G_\pi) = n$ is none
of (1), (2), (3). A disproof shows that every such hypergraph is of one of the three kinds.

Formalization notes:
* The vertex set $\{1,\ldots,n\}$ is `Fin n`; `L` is a `Finset` of subsets of `Fin n`.
* $\chi(G_\pi)$ is Mathlib's `SimpleGraph.chromaticNumber` (in `ℕ∞`) of `assocGraph L`, the
  graph `SimpleGraph.fromRel` of the intersection relation on the members of `L`.
* A projective plane is a linear space in which every two distinct points lie on exactly one
  line, every two distinct lines meet in exactly one point, and some four distinct points have
  no three on a line (each line contains at most two of them).
-/

namespace OMA.S_mo_261348

/-- `L` is a linear hypergraph: every member has at least two points, and two distinct
members share at most one point. -/
def IsLinearHypergraph {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ L, 2 ≤ e.card) ∧ ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- The graph `G_π`: vertices are the members of `L`, two distinct members being adjacent when
they intersect. -/
def assocGraph {n : ℕ} (L : Finset (Finset (Fin n))) : SimpleGraph L :=
  SimpleGraph.fromRel fun e₁ e₂ => ((e₁ : Finset (Fin n)) ∩ e₂).Nonempty

/-- Example (1): a near-pencil. -/
def IsNearPencil {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  ∃ j : Fin n, L = (Finset.univ.erase j).image (fun x => ({j, x} : Finset (Fin n))) ∪
    {Finset.univ.erase j}

/-- Example (2): all two-element subsets (the line graph of `K_n`). -/
def IsAllPairs {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  L = Finset.univ.filter (fun e => e.card = 2)

/-- Example (3): a projective plane. -/
def IsProjectivePlane {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  (∀ a b : Fin n, a ≠ b → ∃! e, e ∈ L ∧ a ∈ e ∧ b ∈ e) ∧
  (∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → (e₁ ∩ e₂).card = 1) ∧
  ∃ a b c d : Fin n, ({a, b, c, d} : Finset (Fin n)).card = 4 ∧
    ∀ e ∈ L, (({a, b, c, d} : Finset (Fin n)) ∩ e).card ≤ 2

theorem main : ∃ n : ℕ, 2 ≤ n ∧ ∃ L : Finset (Finset (Fin n)), IsLinearHypergraph L ∧
    (assocGraph L).chromaticNumber = n ∧
    ¬ IsNearPencil L ∧ ¬ IsAllPairs L ∧ ¬ IsProjectivePlane L := by
  sorry

end OMA.S_mo_261348
