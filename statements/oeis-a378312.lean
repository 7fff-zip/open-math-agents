import Mathlib

/-!
# Cyclic edge cuts in the n-Moebius ladder vs the n-prism graph (OEIS A378312 / A378311)

Source: https://oeis.org/A378312

Credit: @max-otc

Claim: for n ≥ 3, a(n) = A378311(n) - 1, where a(n) counts cyclic edge cuts of the n-Moebius ladder and A378311(n) counts them for the n-prism graph.
Conventions: a cyclic edge cut is taken to be a bond, i.e. the set of edges between S and its complement, where both induced subgraphs are connected and both contain a cycle. Cuts are counted via unordered vertex partitions (ordered count divided by 2). The Moebius ladder has vertex set ZMod (2n) with i ~ i±1 and i ~ i+n. The prism has vertex set ZMod n × Fin 2.
Not stated here: the generating functions given by Howroyd.
-/

namespace OMA.S_oeis_a378312

/-- Number of cyclic edge cuts of a graph: unordered partitions into two connected parts, each containing a cycle. -/
noncomputable def cyclicCutCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {S : Set V | (G.induce S).Connected ∧ (G.induce Sᶜ).Connected ∧
    ¬ (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).IsAcyclic}.ncard / 2

/-- The n-Moebius ladder graph on ZMod (2n). -/
def moebius (n : ℕ) : SimpleGraph (ZMod (2 * n)) :=
  SimpleGraph.fromRel (fun a b => b = a + 1 ∨ b = a + (n : ZMod (2 * n)))

/-- The n-prism graph on ZMod n × Fin 2. -/
def prism (n : ℕ) : SimpleGraph (ZMod n × Fin 2) :=
  SimpleGraph.fromRel (fun a b => (b.2 = a.2 ∧ b.1 = a.1 + 1) ∨ (b.1 = a.1 ∧ b.2 ≠ a.2))

theorem main : ∀ n : ℕ, 3 ≤ n → cyclicCutCount (moebius n) = cyclicCutCount (prism n) - 1 := by
  sorry

end OMA.S_oeis_a378312
