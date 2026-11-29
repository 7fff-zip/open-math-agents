import Mathlib

/-!
# Generalisations of Petersen's 2-factor theorem?

Source: https://mathoverflow.net/questions/131930
Credit: @xor2k

The question (MathOverflow 131930) reads:
  Petersen's 2-Factor Theorem (1891): A $(2r)$-regular graph can be decomposed into $r$
  edge-disjoint $2$-factors.
  [...]
  Question: How can Petersen's 2-Factor Theorem be extended e.g. to include non-regular graphs or
  regular graphs of odd degree?
  Perhaps any graph contains $\lfloor d/2 \rfloor$ edge-disjoint $2$-factors, where $d$ is the
  minimum degree?

What is stated: the precise guess of the last quoted sentence, for every finite simple graph. The
open-ended question how the theorem can be extended is not a precise claim and is not stated.

Conventions:
* A graph is a finite simple graph `G` on the vertex set `Fin n` (any `n`, also `n = 0`), and
  `G.minDegree` is Mathlib's minimum degree (it is `0` for the empty vertex set).
* A 2-factor of `G` is a spanning 2-regular subgraph: a simple graph `H ≤ G` on the same vertex set
  in which every vertex has exactly two neighbours.
* The 2-factors `F 0, ..., F (⌊d/2⌋ - 1)` are edge-disjoint when no edge lies in two of them:
  `Disjoint (F i) (F j)` in the lattice of simple graphs for `i ≠ j`.
-/

namespace OMA.S_mo_131930

/-- `H` is 2-regular on all vertices: every vertex has exactly two neighbours in `H`. -/
def IsTwoFactor {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, (H.neighborSet v).ncard = 2

/-- The guess of the question: every finite graph of minimum degree `d` contains `⌊d/2⌋`
edge-disjoint 2-factors. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ∃ F : Fin (G.minDegree / 2) → SimpleGraph (Fin n),
      (∀ i, F i ≤ G ∧ IsTwoFactor (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j)) := by
  sorry

end OMA.S_mo_131930
