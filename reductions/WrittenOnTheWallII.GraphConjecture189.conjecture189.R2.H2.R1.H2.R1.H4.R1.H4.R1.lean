import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1

-- Graph 189. High-order separator arguments integrated by @ali-hamdan-007.
open SimpleGraph Finset
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1

/-- At connectivity three, large order forces the separator population contradiction. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1 + G.secondSmallestDegree) →
    22≤G.secondSmallestDegree → 5*G.secondSmallestDegree-4≤Fintype.card V → G.vertexConnectivity=3 → ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- A hypothetical counterexample at connectivity four or five satisfies the sharp critical-order floor. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1 + G.secondSmallestDegree) →
    22≤G.secondSmallestDegree → (G.vertexConnectivity=4 ∨ G.vertexConnectivity=5) → ¬(∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) →
    (G.vertexConnectivity=4 → (6*G.secondSmallestDegree≤Fintype.card V+20 ∧ (24≤G.secondSmallestDegree → 6*G.secondSmallestDegree≤Fintype.card V+19))) ∧ (G.vertexConnectivity=5 → 7*G.secondSmallestDegree≤Fintype.card V+31)

/-- Rule out the four-cut population and width ranges above the critical-order floor. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1 + G.secondSmallestDegree) →
    22≤G.secondSmallestDegree → G.vertexConnectivity=4 → (6*G.secondSmallestDegree≤Fintype.card V+20 ∧ (24≤G.secondSmallestDegree → 6*G.secondSmallestDegree≤Fintype.card V+19)) → ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- At connectivity at least five use the five-cut floor and the linked-cycle order bounds. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    (∀ x, G.distEven x ≤ 1 + G.secondSmallestDegree) →
    22≤G.secondSmallestDegree → 5≤G.vertexConnectivity → (G.vertexConnectivity=5 → 7*G.secondSmallestDegree≤Fintype.card V+31) → ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1.H4 := by
  intro three floor four five V _ _ _ G _ hc cap k n s
  by_cases t : G.vertexConnectivity=3
  · exact three G hc cap k n t
  by_contra bad
  by_cases f : G.vertexConnectivity=4
  · exact bad (four G hc cap k f ((floor G hc cap k (Or.inl f) bad).1 f))
  exact bad (five G hc cap k (by omega) (fun e => (floor G hc cap k (Or.inr e) bad).2 e))

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1
