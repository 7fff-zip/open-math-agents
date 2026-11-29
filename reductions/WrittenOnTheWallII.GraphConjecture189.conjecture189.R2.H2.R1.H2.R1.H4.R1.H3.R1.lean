import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1

-- Graph 189. Separator and degree decomposition by @ali-hamdan-007.
open SimpleGraph Finset
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7≤G.secondSmallestDegree → 3*G.secondSmallestDegree+3≤Fintype.card V → 4*G.secondSmallestDegree≤Fintype.card V+5 → 3≤G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∃ A B : Finset V, ∃ p q : V, p≠q ∧ cut A B {p,q} ∧ (G.induce (A:Set V)).Connected ∧ (G.induce (B:Set V)).Connected ∧ 2≤A.card ∧ 2≤B.card ∧ ∀C D T,cut C D T → T.card=2 → A.card≤C.card

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7≤G.secondSmallestDegree → 3*G.secondSmallestDegree+3≤Fintype.card V → 4*G.secondSmallestDegree≤Fintype.card V+5 → 3≤G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} → (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected → 2≤A.card → 2≤B.card → (∀C D T,cut C D T → T.card=2 → A.card≤C.card) →
    let com := fun (C : Finset V) => ∃v∈C,∀i∈({p,q}:Finset V),G.Adj v i
    com A → com B → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7≤G.secondSmallestDegree → 3*G.secondSmallestDegree+3≤Fintype.card V → 4*G.secondSmallestDegree≤Fintype.card V+5 → 3≤G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} → (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected → 2≤A.card → 2≤B.card → (∀C D T,cut C D T → T.card=2 → A.card≤C.card) →
    let com := fun (C : Finset V) => ∃v∈C,∀i∈({p,q}:Finset V),G.Adj v i
    ((com A ∧ ¬com B) ∨ (com B ∧ ¬com A)) → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7≤G.secondSmallestDegree → 3*G.secondSmallestDegree+3≤Fintype.card V → 4*G.secondSmallestDegree≤Fintype.card V+5 → 3≤G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∀ (A B : Finset V) (p q : V), p≠q → cut A B {p,q} → (G.induce (A:Set V)).Connected → (G.induce (B:Set V)).Connected → 2≤A.card → 2≤B.card → (∀C D T,cut C D T → T.card=2 → A.card≤C.card) →
    let com := fun (C : Finset V) => ∃v∈C,∀i∈({p,q}:Finset V),G.Adj v i
    ¬com A → ¬com B → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1.H3 := by
  intro select common mixed privatePair V _ _ _ G _ hc point lo big floor minimum conn
  classical
  obtain ⟨A,B,p,q,ne,raw,conA,conB,twoA,twoB,least⟩ := select G hc point lo big floor minimum conn
  let C (X : Finset V) := ∃v∈X,∀i∈({p,q}:Finset V),G.Adj v i
  by_cases a : C A
  · by_cases b : C B
    · exact common G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least a b
    exact mixed G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least (Or.inl ⟨a,b⟩)
  by_cases b : C B
  · exact mixed G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least (Or.inr ⟨b,a⟩)
  exact privatePair G hc point lo big floor minimum conn A B p q ne raw conA conB twoA twoB least a b

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1
