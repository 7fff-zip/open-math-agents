import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1

-- Graph 189. Separator and degree decomposition by @ali-hamdan-007.
open SimpleGraph Finset
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    G.secondSmallestDegree≤5 → 3*G.secondSmallestDegree+3≤Fintype.card V → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    G.secondSmallestDegree=6 → 21≤Fintype.card V → ∃ a b, ∃ r : G.Walk a b, r.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1.H1 := by
  intro low six V _ _ _ G _ hc point degree large _
  by_cases first : G.secondSmallestDegree≤5
  · exact low G hc point first large
  exact six G hc point (by omega) (by omega)

end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H1_R1
