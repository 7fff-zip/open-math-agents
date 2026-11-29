import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the repeated-vertex error in cyclic adjacency tuples

Source: https://mathoverflow.net/questions/417824.

A labelled cyclic tuple encodes a closed walk with a distinguished start.
The trace of the adjacency matrix power counts these tuples. Injective cyclic
tuples are the labelled cycle copies. Dividing both counts by the number of
unrestricted tuples gives the usual error bound of order one over the number
of vertices for a fixed length. The statement works for both parities.
-/

namespace OMA.S_mo_417824

def CyclicTuple {V : Type} (G : SimpleGraph V) (k : ℕ) :=
  {f : Fin (k + 1) → V // ∀ i : Fin (k + 1), G.Adj (f i) (f (i + 1))}

def InjectiveTuple {V : Type} (G : SimpleGraph V) (k : ℕ) :=
  {f : CyclicTuple G k // Function.Injective f.val}

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
      Nat.card (CyclicTuple G k) - Nat.card (InjectiveTuple G k) ≤
        ((k + 1) * (k + 1)) * (Fintype.card V)^k := by
  sorry

end OMA.S_mo_417824

