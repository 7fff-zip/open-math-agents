import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Nat.Lattice

/-!
# Carter Payne homomorphisms and reduced expressions

Source: https://mathoverflow.net/questions/356878

Given a reduced expression `y = s_1 s_2 ⋯ s_ℓ` in a Weyl group, the question asks when deleting
one letter `s_k` leaves a reduced expression of length `ℓ - 1`. The asker suspects that this
happens if and only if `s_k` is the first or the last occurrence of that generator in the
expression, and says this can be proved in type `A`.

Stated here is that claim in type `A`: the symmetric group on `n + 1` points with its Coxeter
generators, the adjacent transpositions `s_i = (i, i+1)`. A word is a list of generator indices,
its length function is the least number of generators whose product is the given permutation,
and a word is reduced when its length equals that minimum. The claim says: for every reduced
word `y` and every position `k`, the word with the letter at `k` deleted is reduced if and only
if no earlier letter of `y` equals the letter at `k`, or no later letter does.
-/

namespace OMA.S_mo_356878

/-- The Coxeter generator `s_i = (i, i+1)` of the symmetric group on `n + 1` points. -/
def gen (n : ℕ) (i : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i.castSucc i.succ

/-- The permutation represented by a word in the generators. -/
def wordProd (n : ℕ) (l : List (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (l.map (gen n)).prod

/-- The Coxeter length: the least length of a word representing `w`. -/
noncomputable def coxLength (n : ℕ) (w : Equiv.Perm (Fin (n + 1))) : ℕ :=
  sInf {m | ∃ l : List (Fin n), l.length = m ∧ wordProd n l = w}

/-- A word is reduced when no shorter word represents the same permutation. -/
def IsReducedWord (n : ℕ) (l : List (Fin n)) : Prop :=
  coxLength n (wordProd n l) = l.length

theorem main :
    ∀ (n : ℕ) (y : List (Fin n)), IsReducedWord n y →
      ∀ (k : ℕ) (hk : k < y.length),
        (IsReducedWord n (y.eraseIdx k) ↔
          ((∀ (j : ℕ) (hj : j < y.length), j < k → y[j] ≠ y[k]) ∨
            (∀ (j : ℕ) (hj : j < y.length), k < j → y[j] ≠ y[k]))) := by
  sorry

end OMA.S_mo_356878
