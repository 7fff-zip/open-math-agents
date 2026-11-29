import Mathlib

/-!
# OEIS A384728: shuffle square roots of the prefixes of 001100110011...

Source: https://oeis.org/A384728
Credit: Sudharsan Rajendiran

A shuffle square is a word obtained by shuffling two copies of the same word (its root), keeping the
order of the letters from each copy. A384728(n) is the number of distinct shuffle square roots of the
prefix of length `2n` of the infinite word `001100110011...`. The entry conjectures that there are
infinitely many `n` such that, among all shuffle squares of length `2n`, this prefix has the greatest
number of distinct shuffle square roots. We state this for binary words (the setting of the entry,
which compares with all binary words of the same length): for infinitely many `n`, no binary word of
length `2n` has more distinct shuffle square roots than the prefix (ties allowed).

Conventions: words of length `m` over `{0,1}` are `Fin m → Fin 2`. A word `u` of length `n` is a
shuffle square root of `w` of length `2n` if the positions of `w` split into two disjoint sets `S`, `T`
of size `n` such that `w` read along `S` in increasing order is `u`, and likewise along `T`
(`Finset.orderEmbOfFin` lists a finset in increasing order). The prefix is `i ↦ (i / 2) % 2`.
-/

namespace OMA.S_oeis_a384728

/-- `u` is a shuffle square root of `w`. -/
def IsRoot {n : ℕ} (w : Fin (2 * n) → Fin 2) (u : Fin n → Fin 2) : Prop :=
  ∃ (S T : Finset (Fin (2 * n))) (hS : S.card = n) (hT : T.card = n), Disjoint S T ∧
    (∀ i, w (S.orderEmbOfFin hS i) = u i) ∧ (∀ i, w (T.orderEmbOfFin hT i) = u i)

/-- The number of distinct shuffle square roots of `w`. -/
noncomputable def numRoots {n : ℕ} (w : Fin (2 * n) → Fin 2) : ℕ :=
  Set.ncard {u : Fin n → Fin 2 | IsRoot w u}

/-- The prefix of length `2n` of `001100110011...`. -/
def pre (n : ℕ) : Fin (2 * n) → Fin 2 := fun i => if (i.val / 2) % 2 = 0 then 0 else 1

/-- A384728(n). -/
noncomputable def a (n : ℕ) : ℕ := numRoots (pre n)

theorem main :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ ∀ w : Fin (2 * n) → Fin 2, numRoots w ≤ a n} := by
  sorry

end OMA.S_oeis_a384728
