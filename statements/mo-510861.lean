import Mathlib

/-!
# Rank unimodality of generalized crown posets

Source: https://mathoverflow.net/questions/510861 (asked by Elsa F.)

The `k`-crown poset `C_{n,k}` on `2n` elements has minimal elements `v_0, ..., v_{n-1}` and
maximal elements `u_0, ..., u_{n-1}`, where each `u_i` covers `v_i, v_{i+1}, ..., v_{i+k}`
(indices mod `n`). The question states the claim: for `n > 2`, the lattice of order ideals
`J(C_{n,k})` is rank unimodal whenever `n > k^2`.

Formalization notes:
* An order ideal of `C_{n,k}` is determined by its set `A` of minimal elements and its set `B`
  of maximal elements, subject to: if `u_i ∈ B` then `v_{(i+j) mod n} ∈ A` for all `j ≤ k`.
  Its rank in `J(C_{n,k})` is its cardinality `|A| + |B|`.
* `rankCount n k r` is the number of order ideals of rank `r`.
* A sequence `a` on `0, ..., N` is unimodal if there is no `i < j < l ≤ N` with `a j < a i` and
  `a j < a l`.
* `main` is the claim, for all `n > 2` and `k` with `n > k^2`.
-/

namespace OMA.S_mo_510861

open Finset

/-- `(A, B)` describes an order ideal of the `k`-crown poset on `2n` elements. -/
def IsIdeal (n k : ℕ) (p : Finset (Fin n) × Finset (Fin n)) : Prop :=
  ∀ i ∈ p.2, ∀ j ≤ k, ∀ h : 0 < n, (⟨(i.val + j) % n, Nat.mod_lt _ h⟩ : Fin n) ∈ p.1

/-- The number of order ideals of `C_{n,k}` of rank `r`. -/
noncomputable def rankCount (n k r : ℕ) : ℕ := by
  classical
  exact #({p : Finset (Fin n) × Finset (Fin n) | IsIdeal n k p ∧ #p.1 + #p.2 = r} :
    Finset (Finset (Fin n) × Finset (Fin n)))

/-- The rank sequence of `J(C_{n,k})` is unimodal whenever `n > 2` and `n > k^2`. -/
theorem main : ∀ n k : ℕ, 2 < n → k ^ 2 < n →
    ∀ i j l : ℕ, i < j → j < l → l ≤ 2 * n →
      ¬ (rankCount n k j < rankCount n k i ∧ rankCount n k j < rankCount n k l) := by
  sorry

end OMA.S_mo_510861
