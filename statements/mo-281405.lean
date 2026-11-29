import Mathlib

namespace OMA.S_mo_281405

/-- The Coxeter length of a permutation of `{0, ..., m - 1}`: its number of inversions. -/
def length {m : ℕ} (v : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ v p.2 < v p.1)).card

/-- The simple transposition exchanging the values `i` and `i + 1`. -/
def s {n : ℕ} (i : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i.castSucc i.succ

/-- A permutation `v` of `n + 1` letters has at most one successor `s v` (with `s` a simple
transposition multiplied from the left and `ℓ(s v) = ℓ(v) + 1`) exactly when at most one value
`i` appears before the value `i + 1` in `v`, that is, `v⁻¹ i < v⁻¹ (i + 1)`. -/
theorem main :
    ∀ (n : ℕ) (v : Equiv.Perm (Fin (n + 1))),
      (∃ w : Equiv.Perm (Fin (n + 1)),
          ∀ i : Fin n, length (s i * v) = length v + 1 → w = s i * v) ↔
        (Finset.univ.filter (fun i : Fin n => v⁻¹ i.castSucc < v⁻¹ i.succ)).card ≤ 1 := by
  sorry

end OMA.S_mo_281405
