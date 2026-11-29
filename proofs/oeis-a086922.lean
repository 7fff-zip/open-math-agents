import OMAStatements.S_oeis_a086922
import Mathlib

/-!
Disproof. The `k = 4` row fails at `n = 3`. Its right-hand side has the factor `n - 3`, so it is
`0` there. But the idempotent matrix
```
1 1 0
0 0 0
1 1 0
```
has exactly four ones. (A direct enumeration gives `m 3 4 = 12`; the stated `k = 4` and
`k = 5` formulas appear to be shifted by one in `n`.)
-/

namespace OMA.P086922

open OMA.S_oeis_a086922

/-- The witness: rows `(1,1,0)`, `(0,0,0)`, `(1,1,0)`. -/
def W : Fin 3 → Fin 3 → Bool := ![![true, true, false], ![false, false, false], ![true, true, false]]

lemma W_ones : ones W = 4 := by decide

lemma W_idem : toMatrix W * toMatrix W = toMatrix W := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, W, Matrix.mul_apply, Fin.sum_univ_three]

lemma m_pos : 0 < m 3 4 := by
  have : Nonempty {A : Fin 3 → Fin 3 → Bool // ones A = 4 ∧ toMatrix A * toMatrix A = toMatrix A} :=
    ⟨⟨W, W_ones, W_idem⟩⟩
  exact Nat.card_pos

end OMA.P086922

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086922.main) := by
  intro h
  have h4 := (h 3 (by norm_num)).2.2.2.2.1
  norm_num at h4
  have := OMA.P086922.m_pos
  omega
