import Mathlib

/-!
# Every natural number is the height of a cyclotomic polynomial

Source: arXiv:1910.01039
Credit: @jarrettbranch

Let `A(n)` be the height of the `n`-th cyclotomic polynomial, its maximum coefficient in absolute
value. The paper conjectures *that every natural number can arise as value of A(n)*, and *that every
natural number occurs as maximum coefficient of some cyclotomic polynomial*.

Conventions:
* Natural numbers here are `m ≥ 1` (`A(n) ≥ 1` always, as `Φ_n` is monic); `n ≥ 1`.
* The maximum coefficient is the largest of the coefficients of `Φ_n`; since it is `≥ 1`, it is
  computed as the maximum of their positive parts `Int.toNat`.
* `main` states both conjectures, as a conjunction.
-/

namespace OMA.S_arxiv_1910_01039

open Polynomial

/-- The height `A(n)` of `Φ_n`. -/
noncomputable def A (n : ℕ) : ℕ :=
  (Finset.range ((cyclotomic n ℤ).natDegree + 1)).sup fun i => ((cyclotomic n ℤ).coeff i).natAbs

/-- The maximum coefficient of `Φ_n`. -/
noncomputable def B (n : ℕ) : ℕ :=
  (Finset.range ((cyclotomic n ℤ).natDegree + 1)).sup fun i => ((cyclotomic n ℤ).coeff i).toNat

/-- The two conjectures of arXiv:1910.01039. -/
theorem main : (∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ A n = m) ∧
    (∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ B n = m) := by
  sorry

end OMA.S_arxiv_1910_01039
