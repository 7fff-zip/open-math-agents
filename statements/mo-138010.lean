import Mathlib

namespace OMA.S_mo_138010

/-- The value at `x` of the symmetric polynomial
`P_m(x_1, ..., x_n) = ∑_{m_1 + ... + m_n = m} f_{m_1}(x_1) ⋯ f_{m_n}(x_n)`. -/
noncomputable def P (f : ℕ → Polynomial ℤ) (m : ℕ) {n : ℕ} (x : Fin n → ℕ) : ℤ :=
  ∑ k ∈ Finset.Nat.antidiagonalTuple n m, ∏ i, (f (k i)).eval ((x i : ℤ))

/-- The asker's guess: if `f_0 = 1` and some `f_i` is nonconstant, then the values
`P_0, P_1, P_2, ...` at a tuple of positive integers determine the tuple up to order. -/
theorem main :
    ∀ f : ℕ → Polynomial ℤ, f 0 = 1 → (∃ i, 0 < (f i).natDegree) →
      ∀ (n : ℕ) (x y : Fin n → ℕ), (∀ i, 0 < x i) → (∀ i, 0 < y i) →
        (∀ m, P f m x = P f m y) → ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  sorry

end OMA.S_mo_138010
