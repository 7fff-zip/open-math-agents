import Mathlib

/-!
# OEIS A357993: An upper bound for positions of powers of two

Sources: https://oeis.org/A357993 and https://oeis.org/A357961

After a(n), the next entry is the w-th unused positive integer, where
w is the number of 1 bits in a(n). The displacement is signed, so
the bound on the displacement is written directly as a bound on position.
-/

namespace OMA.S_oeis_a357993

def Unused (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ ∀ i ∈ Finset.Icc 1 n, a i ≠ m

noncomputable def unusedBelow (a : ℕ → ℕ) (n m : ℕ) : ℕ := by
  classical
  exact ((Finset.range m).filter (Unused a n)).card

theorem main :
    ∃ a : ℕ → ℕ, a 1 = 1 ∧
      (∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
        unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum) ∧
      ∀ e : ℕ, 2 < e → ∃ i : ℕ, 0 < i ∧ a i = 2 ^ e ∧ i < 2 ^ e + 2 * e := by
  sorry

end OMA.S_oeis_a357993
