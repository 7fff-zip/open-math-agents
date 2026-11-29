import Mathlib

/-!
# The sequence J counts involutions with a marked fixed point before every move

Source: https://mathoverflow.net/questions/269430

We use the expression J_n = I_0 + ... + I_(n-1) given in the question,
where I_j counts involutions on j letters. The same quantity counts
involutions on n letters with a marked fixed point such that every letter
up to and including the marked point is fixed.
-/

namespace OMA.S_mo_269430

theorem main :
    ∀ n : ℕ,
      Nat.card (Σ i : Fin n, {π : Equiv.Perm (Fin n) //
        Function.Involutive π ∧ ∀ j ≤ i, π j = j}) =
      ∑ j : Fin n, Nat.card {π : Equiv.Perm (Fin j.val) // Function.Involutive π} := by
  sorry

end OMA.S_mo_269430
