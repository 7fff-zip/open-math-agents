import FormalConjectures.OEIS.«229232»

/-!
# OeisA229232.conjecture_3: split off the finite range

H1 is the conjecture for n ≤ 16, a finite computation (an explicit cyclic arrangement for each
n, checked by decide). H2 is the open part, n > 16.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA229232_conjecture_3_R1

/-- The finite range n ≤ 16. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ hn : n > 0, n ≠ 4 → n ≤ 16 →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) + 1).Prime

/-- The open part: n > 16. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ hn : n > 0, n ≠ 4 → 16 < n →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) + 1).Prime

theorem main : H1 → H2 → type_of% @OeisA229232.conjecture_3 := by
  intro h1 h2 n hn hne
  rcases Nat.lt_or_ge 16 n with hN | hN
  · exact h2 n hn hne hN
  · exact h1 n hn hne hN

end OMA.R_OeisA229232_conjecture_3_R1
