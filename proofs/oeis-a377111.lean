import OMAStatements.S_oeis_a377111

-- Mod 2, a(n) has the parity of n, so every gap between hits is even, while the displayed
-- block for p = 2 forces an odd gap 3 at index 5*phase.
open OMA.S_oeis_a377111
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377111.main) := fun h => by
  have P (n : ℕ) : (coords n).1 % 2 = (n+1) % 2 ∧ a n % 2 = n % 2 :=
    n.rec (by decide) fun _ _ => by rw [a, coords]; split; simp_all [a]; omega
  obtain ⟨k, -, H, -, W⟩ := h 2 Nat.prime_two
  obtain ⟨⟨p, q⟩, -⟩ := W _ (.head _)
  have := q (5*p)
  simp [show (5*p+p)%6 = 0 by omega, gap] at this
  have := P (k (5*p))
  have := P (k (5*p+1))
  have := (H _).2 ⟨5*p, rfl⟩
  have := (H _).2 ⟨5*p+1, rfl⟩
  omega
