import OMAStatements.S_oeis_a089610

-- Eventual strict increase gives a (N + k) >= k, but primes in (n^2, n^2 + n] are odd, so a n <= n / 2 + 1
-- (p -> (p - n^2) / 2 is injective on them); k = N + 4 contradicts this.
open Finset OMA.S_oeis_a089610 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089610.main) := fun ⟨_, ⟨N, hN⟩, _⟩ => by
  have g (k : ℕ) : k ≤ a (N + k) := by
    induction k with
    | zero => simp
    | succ k ih => have := hN (N + k) (by omega); rw [← add_assoc]; omega
  have b (n : ℕ) (hn : 2 ≤ n) : a n ≤ n / 2 + 1 := by
    have : 2 < n ^ 2 := by nlinarith
    refine (card_le_card_of_injOn (fun p => (p - n ^ 2) / 2) (t := range (n / 2 + 1)) ?_ ?_).trans (by simp)
    · intro p hp; simp at hp ⊢; omega
    · intro p hp q hq e; simp at hp hq e; have := hp.2.eq_two_or_odd; have := hq.2.eq_two_or_odd; omega
  have := g (N + 4); have := b (N + (N + 4)) (by omega); omega
