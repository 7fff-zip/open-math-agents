import FormalConjectures.ErdosProblems.«155»

/-!
# Erdős Problem 155: split off the shift k = 1

For k = 1 the inequality F(N + 1) ≤ F(N) + 1 holds for every N: deleting N + 1 from a largest
Sidon subset of {1, …, N + 1} leaves a Sidon subset of {1, …, N}. H1 records this case; H2 is
the open part, k ≥ 2.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos155_erdos_155_R1

open Filter Erdos155

/-- The inequality for the shift k = 1. -/
def H1 : Prop := ∀ k ≥ 1, k ≤ 1 → ∀ᶠ N in atTop, F (N + k) ≤ F N + 1

/-- The inequality for every shift k ≥ 2. -/
def H2 : Prop := ∀ k ≥ 2, ∀ᶠ N in atTop, F (N + k) ≤ F N + 1

theorem main : H1 → H2 → type_of% @Erdos155.erdos_155 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 2 with h | h
  · exact h1 k hk (by omega)
  · exact h2 k h

end OMA.R_Erdos155_erdos_155_R1
