import Mathlib

/-! # Irreducible square partitions at nonsquare indices (A109035) -/

namespace OMA.S_oeis_a109035

/-- For the original irreducibility definition even the entire partition
is tested against being a square. -/
def AbsolutelyIrreducible {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ k ∈ p.parts, IsSquare k) ∧
  ∀ s : Multiset ℕ, s ≤ p.parts → 2 ≤ s.card → ¬ IsSquare s.sum

noncomputable def absoluteCount (n : ℕ) := Nat.card {p : Nat.Partition n // AbsolutelyIrreducible p}


theorem main : ∀ K : ℕ, ∃ N, ∀ n ≥ N, ¬ IsSquare n → K ≤ absoluteCount n := by
  sorry

end OMA.S_oeis_a109035
