import Mathlib

/-! # Growth of irreducible triangular partitions (A109037) -/

namespace OMA.S_oeis_a109037


/-- `m` is a triangular number `k(k+1)/2`. -/
def IsTri (m : ℕ) : Prop :=
  ∃ k : ℕ, k * (k + 1) / 2 = m


/-- For the original irreducibility definition even the entire partition
is tested against being a triangular number. -/
def AbsolutelyIrreducible {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ k ∈ p.parts, IsTri k) ∧
  ∀ s : Multiset ℕ, s ≤ p.parts → 2 ≤ s.card → ¬ IsTri s.sum

noncomputable def absoluteCount (n : ℕ) := Nat.card {p : Nat.Partition n // AbsolutelyIrreducible p}


theorem main : (∀ K : ℕ, ∃ N, ∀ n ≥ N, ¬ IsTri n → K ≤ absoluteCount n) ∧
    ∀ K : ℕ, ∃ n, K ≤ absoluteCount n := by
  sorry

end OMA.S_oeis_a109037
