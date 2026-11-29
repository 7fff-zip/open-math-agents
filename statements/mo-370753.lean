import Mathlib

/-!
# Allocating ants to disjoint paths by a deadline
Source: https://mathoverflow.net/questions/370753

The paths are already given and internally vertex-disjoint. The common source
and sink can hold multiple ants. Starting one ant per step on a path of
length L, the last of a positive number k arrives at time L + k - 1.
-/

namespace OMA.S_mo_370753

theorem main : ∀ (m ants deadline : ℕ) (length : Fin m → ℕ), (∀ i, 0 < length i) →
    ((∃ count : Fin m → ℕ, (∑ i, count i) = ants ∧
      ∀ i, 0 < count i → length i + count i - 1 ≤ deadline) ↔
    ants ≤ ∑ i, (deadline + 1 - length i)) := by sorry

end OMA.S_mo_370753
