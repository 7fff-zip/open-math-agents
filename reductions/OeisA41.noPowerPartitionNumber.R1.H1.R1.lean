import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1

-- Reduction OeisA41.noPowerPartitionNumber.R1.H1.R1 of step OeisA41.noPowerPartitionNumber.R1.H1
-- Credit: @prathameshnium

/-!
# Square partition numbers: a kernel-checkable initial range, and the open rest

`H1` of `OeisA41.noPowerPartitionNumber.R1` asks that no partition number is a perfect square.
This splits it at `k = 5000`.

* `H1`: the indices `k ≤ 5000`. A finite statement. All `p(k)` with `k ≤ 5000` are coefficients of
  `1 / (pentagonal series)`, so one kernel-checked Kronecker substitution (an inverse modulo a power
  of two) computes all of them at once, and each is then compared with its integer square root.
* `H2`: the indices `k > 5000`. This stays open.
-/

namespace OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 5000 → ¬ ∃ b : ℕ, 1 < b ∧ b ^ 2 = Nat.partitionNumber k

/-- The open part. -/
def H2 : Prop :=
  ∀ k : ℕ, 5000 < k → ¬ ∃ b : ℕ, 1 < b ∧ b ^ 2 = Nat.partitionNumber k

theorem main : H1 → H2 → OMA.R_OeisA41_noPowerPartitionNumber_R1.H1 := by
  intro h1 h2 k
  by_cases h : k ≤ 5000
  · exact h1 k h
  · exact h2 k (by omega)

end OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R1
