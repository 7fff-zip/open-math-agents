import OMAStatements.S_opg_sets_with_distinct_subset_sums

/-!
# Sets with distinct subset sums: split off superincreasing sets

H1 is the case of superincreasing sets: every element exceeds the sum of all smaller elements
of the set. Then the `i`-th smallest element is at least `2 ^ i`, the total sum is below twice the
largest element, and so `2 ^ |S| ≤ 2 n`, giving `|S| ≤ log₂ n + 1`.
H2 is the remaining case: some element is at most the sum of the smaller elements, with its
own constant.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_sets_with_distinct_subset_sums_R1

open OMA.S_opg_sets_with_distinct_subset_sums

/-- Superincreasing sets satisfy the bound with constant `1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
    (∀ x ∈ S, (S.filter (· < x)).sum id < x) →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1

/-- The remaining case: some element is at most the sum of the smaller ones. -/
def H2 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
    (∃ x ∈ S, x ≤ (S.filter (· < x)).sum id) →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

theorem main : H1 → H2 → type_of% @OMA.S_opg_sets_with_distinct_subset_sums.main := by
  intro h1 h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨max c 1, fun n S hS hd => ?_⟩
  by_cases h : ∀ x ∈ S, (S.filter (· < x)).sum id < x
  · exact (h1 n S hS hd h).trans (by linarith [le_max_right c 1])
  · push_neg at h
    exact (hc n S hS hd h).trans (by linarith [le_max_left c 1])

end OMA.R_opg_sets_with_distinct_subset_sums_R1
