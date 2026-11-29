import OMAStatements.S_mo_282089

open Finset OMA.S_mo_282089

/- A balanced subset has exactly half the total weight n(n+1)/2. Expand the generating polynomial over
subsets; in the odd case the filter is empty. -/
theorem OMA.solution : type_of% @OMA.S_mo_282089.main := by
  intro n
  have e (s) (hs : s ∈ (range n).powerset) : ∑ i ∈ range n \ s, (i + 1) + ∑ i ∈ s, (i + 1) = n * (n + 1) / 2 := by
    simpa [sum_sdiff (mem_powerset.1 hs), mul_comm, sum_range_succ'] using sum_range_id (n + 1)
  split_ifs <;> simp [ways, weight, generating, prod_one_add, prod_pow_eq_pow_sum] <;>
    [refine congrArg card (filter_congr fun s hs => ?_); refine filter_eq_empty_iff.2 fun s hs => ?_] <;>
    have := e s hs <;> omega
