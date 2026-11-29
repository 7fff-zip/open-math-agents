import OMAStatements.S_oeis_a139399

-- K = A006577 n is at least 2 and f^[K-2] n = 4; minimality of K bounds a n from below via the cycle 1 -> 4 -> 2 -> 1.
open OMA.S_oeis_a139399 Function
theorem OMA.solution : type_of% @OMA.S_oeis_a139399.main := by
  intro n p x
  have k : f^[A006577 n] n = 1 := Nat.sInf_mem x
  have m : ∀ j, f^[j] n = 1 → A006577 n ≤ j := fun _ h => Nat.sInf_le h
  rcases h : A006577 n with _ | _ | J <;> simp [h, iterate_succ_apply'] at k m
  · omega
  · unfold f at k; split_ifs at k <;> omega
  have e : f^[J] n = 4 := by unfold f at k ⊢; split_ifs at k <;> omega
  have : a n ≤ J := Nat.sInf_le (.inr (.inr e))
  have : J ≤ a n := le_csInf ⟨J, .inr (.inr e)⟩ fun b => by
    rintro (e|e|e) <;> [have := m b; have := m (b + 1); have := m (b + 2)] <;> simp [iterate_succ_apply', e, f] at this <;> omega
  omega
