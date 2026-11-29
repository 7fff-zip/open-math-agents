import OMAStatements.S_oeis_a161817

/-!
Proof. Write t = A010060. For even j, t (j + 1) + t j = 1 (`P`). By induction on j from n + 1 to m
(`C`): if j is even then t (j + k) differs from t n, and if j is odd then t j differs from t n.
(The quantity u j = t (j + k) for even j, t j for odd j changes from j to j + 1 exactly when
t j = t (j + k), by `P` at j or at j + k; it equals t j at such a j.) At j = m both branches say
t m ≠ t n because t m = t (m + k).
-/

open OMA.S_oeis_a161817 in
theorem OMA.solution : type_of% @OMA.S_oeis_a161817.main := by
  intro k hk n m hnm hn hm hg
  have L j : A010060 j < 2 := Nat.mod_lt _ two_pos
  have P j (h : j % 2 = 0) : A010060 (j + 1) + A010060 j = 1 := by
    unfold A010060
    rcases j with _ | j
    · rfl
    · simp only [Nat.digits_add_two_add_one, List.sum_cons, Nat.zero_add]
      rw [show (j + 1 + 1) / 2 = (j + 1) / 2 by omega]
      omega
  have C : ∀ j, n + 1 ≤ j → j ≤ m → (j % 2 = 0 → A010060 (j + k) + A010060 n = 1) ∧
      (j % 2 = 1 → A010060 j + A010060 n = 1) := by
    refine Nat.le_induction ?_ fun j hj ih h => ?_
    · have := P n
      have := P (n + k)
      rw [add_right_comm]
      omega
    · have := ih (by omega)
      have := hg j hj (by omega)
      have := L j
      have := L (j + k)
      have := P j
      have := P (j + k)
      rw [add_right_comm]
      omega
  have := C m hnm le_rfl
  omega
