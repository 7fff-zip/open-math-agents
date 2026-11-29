import OMAStatements.S_oeis_a286807

open OMA.S_oeis_a286807 Finset

def flat : List Bool → List ℕ
  | [] => []
  | true :: t => 1 :: flat t
  | false :: t => 1 :: 0 :: flat t

def tt : List Bool → List Bool
  | [] => []
  | b :: t => false :: b :: tt t

def R : ℕ → List Bool
  | 0 => []
  | n + 1 => true :: tt (R n)

theorem SF : ∀ ts, step (flat ts) = flat (tt ts)
  | [] => rfl
  | true :: ts => by simp [flat, tt, step, SF ts]
  | false :: ts => by
    have : step (0 :: flat ts) = 0 :: step (flat ts) := by rcases ts with _ | ⟨_ | _, _⟩ <;> rfl
    simp [flat, tt, step, this, SF ts]

theorem L (ts : List Bool) : (tt ts).count true = ts.count true ∧ (flat (tt ts)).length = 2 * (flat ts).length + ts.count true := by
  induction ts with
  | nil => decide
  | cons b ts ih => cases b <;> simp [flat, tt] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a286807.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hi (k : ℕ) : iter k = 0 :: 0 :: flat (R k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iter, Function.iterate_succ_apply', ← iter, ih]; simp [step, SF, R, flat]
  have h (k : ℕ) : (R k).count true = k ∧ (flat (R k)).length + k + 2 = 2 ^ (k + 1) := by
    induction k with
    | zero => decide
    | succ k ih => have := L (R k); simp [R, flat, pow_succ' 2 (k + 1)] at *; omega
  have hs := Nat.sum_range_choose (m + 1)
  rw [A132045, sum_range_succ, sum_range_succ'] at *
  have hm := sum_congr rfl fun k (hk : k ∈ range m) => show T (m + 1) (k + 1) + 1 = (m + 1).choose (k + 1) by
    simp at hk; simp [T, show k ≠ m by omega]; have := Nat.choose_pos (show k + 1 ≤ m + 1 by omega); omega
  simp [sum_add_distrib, T, hi] at hm hs ⊢
  have := (h m).2
  omega

