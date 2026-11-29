import OMAStatements.S_oeis_a292689

-- K: every cell with 2(i+j)+1 = 3^m or 2(i+j)+3 = 3^m is black (induction on m, digits via omega).
-- So with 3^m = 2r+1 both antidiagonals a r and a (r+1) are all ones, and the identity is a geometric sum.
open OMA.S_oeis_a292689 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a292689.main := by
  have K : ∀ m i j, 2*(i+j)+1 = 3^m ∨ 2*(i+j)+3 = 3^m → black i j :=
    Nat.rec (fun i j h => by simp at h; rw [black, dif_pos h]) fun m I i j h => by
      rw [black]
      simp [I (i / 3) (j / 3) (by omega)]
      omega
  intro m _
  have ⟨r, hr⟩ := (by decide : Odd 3).pow (n := m)
  have s (n) (h : r ≤ n ∧ n ≤ r + 1) : a n = ∑ k ∈ range n, 2 ^ k :=
    sum_congr rfl fun k h => if_pos (K m _ _ (by simp at h; omega))
  simp [hr, s, sum_range_succ', mul_sum, pow_succ']
