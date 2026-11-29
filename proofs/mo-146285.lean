import OMAStatements.S_mo_146285
import Mathlib

open OMA.S_mo_146285

theorem mo146285_pw (m k : ℕ) (hk : k ≤ m) :
    ((1 : ℚ) / ((m + 1).choose k) + 1 / ((m + 1).choose (k + 1))) * (m + 1)
      = (m + 2) / (m.choose k) := by
  have h1 : ((m + 1).choose (k + 1) : ℚ) = (m + 1) * m.choose k / (k + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
  have h2 : ((m + 1).choose k : ℚ) = m.choose k * (m + 1) / ((m : ℚ) + 1 - k) := by
    have hk' : (k : ℚ) ≤ m := by exact_mod_cast hk
    rw [eq_div_iff (by linarith)]
    have := Nat.choose_mul_succ_eq m k
    have e : ((m + 1 - k : ℕ) : ℚ) = (m : ℚ) + 1 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← e]; exact_mod_cast this.symm
  have hc : (0 : ℚ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  have hk' : (k : ℚ) ≤ m := by exact_mod_cast hk
  have hmk : (0 : ℚ) < (m : ℚ) + 1 - k := by linarith
  rw [h1, h2]
  field_simp
  ring

/-- T m = Σ_{k ≤ m} 1 / C(m, k). -/
theorem mo146285_trec (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), (1 : ℚ) / ((m + 1).choose k)
      = 1 + (m + 2) / (2 * (m + 1)) * ∑ k ∈ Finset.range (m + 1), (1 : ℚ) / (m.choose k) := by
  have key : ∑ k ∈ Finset.range (m + 1), ((1 : ℚ) / ((m + 1).choose k) + 1 / ((m + 1).choose (k + 1)))
      = (m + 2) / (m + 1) * ∑ k ∈ Finset.range (m + 1), (1 : ℚ) / (m.choose k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m := by simp at hk; omega
    have := mo146285_pw m k hk'
    field_simp
    field_simp at this
    linarith
  rw [Finset.sum_add_distrib] at key
  have e1 : ∑ k ∈ Finset.range (m + 2), (1 : ℚ) / ((m + 1).choose k)
      = ∑ k ∈ Finset.range (m + 1), (1 : ℚ) / ((m + 1).choose k) + 1 := by
    rw [Finset.sum_range_succ]; simp
  have e2 : ∑ k ∈ Finset.range (m + 2), (1 : ℚ) / ((m + 1).choose k)
      = ∑ k ∈ Finset.range (m + 1), (1 : ℚ) / ((m + 1).choose (k + 1)) + 1 := by
    rw [Finset.sum_range_succ']; simp
  have hm : (0 : ℚ) < m + 1 := by positivity
  rw [e1] at e2 ⊢
  field_simp
  field_simp at key
  nlinarith [key, e2]

theorem mo146285_tclosed (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (1 : ℚ) / (m.choose k)
      = (m + 1) / 2 ^ (m + 1) * ∑ k ∈ Finset.Icc 1 (m + 1), (2 : ℚ) ^ k / k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mo146285_trec, ih, Finset.sum_Icc_succ_top (a := 1) (b := m + 1) (by omega)]
    push_cast
    field_simp
    ring

theorem mo146285_final (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (1 : ℚ) / (((n - k : ℕ) : ℚ) * (n.choose k : ℚ))
      = 1 / n * ∑ k ∈ Finset.range n, (1 : ℚ) / ((n - 1).choose k)) ∧
    (∑ k ∈ Finset.range n, (1 : ℚ) / (((n - k : ℕ) : ℚ) * (n.choose k : ℚ))
      = 1 / 2 ^ n * ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : ∑ k ∈ Finset.range (m + 1), (1 : ℚ) / (((m + 1 - k : ℕ) : ℚ) * ((m + 1).choose k : ℚ))
      = 1 / ((m + 1 : ℕ) : ℚ) * ∑ k ∈ Finset.range (m + 1), (1 : ℚ) / ((m + 1 - 1).choose k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m := by simp at hk; omega
    have e := Nat.choose_mul_succ_eq m k
    have e' : (((m + 1 - k : ℕ) : ℚ) * ((m + 1).choose k : ℚ)) = (m.choose k : ℚ) * (m + 1) := by
      rw [mul_comm]; exact_mod_cast e.symm
    rw [e', show m + 1 - 1 = m by omega]
    have hc : (0 : ℚ) < m.choose k := by exact_mod_cast Nat.choose_pos hk'
    push_cast
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1, show m + 1 - 1 = m by omega, mo146285_tclosed]
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_146285.main := by
  intro n hn
  exact mo146285_final n hn
