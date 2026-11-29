import OMAStatements.S_mo_401842

-- MathOverflow 401842: the half graph with the two end edges and all non-matching edges
-- replaced by d parallel edges is upper triangular, so its only perfect matching bijection is the
-- identity, giving d * 1 * ... * 1 * d = d^2 < d! perfect matchings while all degrees are >= d.

namespace OMA.P401842

open OMA.S_mo_401842

/-- A permutation with `i ≤ σ i` for all `i` is the identity. -/
theorem perm_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ i, i ≤ σ i) : σ = 1 := by
  have hs : ∑ i, ((σ i : Fin n) : ℕ) = ∑ i : Fin n, (i : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin n => (i : ℕ))
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), ((i : Fin n) : ℕ) ≤ ((σ i : Fin n) : ℕ) :=
    fun i _ => h i
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hs.symm
  ext i
  simp only [Equiv.Perm.coe_one, id_eq]
  exact (heq i (Finset.mem_univ _)).symm

/-- The half graph with doubled ends: upper triangular, `d` above the diagonal, diagonal
`d, 1, …, 1, d`. -/
def H (d k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℕ := fun i j =>
  if j < i then 0 else if i < j then d
  else if (i : ℕ) = 0 ∨ (i : ℕ) = k + 1 then d else 1

theorem pm_H (d k : ℕ) : perfectMatchings (H d k) = d ^ 2 := by
  unfold perfectMatchings
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (k + 2)))]
  · simp only [Equiv.Perm.coe_one, id_eq]
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have hmid : ∏ i : Fin k, H d k (Fin.castSucc i).succ (Fin.castSucc i).succ = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp only [H, lt_irrefl, if_false]
      rw [if_neg]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hmid]
    simp [H]
    ring
  · intro σ _ hσ
    have : ¬ ∀ i, i ≤ σ i := fun h => hσ (perm_eq_one σ h)
    obtain ⟨i, hi⟩ := not_forall.1 this
    replace hi := not_le.1 hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [H, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sq_lt_factorial (d : ℕ) (hd : 4 ≤ d) : d ^ 2 < d.factorial := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    have : (m + 1) ^ 2 ≤ (m + 1) * m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 ≤ (m + 1) * m ^ 2 := this
      _ < (m + 1) * m.factorial := by
        exact Nat.mul_lt_mul_of_pos_left ih (by omega)

end OMA.P401842

open OMA.P401842 in
theorem OMA.solution : type_of% @OMA.S_mo_401842.main := by
  intro d hd N
  refine ⟨N + 2, by omega, H d N, ?_, ?_, ?_, pm_H d N, sq_lt_factorial d hd⟩
  · intro i
    calc d ≤ H d N i (Fin.last (N + 1)) := by
          unfold H
          by_cases h : i = Fin.last (N + 1)
          · subst h; simp
          · have : i < Fin.last (N + 1) := lt_of_le_of_ne (Fin.le_last i) h
            simp [this, not_lt_of_gt this]
      _ ≤ ∑ j, H d N i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  · intro j
    calc d ≤ H d N 0 j := by
          unfold H
          by_cases h : j = 0
          · subst h; simp
          · have : (0 : Fin (N + 2)) < j := Fin.pos_iff_ne_zero.2 h
            simp [this, not_lt_of_gt this]
      _ ≤ ∑ i, H d N i j :=
          Finset.single_le_sum (f := fun i => H d N i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  · exact ⟨0, 0, by simp [H]; omega⟩
