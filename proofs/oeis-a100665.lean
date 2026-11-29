import OMAStatements.S_oeis_a100665

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a100665.main) := by
  intro claim
  let g : ℕ → ℝ := fun n => Nat.fib n
  have init : ∀ j, 1 ≤ j → j ≤ 2 → g j = 1 := by
    intro j hlo hhi
    interval_cases j <;> norm_num [g, Nat.fib]
  have recu (n : ℕ) (hn : 2 < n) :
      g n = ∑ i : Fin 2, (1 : ℝ) * g (n - (i.val + 1)) ^ (1 : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [g, Fin.sum_univ_two, Nat.fib_add_two, add_comm]
  have eqn := claim 2 (by decide) (fun _ => 1) (fun _ => 1) g
    (by intro i; norm_num) (by intro i; norm_num) (by simp [g]) init recu 2 (by norm_num) 4 (by decide)
  have h : (5 : ℝ) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (1 / 2 : ℝ) := by
    convert eqn using 2 <;> norm_num [g, Fin.sum_univ_two, Nat.fib, Real.rpow_two]
  have := (Real.rpow_left_inj (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp h
  norm_num at this
