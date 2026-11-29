import OMAStatements.S_oeis_a299962

open OMA.S_oeis_a299962

private theorem eq_two_of_step_eq_one {m : ℕ} (h : collatzStep m = 1) : m = 2 := by
  unfold collatzStep at h
  split at h <;> omega

private theorem visits_one {m : ℕ} (h : ∃ j : ℕ, (collatzStep^[j]) m = 1) :
    visits m 1 := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hi => Nat.find_min h hi⟩

private theorem visits_two_of_visits_one {m : ℕ} (hm : m ≠ 1) :
    visits m 1 → visits m 2 := by
  rintro ⟨j, hj, hbefore⟩
  cases j with
  | zero => exact (hm hj).elim
  | succ j =>
    rw [Function.iterate_succ_apply'] at hj
    exact ⟨j, eq_two_of_step_eq_one hj, fun i hi => hbefore i (by omega)⟩

private theorem two_le_of_visits_two {m : ℕ} (hm : 0 < m) (h : visits m 2) :
    2 ≤ m := by
  obtain ⟨j, hj, hbefore⟩ := h
  cases j with
  | zero =>
    change m = 2 at hj
    omega
  | succ j =>
    have hstart := hbefore 0 (Nat.zero_lt_succ j)
    change m ≠ 1 at hstart
    omega

private theorem nth_tail (a j : ℕ) : Nat.nth (fun m => a ≤ m) j = a + j := by
  have hshift := Nat.nth_comp_of_strictMono (p := fun m => a ≤ m)
    (n := j) (f := fun i => a + i)
    (fun _ _ h => Nat.add_lt_add_left h a)
    (fun m hm => ⟨m - a, Nat.add_sub_of_le hm⟩)
    (fun hf => (Set.Ici_infinite a hf).elim)
  have hall : (fun i : ℕ => a ≤ a + i) = (fun _ => True) := by
    funext i
    simp
  rw [hall, Nat.nth_true] at hshift
  exact hshift.symm

theorem OMA.solution : type_of% @OMA.S_oeis_a299962.main := by
  intro collatz
  have row_one : (fun m => 0 < m ∧ visits m 1) = (fun m => 1 ≤ m) := by
    funext m
    apply propext
    exact ⟨fun hm => hm.1, fun hm => ⟨hm, visits_one (collatz m hm)⟩⟩
  have row_two : (fun m => 0 < m ∧ visits m 2) = (fun m => 2 ≤ m) := by
    funext m
    apply propext
    refine ⟨fun hm => two_le_of_visits_two hm.1 hm.2, fun hm => ?_⟩
    have hpos : 0 < m := by omega
    exact ⟨hpos, visits_two_of_visits_one (by omega) (visits_one (collatz m hpos))⟩
  constructor
  · intro k hk
    rw [T, row_one, nth_tail]
    omega
  · intro k hk
    rw [T, row_two, nth_tail]
    omega
