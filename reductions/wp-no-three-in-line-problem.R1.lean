import OMAStatements.S_wp_no_three_in_line_problem

-- Reduction wp-no-three-in-line-problem.R1 of No-three-in-line problem
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_no_three_in_line_problem_R1

open OMA.S_wp_no_three_in_line_problem

/-- Pigeonhole ingredient (classical, easy; Dudeney 1917, Guy and Kelly 1968): three points of one
row (or one column) are collinear, so a no-three-in-line set has at most two points in each row
and in each column. A full Lean proof is in the notes for this reduction. -/
def H1 : Prop := ∀ n : ℕ, ∀ S : Finset (Fin n × Fin n), NoThreeInLine S →
    (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card ≤ 2) ∧
    (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card ≤ 2)

/-- The hard core (Guy and Kelly 1968 conjecture, restricted to the extremal configurations):
for large `n` there is no no-three-in-line set with exactly two points in every row and exactly
two points in every column. -/
def H2 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset (Fin n × Fin n), NoThreeInLine S →
    (∀ i : Fin n, (S.filter (fun p => p.1 = i)).card = 2) →
    (∀ j : Fin n, (S.filter (fun p => p.2 = j)).card = 2) → False

/-- If every fiber of `f` on `S` has at most two points and `S` has at least `2n` points, then
every fiber has exactly two points. -/
lemma all_eq_two {n : ℕ} (S : Finset (Fin n × Fin n)) (f : Fin n × Fin n → Fin n)
    (hle : ∀ i : Fin n, (S.filter (fun p => f p = i)).card ≤ 2) (hc : 2 * n ≤ S.card) :
    ∀ i : Fin n, (S.filter (fun p => f p = i)).card = 2 := by
  have hsum : S.card = ∑ i : Fin n, (S.filter (fun p => f p = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (f p))
  have h2 : ∑ _i : Fin n, (2 : ℕ) = 2 * n := by simp [mul_comm]
  have hge : ∑ _i : Fin n, (2 : ℕ) ≤ ∑ i : Fin n, (S.filter (fun p => f p = i)).card := by
    omega
  have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).1
    (le_antisymm (Finset.sum_le_sum (fun i _ => hle i)) hge)
  intro i
  exact this i (Finset.mem_univ i)

theorem main : H1 → H2 → type_of% @OMA.S_wp_no_three_in_line_problem.main := by
  intro h1 h2
  obtain ⟨N, hN⟩ := h2
  refine ⟨N, fun n hn S hS => ?_⟩
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨hr, hcol⟩ := h1 n S hS
  exact hN n hn S hS (all_eq_two S Prod.fst hr hc) (all_eq_two S Prod.snd hcol hc)

end OMA.R_wp_no_three_in_line_problem_R1
