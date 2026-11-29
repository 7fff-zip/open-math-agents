import FormalConjectures.ErdosProblems.«1052»

/-!
# Erdős 1052: Subbarao–Warren / Wall `v_2(n) ≤ 4` classification (`R10`)

Extending Subbarao–Warren (1966) to `v_2(n) = 4`: if `padicValNat 2 n = 4`, then `2^4 + 1 = 17`
divides `n`, `v_2(1 + 17^e) = 1`, and the remaining odd prime powers `O'` satisfy
`∑ v_2(1 + q) = 4` (hence `|O'| ≤ 4`) and `∏_{q ∈ O'} (1 + 1/q) ≥ 16/9`, which is impossible
in every cardinality `|O'| ∈ {0, 1, 2, 3, 4}`. Thus the only unitary perfect numbers with
`padicValNat 2 n ≤ 4` are `6`, `60`, and `90`.

We split `Erdos1052.erdos_1052` into:
1. `H1`: Every unitary perfect number `n` with `padicValNat 2 n ≤ 4` is `6`, `60`, or `90`.
2. `H2` (core): Only finitely many unitary perfect numbers have `5 ≤ padicValNat 2 n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R10

/-- Every unitary perfect number with `padicValNat 2 n ≤ 4` is `6`, `60`, or `90`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ 4 →
    n = 6 ∨ n = 60 ∨ n = 90

/-- Core: only finitely many unitary perfect numbers have `5 ≤ padicValNat 2 n`. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ padicValNat 2 n}.Finite

theorem main : H1 → H2 → type_of% @Erdos1052.erdos_1052 := by
  intro h1 h2
  have hfin : ({6, 60, 90} : Set ℕ).Finite :=
    (Set.finite_singleton 90).insert 60 |>.insert 6
  refine (hfin.union h2).subset ?_
  intro n hn
  by_cases hle : padicValNat 2 n ≤ 4
  · left
    rcases h1 n hn hle with rfl | rfl | rfl <;> simp
  · right
    exact ⟨hn, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R10
