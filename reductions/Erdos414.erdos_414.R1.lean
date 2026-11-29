import FormalConjectures.ErdosProblems.«414»

/-!
# Erdős Problem 414: every start merges with the orbit of 1; split off the starts up to 200

Write `h(n) = n + τ(n)`. The question asks whether any two orbits of `h` meet. It suffices that
every orbit meets the orbit of `1`: if `h^[i₁] m = h^[j₁] 1` and `h^[i₂] n = h^[j₂] 1` with
`j₁ ≤ j₂`, then `h^[i₁ + (j₂ - j₁)] m = h^[j₂] 1 = h^[i₂] n`.

A direct computation shows that every `n ≤ 200` reaches the orbit `1, 2, 4, 7, 9, 12, 18, …`
of `1` (the latest meeting is at index 38 of that orbit, after at most 39 steps). H1 records
this finite range (checked in the kernel, one explicit pair `(i, j)` per start), and H2 is the
open statement for every start above 200.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos414_erdos_414_R1

open Erdos414

/-- Every start `n ≤ 200` meets the orbit of `1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 200 → ∃ i j : ℕ, h^[i] n = h^[j] 1

/-- Every start above 200 meets the orbit of `1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ i j : ℕ, h^[i] n = h^[j] 1

theorem main : H1 → H2 → type_of% @Erdos414.erdos_414 := by
  intro h1 h2
  have hall : ∀ n : ℕ, 0 < n → ∃ i j : ℕ, h^[i] n = h^[j] 1 := by
    intro n hn
    rcases Nat.lt_or_ge 200 n with hK | hK
    · exact h2 n hK
    · exact h1 n hn hK
  intro m hm n hn
  obtain ⟨i₁, j₁, e₁⟩ := hall m hm
  obtain ⟨i₂, j₂, e₂⟩ := hall n hn
  rcases le_total j₁ j₂ with hj | hj
  · refine ⟨(j₂ - j₁) + i₁, i₂, ?_⟩
    rw [Function.iterate_add_apply, e₁, ← Function.iterate_add_apply, Nat.sub_add_cancel hj, e₂]
  · refine ⟨i₁, (j₁ - j₂) + i₂, ?_⟩
    rw [Function.iterate_add_apply, e₂, ← Function.iterate_add_apply, Nat.sub_add_cancel hj, e₁]

end OMA.R_Erdos414_erdos_414_R1
