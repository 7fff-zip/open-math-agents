import OMAStatements.S_oeis_a037084

/-!
Reduction oeis-a037084.R1 of A037084: every positive integer reaches one of the three cycles of x -> 3x - 1 (odd), x/2 (even).
Credit: @loopstudioapp

Descent on x. An even x goes to x/2 in one step, x = 3 (mod 4) goes to (3x - 1)/4 in three
steps, and x = 13 (mod 16) goes to (9x - 5)/16 in six steps. Each value is positive and smaller
than x, so by strong induction every x > 0 reaches a cycle once the residue classes
x = 1, 5, 9 (mod 16) do. They are left as H1, H2 and H3.
-/

namespace OMA.R_oeis_a037084_R1

open OMA.S_oeis_a037084

/-- The class x = 1 (mod 16). -/
def H1 : Prop := ∀ x : ℕ, 0 < x → x % 16 = 1 → ∃ k : ℕ, inCycle ((step^[k]) x)

/-- The class x = 5 (mod 16). -/
def H2 : Prop := ∀ x : ℕ, 0 < x → x % 16 = 5 → ∃ k : ℕ, inCycle ((step^[k]) x)

/-- The class x = 9 (mod 16). -/
def H3 : Prop := ∀ x : ℕ, 0 < x → x % 16 = 9 → ∃ k : ℕ, inCycle ((step^[k]) x)

lemma s_odd {x : ℕ} (h : x % 2 = 1) : step x = 3 * x - 1 := by
  simp [step, h]

lemma s_even {x : ℕ} (h : x % 2 = 0) : step x = x / 2 := by
  have h' : ¬ x % 2 = 1 := by omega
  simp [step, h']

lemma it3 {n : ℕ} (h : n % 4 = 3) : step^[3] n = (3 * n - 1) / 4 := by
  show step (step (step n)) = _
  have e1 : step n = 3 * n - 1 := s_odd (by omega)
  generalize hx1 : 3 * n - 1 = x1 at e1
  have e2 : step x1 = x1 / 2 := s_even (by omega)
  generalize hx2 : x1 / 2 = x2 at e2
  have e3 : step x2 = x2 / 2 := s_even (by omega)
  generalize hx3 : x2 / 2 = x3 at e3
  rw [e1, e2, e3]
  omega

lemma it6 {n : ℕ} (h : n % 16 = 13) : step^[6] n = (9 * n - 5) / 16 := by
  show step (step (step (step (step (step n))))) = _
  have e1 : step n = 3 * n - 1 := s_odd (by omega)
  generalize hx1 : 3 * n - 1 = x1 at e1
  have e2 : step x1 = x1 / 2 := s_even (by omega)
  generalize hx2 : x1 / 2 = x2 at e2
  have e3 : step x2 = 3 * x2 - 1 := s_odd (by omega)
  generalize hx3 : 3 * x2 - 1 = x3 at e3
  have e4 : step x3 = x3 / 2 := s_even (by omega)
  generalize hx4 : x3 / 2 = x4 at e4
  have e5 : step x4 = x4 / 2 := s_even (by omega)
  generalize hx5 : x4 / 2 = x5 at e5
  have e6 : step x5 = x5 / 2 := s_even (by omega)
  generalize hx6 : x5 / 2 = x6 at e6
  rw [e1, e2, e3, e4, e5, e6]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a037084.main := by
  intro h1 h2 h3
  have key : ∀ x : ℕ, 0 < x → ∃ k : ℕ, inCycle ((step^[k]) x) := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      have desc : ∀ (j m : ℕ), step^[j] x = m → 0 < m → m < x → ∃ k : ℕ, inCycle ((step^[k]) x) := by
        intro j m hm hm0 hlt
        obtain ⟨k, hk⟩ := ih m hlt hm0
        exact ⟨k + j, by rw [Function.iterate_add_apply, hm]; exact hk⟩
      rcases (by omega : x % 2 = 0 ∨ x % 4 = 3 ∨ x % 16 = 13 ∨ x % 16 = 1 ∨ x % 16 = 5 ∨
          x % 16 = 9) with h | h | h | h | h | h
      · exact desc 1 (x / 2) (s_even h) (by omega) (by omega)
      · exact desc 3 ((3 * x - 1) / 4) (it3 h) (by omega) (by omega)
      · exact desc 6 ((9 * x - 5) / 16) (it6 h) (by omega) (by omega)
      · exact h1 x hx h
      · exact h2 x hx h
      · exact h3 x hx h
  exact key

end OMA.R_oeis_a037084_R1
