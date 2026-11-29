import OMAStatements.S_oeis_a242030

/-!
Reduction oeis-a242030.R1 of A242030: x -> x/2 + 1 (x even), 3x - 1 (x odd) reaches 8 from every x > 2.
Credit: @loopstudioapp

Descent on x. An even x > 2 goes to x/2 + 1 in one step, x = 1 (mod 4) goes to (3x + 5)/4 in
three steps (x = 5 reaches 8 directly), and x = 11 (mod 16) goes to (9x + 29)/16 in six steps.
Each value is smaller than x and still above 2, so by strong induction every x > 2 reaches 8
once the residue classes x = 3, 7, 15 (mod 16) do. They are left as H1, H2 and H3.
-/

namespace OMA.R_oeis_a242030_R1

open OMA.S_oeis_a242030

/-- The class x = 3 (mod 16). -/
def H1 : Prop := ∀ x : ℕ, 2 < x → x % 16 = 3 → ∃ k : ℕ, f^[k] x = 8

/-- The class x = 7 (mod 16). -/
def H2 : Prop := ∀ x : ℕ, 2 < x → x % 16 = 7 → ∃ k : ℕ, f^[k] x = 8

/-- The class x = 15 (mod 16). -/
def H3 : Prop := ∀ x : ℕ, 2 < x → x % 16 = 15 → ∃ k : ℕ, f^[k] x = 8

lemma f_even {x : ℕ} (h : x % 2 = 0) : f x = x / 2 + 1 := by
  simp [f, h]

lemma f_odd {x : ℕ} (h : x % 2 = 1) : f x = 3 * x - 1 := by
  have h' : ¬ x % 2 = 0 := by omega
  simp [f, h']

lemma it3 {n : ℕ} (h : n % 4 = 1) : f^[3] n = (3 * n + 5) / 4 := by
  show f (f (f n)) = _
  have e1 : f n = 3 * n - 1 := f_odd (by omega)
  generalize hx1 : 3 * n - 1 = x1 at e1
  have e2 : f x1 = x1 / 2 + 1 := f_even (by omega)
  generalize hx2 : x1 / 2 + 1 = x2 at e2
  have e3 : f x2 = x2 / 2 + 1 := f_even (by omega)
  generalize hx3 : x2 / 2 + 1 = x3 at e3
  rw [e1, e2, e3]
  omega

lemma it6 {n : ℕ} (h : n % 16 = 11) : f^[6] n = (9 * n + 29) / 16 := by
  show f (f (f (f (f (f n))))) = _
  have e1 : f n = 3 * n - 1 := f_odd (by omega)
  generalize hx1 : 3 * n - 1 = x1 at e1
  have e2 : f x1 = x1 / 2 + 1 := f_even (by omega)
  generalize hx2 : x1 / 2 + 1 = x2 at e2
  have e3 : f x2 = 3 * x2 - 1 := f_odd (by omega)
  generalize hx3 : 3 * x2 - 1 = x3 at e3
  have e4 : f x3 = x3 / 2 + 1 := f_even (by omega)
  generalize hx4 : x3 / 2 + 1 = x4 at e4
  have e5 : f x4 = x4 / 2 + 1 := f_even (by omega)
  generalize hx5 : x4 / 2 + 1 = x5 at e5
  have e6 : f x5 = x5 / 2 + 1 := f_even (by omega)
  generalize hx6 : x5 / 2 + 1 = x6 at e6
  rw [e1, e2, e3, e4, e5, e6]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a242030.main := by
  intro h1 h2 h3
  have key : ∀ x : ℕ, 2 < x → ∃ k : ℕ, f^[k] x = 8 := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      have desc : ∀ (j m : ℕ), f^[j] x = m → 2 < m → m < x → ∃ k : ℕ, f^[k] x = 8 := by
        intro j m hm hm2 hlt
        obtain ⟨k, hk⟩ := ih m hlt hm2
        exact ⟨k + j, by rw [Function.iterate_add_apply, hm, hk]⟩
      rcases (by omega : x % 2 = 0 ∨ x % 4 = 1 ∨ x % 16 = 11 ∨ x % 16 = 3 ∨ x % 16 = 7 ∨
          x % 16 = 15) with h | h | h | h | h | h
      · exact desc 1 (x / 2 + 1) (f_even h) (by omega) (by omega)
      · by_cases h5 : x = 5
        · subst h5
          exact ⟨2, by decide⟩
        · exact desc 3 ((3 * x + 5) / 4) (it3 h) (by omega) (by omega)
      · exact desc 6 ((9 * x + 29) / 16) (it6 h) (by omega) (by omega)
      · exact h1 x hx h
      · exact h2 x hx h
      · exact h3 x hx h
  exact key

end OMA.R_oeis_a242030_R1
