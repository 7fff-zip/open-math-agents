import OMAStatements.S_oeis_a006884

/-!
Reduction oeis-a006884.R1 of A006884: the 3x+1 problem.
Credit: @loopstudioapp

Descent on n. An even n goes to n/2 in one step, n = 1 (mod 4) goes to (3n + 1)/4 in three
steps, and n = 3 (mod 16) goes to (9n + 5)/16 in six steps; each is smaller than n (n > 1).
By strong induction every n ≥ 1 then satisfies the claim once the three residue classes
n = 7, 11, 15 (mod 16) do. They are left as H1, H2 and H3.
-/

namespace OMA.R_oeis_a006884_R1

open OMA.S_oeis_a006884

/-- The class n = 7 (mod 16). -/
def H1 : Prop := ∀ n : ℕ, n % 16 = 7 → ∃ k : ℕ, collatz^[k] n = 1

/-- The class n = 11 (mod 16). -/
def H2 : Prop := ∀ n : ℕ, n % 16 = 11 → ∃ k : ℕ, collatz^[k] n = 1

/-- The class n = 15 (mod 16). -/
def H3 : Prop := ∀ n : ℕ, n % 16 = 15 → ∃ k : ℕ, collatz^[k] n = 1

lemma c_even {x : ℕ} (h : x % 2 = 0) : collatz x = x / 2 := by
  simp [collatz, h]

lemma c_odd {x : ℕ} (h : x % 2 = 1) : collatz x = 3 * x + 1 := by
  have h' : ¬ x % 2 = 0 := by omega
  simp [collatz, h']

lemma it3 {n : ℕ} (h : n % 4 = 1) : collatz^[3] n = (3 * n + 1) / 4 := by
  show collatz (collatz (collatz n)) = _
  have e1 : collatz n = 3 * n + 1 := c_odd (by omega)
  generalize hx1 : 3 * n + 1 = x1 at e1
  have e2 : collatz x1 = x1 / 2 := c_even (by omega)
  generalize hx2 : x1 / 2 = x2 at e2
  have e3 : collatz x2 = x2 / 2 := c_even (by omega)
  generalize hx3 : x2 / 2 = x3 at e3
  rw [e1, e2, e3]
  omega

lemma it6 {n : ℕ} (h : n % 16 = 3) : collatz^[6] n = (9 * n + 5) / 16 := by
  show collatz (collatz (collatz (collatz (collatz (collatz n))))) = _
  have e1 : collatz n = 3 * n + 1 := c_odd (by omega)
  generalize hx1 : 3 * n + 1 = x1 at e1
  have e2 : collatz x1 = x1 / 2 := c_even (by omega)
  generalize hx2 : x1 / 2 = x2 at e2
  have e3 : collatz x2 = 3 * x2 + 1 := c_odd (by omega)
  generalize hx3 : 3 * x2 + 1 = x3 at e3
  have e4 : collatz x3 = x3 / 2 := c_even (by omega)
  generalize hx4 : x3 / 2 = x4 at e4
  have e5 : collatz x4 = x4 / 2 := c_even (by omega)
  generalize hx5 : x4 / 2 = x5 at e5
  have e6 : collatz x5 = x5 / 2 := c_even (by omega)
  generalize hx6 : x5 / 2 = x6 at e6
  rw [e1, e2, e3, e4, e5, e6]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a006884.main := by
  intro h1 h2 h3
  have key : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatz^[k] n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have desc : ∀ (j m : ℕ), collatz^[j] n = m → 1 ≤ m → m < n → ∃ k : ℕ, collatz^[k] n = 1 := by
        intro j m hm hm1 hlt
        obtain ⟨k, hk⟩ := ih m hlt hm1
        exact ⟨k + j, by rw [Function.iterate_add_apply, hm, hk]⟩
      rcases (by omega : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 16 = 3 ∨ n % 16 = 7 ∨ n % 16 = 11 ∨
          n % 16 = 15) with h | h | h | h | h | h
      · exact desc 1 (n / 2) (c_even h) (by omega) (by omega)
      · by_cases h1' : n = 1
        · subst h1'
          exact ⟨0, rfl⟩
        · exact desc 3 ((3 * n + 1) / 4) (it3 h) (by omega) (by omega)
      · exact desc 6 ((9 * n + 5) / 16) (it6 h) (by omega) (by omega)
      · exact h1 n h
      · exact h2 n h
      · exact h3 n h
  exact key

end OMA.R_oeis_a006884_R1
