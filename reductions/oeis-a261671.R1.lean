import OMAStatements.S_oeis_a261671

/-!
Reduction oeis-a261671.R1 of A261671: iterating 4m+1 -> 12m+3, 4m+3 -> 2m+1 from an odd number reaches 1, 9 or 33.
Credit: @loopstudioapp

Descent on odd d. d = 3 (mod 4) goes to (d - 1)/2 in one step, d = 5 (mod 8) goes to
(3d - 3)/4 in three steps, and d = 25 (mod 32) goes to (9d - 17)/16 in six steps; each value is
odd and smaller than d. So by strong induction every odd d reaches 1, 9 or 33 once the odd
residue classes d = 1, 9, 17 (mod 32) do. They are left as H1, H2 and H3.
-/

namespace OMA.R_oeis_a261671_R1

open OMA.S_oeis_a261671

/-- The class d = 1 (mod 32). -/
def H1 : Prop := ∀ d : ℕ, d % 32 = 1 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

/-- The class d = 9 (mod 32). -/
def H2 : Prop := ∀ d : ℕ, d % 32 = 9 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

/-- The class d = 17 (mod 32). -/
def H3 : Prop := ∀ d : ℕ, d % 32 = 17 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

lemma f_one {x : ℕ} (h : x % 4 = 1) : f x = 3 * x := by
  simp [f, h]

lemma f_three {x : ℕ} (h : x % 4 = 3) : f x = (x - 1) / 2 := by
  have h' : ¬ x % 4 = 1 := by omega
  simp [f, h']

lemma it3 {n : ℕ} (h : n % 8 = 5) : f^[3] n = (3 * n - 3) / 4 := by
  show f (f (f n)) = _
  have e1 : f n = 3 * n := f_one (by omega)
  generalize hx1 : 3 * n = x1 at e1
  have e2 : f x1 = (x1 - 1) / 2 := f_three (by omega)
  generalize hx2 : (x1 - 1) / 2 = x2 at e2
  have e3 : f x2 = (x2 - 1) / 2 := f_three (by omega)
  generalize hx3 : (x2 - 1) / 2 = x3 at e3
  rw [e1, e2, e3]
  omega

lemma it6 {n : ℕ} (h : n % 32 = 25) : f^[6] n = (9 * n - 17) / 16 := by
  show f (f (f (f (f (f n))))) = _
  have e1 : f n = 3 * n := f_one (by omega)
  generalize hx1 : 3 * n = x1 at e1
  have e2 : f x1 = (x1 - 1) / 2 := f_three (by omega)
  generalize hx2 : (x1 - 1) / 2 = x2 at e2
  have e3 : f x2 = 3 * x2 := f_one (by omega)
  generalize hx3 : 3 * x2 = x3 at e3
  have e4 : f x3 = (x3 - 1) / 2 := f_three (by omega)
  generalize hx4 : (x3 - 1) / 2 = x4 at e4
  have e5 : f x4 = (x4 - 1) / 2 := f_three (by omega)
  generalize hx5 : (x4 - 1) / 2 = x5 at e5
  have e6 : f x5 = (x5 - 1) / 2 := f_three (by omega)
  generalize hx6 : (x5 - 1) / 2 = x6 at e6
  rw [e1, e2, e3, e4, e5, e6]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a261671.main := by
  intro h1 h2 h3
  have key : ∀ d : ℕ, d % 2 = 1 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      have desc : ∀ (j m : ℕ), f^[j] d = m → m % 2 = 1 → m < d → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ) := by
        intro j m hm hm1 hlt
        obtain ⟨k, hk⟩ := ih m hlt hm1
        exact ⟨k + j, by rw [Function.iterate_add_apply, hm]; exact hk⟩
      rcases (by omega : d % 4 = 3 ∨ d % 8 = 5 ∨ d % 32 = 25 ∨ d % 32 = 1 ∨ d % 32 = 9 ∨
          d % 32 = 17) with h | h | h | h | h | h
      · exact desc 1 ((d - 1) / 2) (f_three h) (by omega) (by omega)
      · exact desc 3 ((3 * d - 3) / 4) (it3 h) (by omega) (by omega)
      · exact desc 6 ((9 * d - 17) / 16) (it6 h) (by omega) (by omega)
      · exact h1 d h
      · exact h2 d h
      · exact h3 d h
  intro d hd
  exact key d (Nat.odd_iff.mp hd)

end OMA.R_oeis_a261671_R1
