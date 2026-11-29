import OMAStatements.S_oeis_a383131

/-!
Reduction oeis-a383131.R1 of A383131 (x -> -x/2 for even x, 3x + 1 for odd x, on the integers).
Credit: @loopstudioapp

Descent on |n|. The map never sends a nonzero integer to 0, and:
* an even n goes to -n/2 in one step;
* n = 1 (mod 4) goes to (3n + 1)/4 in three steps (smaller in absolute value unless n = 1);
* n = 7 (mod 16) goes to (9n + 1)/16 in six steps.
So by strong induction on |n| every nonzero integer reaches 1 once the three residue classes
n = 3, 11, 15 (mod 16) do. They are left as H1, H2 and H3.
-/

namespace OMA.R_oeis_a383131_R1

open OMA.S_oeis_a383131

/-- The class n = 3 (mod 16). -/
def H1 : Prop := ∀ n : ℤ, n % 16 = 3 → ∃ k : ℕ, f^[k] n = 1

/-- The class n = 11 (mod 16). -/
def H2 : Prop := ∀ n : ℤ, n % 16 = 11 → ∃ k : ℕ, f^[k] n = 1

/-- The class n = 15 (mod 16). -/
def H3 : Prop := ∀ n : ℤ, n % 16 = 15 → ∃ k : ℕ, f^[k] n = 1

lemma f_even {x : ℤ} (h : x % 2 = 0) : f x = -(x / 2) := by
  have he : Even x := Int.even_iff.mpr h
  simp [f, he]

lemma f_odd {x : ℤ} (h : x % 2 = 1) : f x = 3 * x + 1 := by
  have he : ¬ Even x := by rw [Int.even_iff]; omega
  simp [f, he]

lemma it3 {n : ℤ} (h : n % 4 = 1) : f^[3] n = (3 * n + 1) / 4 := by
  show f (f (f n)) = _
  have e1 : f n = 3 * n + 1 := f_odd (by omega)
  have e2 : f (3 * n + 1) = -((3 * n + 1) / 2) := f_even (by omega)
  have e3 : f (-((3 * n + 1) / 2)) = -(-((3 * n + 1) / 2) / 2) := f_even (by omega)
  rw [e1, e2, e3]
  omega

lemma it6 {n : ℤ} (h : n % 16 = 7) : f^[6] n = (9 * n + 1) / 16 := by
  show f (f (f (f (f (f n))))) = _
  have e1 : f n = 3 * n + 1 := f_odd (by omega)
  have e2 : f (3 * n + 1) = -((3 * n + 1) / 2) := f_even (by omega)
  generalize hx2 : -((3 * n + 1) / 2) = x2 at e2
  have e3 : f x2 = 3 * x2 + 1 := f_odd (by omega)
  have e4 : f (3 * x2 + 1) = -((3 * x2 + 1) / 2) := f_even (by omega)
  generalize hx4 : -((3 * x2 + 1) / 2) = x4 at e4
  have e5 : f x4 = -(x4 / 2) := f_even (by omega)
  generalize hx5 : -(x4 / 2) = x5 at e5
  have e6 : f x5 = -(x5 / 2) := f_even (by omega)
  rw [e1, e2, e3, e4, e5, e6]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a383131.main := by
  intro h1 h2 h3
  have key : ∀ N : ℕ, ∀ n : ℤ, n.natAbs = N → n ≠ 0 → ∃ k : ℕ, f^[k] n = 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro n hN hn
      have desc : ∀ (j : ℕ) (m : ℤ), f^[j] n = m → m ≠ 0 → m.natAbs < N →
          ∃ k : ℕ, f^[k] n = 1 := by
        intro j m hm hm0 hlt
        obtain ⟨k, hk⟩ := ih _ hlt m rfl hm0
        exact ⟨k + j, by rw [Function.iterate_add_apply, hm, hk]⟩
      rcases (by omega : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 16 = 7 ∨ n % 16 = 3 ∨ n % 16 = 11 ∨
          n % 16 = 15) with h | h | h | h | h | h
      · exact desc 1 (-(n / 2)) (f_even h) (by omega) (by omega)
      · by_cases h1' : n = 1
        · exact ⟨0, by simp [h1']⟩
        · exact desc 3 ((3 * n + 1) / 4) (it3 h) (by omega) (by omega)
      · exact desc 6 ((9 * n + 1) / 16) (it6 h) (by omega) (by omega)
      · exact h1 n h
      · exact h2 n h
      · exact h3 n h
  intro n hn
  exact key _ n rfl hn

end OMA.R_oeis_a383131_R1
