import OMAStatements.S_oeis_a083514

/-!
Reduction oeis-a083514.R1 of A083514 (iterate x -> (4/3) * ceiling(x) from 3n+1).

On integers the orbit is c -> ceiling(4c/3), and an integer is reached right after a multiple
of 3.  Writing n = 27b + s, the start 3n+1 = 81b + (3s+1) has the first ceilings uniform in b
(the coefficient of b stays divisible by 3 for three steps).  This settles 19 of the 27 classes
of n mod 27 within two to four steps; the reached integer exceeds 3n+1.  The eight classes
s = 2, 3, 6, 8, 11, 21, 24, 26 are left, two per hypothesis.
-/

namespace OMA.R_oeis_a083514_R1

open OMA.S_oeis_a083514

/-- The classes n = 2, 3 (mod 27). -/
def H1 : Prop := ∀ n : ℕ, (n % 27 = 2 ∨ n % 27 = 3) → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
    f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

/-- The classes n = 6, 8 (mod 27). -/
def H2 : Prop := ∀ n : ℕ, (n % 27 = 6 ∨ n % 27 = 8) → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
    f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

/-- The classes n = 11, 21 (mod 27). -/
def H3 : Prop := ∀ n : ℕ, (n % 27 = 11 ∨ n % 27 = 21) → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
    f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

/-- The classes n = 24, 26 (mod 27). -/
def H4 : Prop := ∀ n : ℕ, (n % 27 = 24 ∨ n % 27 = 26) → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
    f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

lemma f_natCast (n : ℕ) : f (n : ℚ) = 4 / 3 * (n : ℚ) := by
  unfold f
  rw [Int.ceil_natCast, Int.cast_natCast]

lemma f_ceil (c : ℤ) (q : ℚ) (h1 : (c : ℚ) - 1 < q) (h2 : q ≤ (c : ℚ)) :
    f q = 4 / 3 * (c : ℚ) := by
  unfold f
  rw [Int.ceil_eq_iff.mpr ⟨h1, h2⟩]

lemma chain2 (n : ℕ) (c1 : ℤ)
    (h1a : (c1 : ℚ) - 1 < 4 / 3 * (n : ℚ)) (h1b : 4 / 3 * (n : ℚ) ≤ (c1 : ℚ)) :
    (f^[2]) (n : ℚ) = 4 / 3 * (c1 : ℚ) := by
  rw [show (f^[2]) (n : ℚ) = f (f (n : ℚ)) from rfl, f_natCast, f_ceil c1 _ h1a h1b]

lemma chain3 (n : ℕ) (c1 c2 : ℤ)
    (h1a : (c1 : ℚ) - 1 < 4 / 3 * (n : ℚ)) (h1b : 4 / 3 * (n : ℚ) ≤ (c1 : ℚ))
    (h2a : (c2 : ℚ) - 1 < 4 / 3 * (c1 : ℚ)) (h2b : 4 / 3 * (c1 : ℚ) ≤ (c2 : ℚ)) :
    (f^[3]) (n : ℚ) = 4 / 3 * (c2 : ℚ) := by
  rw [show (f^[3]) (n : ℚ) = f (f (f (n : ℚ))) from rfl, f_natCast, f_ceil c1 _ h1a h1b,
    f_ceil c2 _ h2a h2b]

lemma chain4 (n : ℕ) (c1 c2 c3 : ℤ)
    (h1a : (c1 : ℚ) - 1 < 4 / 3 * (n : ℚ)) (h1b : 4 / 3 * (n : ℚ) ≤ (c1 : ℚ))
    (h2a : (c2 : ℚ) - 1 < 4 / 3 * (c1 : ℚ)) (h2b : 4 / 3 * (c1 : ℚ) ≤ (c2 : ℚ))
    (h3a : (c3 : ℚ) - 1 < 4 / 3 * (c2 : ℚ)) (h3b : 4 / 3 * (c2 : ℚ) ≤ (c3 : ℚ)) :
    (f^[4]) (n : ℚ) = 4 / 3 * (c3 : ℚ) := by
  rw [show (f^[4]) (n : ℚ) = f (f (f (f (n : ℚ)))) from rfl, f_natCast, f_ceil c1 _ h1a h1b,
    f_ceil c2 _ h2a h2b, f_ceil c3 _ h3a h3b]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a083514.main := by
  intro h1 h2 h3 h4 n
  obtain ⟨b, s, hs, rfl⟩ : ∃ b s, s < 27 ∧ n = 27 * b + s :=
    ⟨n / 27, n % 27, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 27).symm⟩
  interval_cases s
  · refine ⟨3, by norm_num, 192 * b + 4, ?_, by push_cast; omega⟩
    rw [chain3 _ (108 * b + 2) (144 * b + 3)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, by norm_num, 144 * b + 8, ?_, by push_cast; omega⟩
    rw [chain2 _ (108 * b + 6)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h1 _ (by omega)
  · exact h1 _ (by omega)
  · refine ⟨2, by norm_num, 144 * b + 24, ?_, by push_cast; omega⟩
    rw [chain2 _ (108 * b + 18)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, by norm_num, 192 * b + 40, ?_, by push_cast; omega⟩
    rw [chain3 _ (108 * b + 22) (144 * b + 30)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h2 _ (by omega)
  · refine ⟨2, by norm_num, 144 * b + 40, ?_, by push_cast; omega⟩
    rw [chain2 _ (108 * b + 30)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h2 _ (by omega)
  · refine ⟨3, by norm_num, 192 * b + 68, ?_, by push_cast; omega⟩
    rw [chain3 _ (108 * b + 38) (144 * b + 51)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, by norm_num, 144 * b + 56, ?_, by push_cast; omega⟩
    rw [chain2 _ (108 * b + 42)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h3 _ (by omega)
  · refine ⟨4, by norm_num, 256 * b + 120, ?_, by push_cast; omega⟩
    rw [chain4 _ (108 * b + 50) (144 * b + 67) (192 * b + 90)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, by norm_num, 144 * b + 72, ?_, by push_cast; omega⟩
    rw [chain2 _ (108 * b + 54)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, by norm_num, 192 * b + 104, ?_, by push_cast; omega⟩
    rw [chain3 _ (108 * b + 58) (144 * b + 78)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, by norm_num, 256 * b + 148, ?_, by push_cast; omega⟩
    rw [chain4 _ (108 * b + 62) (144 * b + 83) (192 * b + 111)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, by norm_num, 144 * b + 88, ?_, by push_cast; omega⟩
    rw [chain2 _ (108 * b + 66)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, by norm_num, 256 * b + 168, ?_, by push_cast; omega⟩
    rw [chain4 _ (108 * b + 70) (144 * b + 94) (192 * b + 126)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, by norm_num, 192 * b + 132, ?_, by push_cast; omega⟩
    rw [chain3 _ (108 * b + 74) (144 * b + 99)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, by norm_num, 144 * b + 104, ?_, by push_cast; omega⟩
    rw [chain2 _ (108 * b + 78)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, by norm_num, 256 * b + 196, ?_, by push_cast; omega⟩
    rw [chain4 _ (108 * b + 82) (144 * b + 110) (192 * b + 147)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h3 _ (by omega)
  · refine ⟨2, by norm_num, 144 * b + 120, ?_, by push_cast; omega⟩
    rw [chain2 _ (108 * b + 90)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, by norm_num, 192 * b + 168, ?_, by push_cast; omega⟩
    rw [chain3 _ (108 * b + 94) (144 * b + 126)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h4 _ (by omega)
  · refine ⟨2, by norm_num, 144 * b + 136, ?_, by push_cast; omega⟩
    rw [chain2 _ (108 * b + 102)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h4 _ (by omega)

end OMA.R_oeis_a083514_R1

