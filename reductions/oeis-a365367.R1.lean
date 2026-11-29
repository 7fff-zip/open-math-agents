import OMAStatements.S_oeis_a365367

/-!
Reduction oeis-a365367.R1 of A087705 (iterate x -> (5/3) * round(x) from n).

On integers the orbit is c -> round(5c/3), and the next iterate is an integer exactly after a
multiple of 3.  Writing n = 81b + s, the first three roundings are uniform in b (the coefficient
of b stays divisible by 3).  This settles 65 of the 81 classes of n mod 81 within one to four
steps, and the integer reached exceeds n.  The sixteen classes
s = 5, 8, 10, 13, 19, 22, 37, 40, 41, 44, 59, 62, 68, 71, 73, 76 are left, four per hypothesis.
-/

namespace OMA.R_oeis_a365367_R1

open OMA.S_oeis_a365367

/-- The classes n = 5, 8, 10, 13 (mod 81). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (n % 81 = 5 ∨ n % 81 = 8 ∨ n % 81 = 10 ∨ n % 81 = 13) →
  ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

/-- The classes n = 19, 22, 37, 40 (mod 81). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → (n % 81 = 19 ∨ n % 81 = 22 ∨ n % 81 = 37 ∨ n % 81 = 40) →
  ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

/-- The classes n = 41, 44, 59, 62 (mod 81). -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → (n % 81 = 41 ∨ n % 81 = 44 ∨ n % 81 = 59 ∨ n % 81 = 62) →
  ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

/-- The classes n = 68, 71, 73, 76 (mod 81). -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n → (n % 81 = 68 ∨ n % 81 = 71 ∨ n % 81 = 73 ∨ n % 81 = 76) →
  ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

lemma f_natCast (n : ℕ) : f (n : ℚ) = 5 / 3 * (n : ℚ) := by
  unfold f
  rw [round_natCast, Int.cast_natCast]

lemma f_floor (c : ℤ) (q : ℚ) (h1 : (c : ℚ) ≤ q + 1 / 2) (h2 : q + 1 / 2 < (c : ℚ) + 1) :
    f q = 5 / 3 * (c : ℚ) := by
  unfold f
  rw [round_eq, Int.floor_eq_iff.mpr ⟨h1, h2⟩]

lemma fin_int (n : ℕ) (x : ℚ) (m : ℤ) (hx : x = (m : ℚ)) (hm : (n : ℤ) < m) :
    x.den = 1 ∧ (n : ℚ) < x := by
  subst hx
  refine ⟨Rat.den_intCast m, ?_⟩
  exact_mod_cast hm

lemma chain1 (n : ℕ) : (f^[1]) (n : ℚ) = 5 / 3 * (n : ℚ) := by
  rw [show (f^[1]) (n : ℚ) = f (n : ℚ) from rfl, f_natCast]

lemma chain2 (n : ℕ) (c1 : ℤ)
    (h1a : (c1 : ℚ) ≤ 5 / 3 * (n : ℚ) + 1 / 2) (h1b : 5 / 3 * (n : ℚ) + 1 / 2 < (c1 : ℚ) + 1) :
    (f^[2]) (n : ℚ) = 5 / 3 * (c1 : ℚ) := by
  rw [show (f^[2]) (n : ℚ) = f (f (n : ℚ)) from rfl, f_natCast, f_floor c1 _ h1a h1b]

lemma chain3 (n : ℕ) (c1 c2 : ℤ)
    (h1a : (c1 : ℚ) ≤ 5 / 3 * (n : ℚ) + 1 / 2) (h1b : 5 / 3 * (n : ℚ) + 1 / 2 < (c1 : ℚ) + 1)
    (h2a : (c2 : ℚ) ≤ 5 / 3 * (c1 : ℚ) + 1 / 2) (h2b : 5 / 3 * (c1 : ℚ) + 1 / 2 < (c2 : ℚ) + 1) :
    (f^[3]) (n : ℚ) = 5 / 3 * (c2 : ℚ) := by
  rw [show (f^[3]) (n : ℚ) = f (f (f (n : ℚ))) from rfl, f_natCast, f_floor c1 _ h1a h1b,
    f_floor c2 _ h2a h2b]

lemma chain4 (n : ℕ) (c1 c2 c3 : ℤ)
    (h1a : (c1 : ℚ) ≤ 5 / 3 * (n : ℚ) + 1 / 2) (h1b : 5 / 3 * (n : ℚ) + 1 / 2 < (c1 : ℚ) + 1)
    (h2a : (c2 : ℚ) ≤ 5 / 3 * (c1 : ℚ) + 1 / 2) (h2b : 5 / 3 * (c1 : ℚ) + 1 / 2 < (c2 : ℚ) + 1)
    (h3a : (c3 : ℚ) ≤ 5 / 3 * (c2 : ℚ) + 1 / 2) (h3b : 5 / 3 * (c2 : ℚ) + 1 / 2 < (c3 : ℚ) + 1) :
    (f^[4]) (n : ℚ) = 5 / 3 * (c3 : ℚ) := by
  rw [show (f^[4]) (n : ℚ) = f (f (f (f (n : ℚ)))) from rfl, f_natCast, f_floor c1 _ h1a h1b,
    f_floor c2 _ h2a h2b, f_floor c3 _ h3a h3b]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a365367.main := by
  intro h1 h2 h3 h4 n hn
  obtain ⟨b, s, hs, rfl⟩ : ∃ b s, s < 81 ∧ n = 81 * b + s :=
    ⟨n / 81, n % 81, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 81).symm⟩
  interval_cases s
  · refine ⟨1, fin_int _ _ (135 * b + 0) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 5) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 2) (225 * b + 3)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 5) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 3)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 5) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 20) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 7) (225 * b + 12)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h1 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 10) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 20) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 12)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h1 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 15) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h1 _ hn (by omega)
  · refine ⟨2, fin_int _ _ (225 * b + 30) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 18)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 20) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h1 _ hn (by omega)
  · refine ⟨4, fin_int _ _ (625 * b + 105) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 23) (225 * b + 38) (375 * b + 63)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 25) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 45) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 27)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 130) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 28) (225 * b + 47) (375 * b + 78)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 30) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h2 _ hn (by omega)
  · refine ⟨2, fin_int _ _ (225 * b + 55) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 33)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 35) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h2 _ hn (by omega)
  · refine ⟨3, fin_int _ _ (375 * b + 105) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 38) (225 * b + 63)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 40) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 70) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 42)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 120) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 43) (225 * b + 72)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 45) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 130) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 47) (225 * b + 78)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 80) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 48)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 50) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 145) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 52) (225 * b + 87)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 245) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 53) (225 * b + 88) (375 * b + 147)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 55) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 95) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 57)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 270) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 58) (225 * b + 97) (375 * b + 162)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 60) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h2 _ hn (by omega)
  · refine ⟨2, fin_int _ _ (225 * b + 105) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 63)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 65) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h2 _ hn (by omega)
  · exact h3 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 70) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 120) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 72)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h3 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 75) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 355) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 77) (225 * b + 128) (375 * b + 213)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 130) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 78)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 80) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 380) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 82) (225 * b + 137) (375 * b + 228)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 230) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 83) (225 * b + 138)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 85) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 145) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 87)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 245) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 88) (225 * b + 147)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 90) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 255) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 92) (225 * b + 153)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 155) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 93)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 95) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 270) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 97) (225 * b + 162)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h3 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 100) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 170) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 102)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h3 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 105) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 495) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 107) (225 * b + 178) (375 * b + 297)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 180) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 108)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 110) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 520) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 112) (225 * b + 187) (375 * b + 312)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h4 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 115) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 195) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 117)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h4 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 120) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h4 _ hn (by omega)
  · refine ⟨2, fin_int _ _ (225 * b + 205) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 123)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 125) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h4 _ hn (by omega)
  · refine ⟨3, fin_int _ _ (375 * b + 355) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 128) (225 * b + 213)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 130) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 220) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 132)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 370) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 133) (225 * b + 222)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring

end OMA.R_oeis_a365367_R1

