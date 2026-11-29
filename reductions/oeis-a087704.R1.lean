import OMAStatements.S_oeis_a087704

-- Reduction oeis-a087704.R1 of A087704 (same map as A087705, port of its R2): iterating x ↦ (5/3)⌊x⌋ from n ≥ 2 reaches an integer
-- larger than n.
-- Credit: @loopstudioapp

/-!
# oeis-a087704: 211 of the 243 residue classes mod 3^5, and the 32 that are left

Put `g y = ⌊5y/3⌋` on `ℕ`. Then `iter n (j+1) = 5 (g^[j] n) / 3`, which is an integer exactly when
`3 ∣ g^[j] n`, and it is then larger than `n` because `g^[j] n ≥ n`. Since
`g (y + 3 s) = g y + 5 s`, we get `g^[j] (y + 3^(j+1) t) = g^[j] y + 3 * 5^j * t`, so
`g^[j] n mod 3` depends only on `n mod 3^(j+1)`. Checking `j ≤ 4` on the 243 residues mod `3^5`
settles every class except 32 (the orbit of `r` under `g` avoids multiples of 3 for five steps).
These 32 classes are left open, grouped by `n mod 9` (they all have `n ≡ 1, 5, 7, 8 mod 9`).
-/

namespace OMA.R_oeis_a087704_R1

open OMA.S_oeis_a087704

/-- The 8 open classes mod 243 with `n ≡ 1 (mod 9)`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 243 ∈ ([1, 10, 55, 64, 82, 136, 172, 226] : List ℕ) →
  ∃ k : ℕ, (iter n k).den = 1 ∧ (n : ℚ) < iter n k

/-- The 8 open classes mod 243 with `n ≡ 5 (mod 9)`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n % 243 ∈ ([41, 59, 68, 113, 122, 140, 194, 230] : List ℕ) →
  ∃ k : ℕ, (iter n k).den = 1 ∧ (n : ℚ) < iter n k

/-- The 8 open classes mod 243 with `n ≡ 7 (mod 9)`. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → n % 243 ∈ ([16, 25, 43, 97, 133, 187, 205, 214] : List ℕ) →
  ∃ k : ℕ, (iter n k).den = 1 ∧ (n : ℚ) < iter n k

/-- The 8 open classes mod 243 with `n ≡ 8 (mod 9)`. -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n → n % 243 ∈ ([26, 80, 98, 107, 152, 161, 179, 233] : List ℕ) →
  ∃ k : ℕ, (iter n k).den = 1 ∧ (n : ℚ) < iter n k


theorem iterate_f (n j : ℕ) : iter n (j + 1) = ((5 * (fun y : ℕ => 5 * y / 3)^[j] n : ℕ) : ℚ) / 3 := by
  induction j with
  | zero =>
    show (5 / 3 : ℚ) * (⌊((n : ℕ) : ℚ)⌋ : ℚ) = _
    simp only [Function.iterate_zero, id_eq, Int.floor_natCast]
    push_cast; ring
  | succ j ih =>
    show (5 / 3 : ℚ) * (⌊iter n (j + 1)⌋ : ℚ) = _
    rw [ih, Function.iterate_succ_apply']
    rw [show ((5 * (fun y : ℕ => 5 * y / 3)^[j] n : ℕ) : ℚ) / 3 = ((5 * (fun y : ℕ => 5 * y / 3)^[j] n : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
      Rat.floor_natCast_div_natCast, ← Int.natCast_div, Int.cast_natCast]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring

lemma g_add (y s : ℕ) : (fun y : ℕ => 5 * y / 3) (y + 3 * s) = (fun y : ℕ => 5 * y / 3) y + 5 * s := by
  show 5 * (y + 3 * s) / 3 = 5 * y / 3 + 5 * s
  rw [show 5 * (y + 3 * s) = 5 * y + 3 * (5 * s) by ring, Nat.add_mul_div_left _ _ (by norm_num)]

lemma g_iter_add (j : ℕ) : ∀ y t : ℕ, (fun y : ℕ => 5 * y / 3)^[j] (y + 3 ^ (j + 1) * t) = (fun y : ℕ => 5 * y / 3)^[j] y + 3 * 5 ^ j * t := by
  induction j with
  | zero => intro y t; simp
  | succ j ih =>
    intro y t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 3 ^ (j + 1 + 1) * t = 3 * (3 ^ (j + 1) * t) by ring]
    have e := g_add y (3 ^ (j + 1) * t)
    simp only at e ⊢
    rw [e, show 5 * (3 ^ (j + 1) * t) = 3 ^ (j + 1) * (5 * t) by ring, ih]
    ring

lemma g_ge (y : ℕ) : y ≤ (fun y : ℕ => 5 * y / 3) y := by
  show y ≤ 5 * y / 3; omega

lemma g_iter_ge (j : ℕ) : ∀ y : ℕ, y ≤ (fun y : ℕ => 5 * y / 3)^[j] y := by
  induction j with
  | zero => intro y; simp
  | succ j ih => intro y; rw [Function.iterate_succ_apply]; exact (g_ge y).trans (ih _)

lemma iter_mod (j r q : ℕ) (hj : j ≤ 4) : (fun y : ℕ => 5 * y / 3)^[j] (r + 243 * q) % 3 = (fun y : ℕ => 5 * y / 3)^[j] r % 3 := by
  have h : 243 * q = 3 ^ (j + 1) * (3 ^ (4 - j) * q) := by
    rw [← mul_assoc, ← pow_add, show j + 1 + (4 - j) = 5 by omega]; norm_num
  rw [h, g_iter_add, show 3 * 5 ^ j * (3 ^ (4 - j) * q) = (5 ^ j * (3 ^ (4 - j) * q)) * 3 by ring,
    Nat.add_mul_mod_self_right]

lemma reach (n j : ℕ) (hn : 2 ≤ n) (h : 3 ∣ (fun y : ℕ => 5 * y / 3)^[j] n) :
    ∃ k : ℕ, (iter n k).den = 1 ∧ (n : ℚ) < iter n k := by
  obtain ⟨k, hk⟩ := h
  have hge := g_iter_ge j n
  refine ⟨j + 1, ?_⟩
  rw [iterate_f, hk, show ((5 * (3 * k) : ℕ) : ℚ) / 3 = ((5 * k : ℕ) : ℚ) by push_cast; ring]
  refine ⟨Rat.den_natCast _, ?_⟩
  exact_mod_cast (show n < 5 * k by omega)

set_option maxRecDepth 100000 in
lemma cover : ∀ r : ℕ, r < 243 →
    r ∈ ([1, 10, 55, 64, 82, 136, 172, 226] : List ℕ) ∨
    r ∈ ([41, 59, 68, 113, 122, 140, 194, 230] : List ℕ) ∨
    r ∈ ([16, 25, 43, 97, 133, 187, 205, 214] : List ℕ) ∨
    r ∈ ([26, 80, 98, 107, 152, 161, 179, 233] : List ℕ) ∨
    (fun y : ℕ => 5 * y / 3)^[0] r % 3 = 0 ∨ (fun y : ℕ => 5 * y / 3)^[1] r % 3 = 0 ∨ (fun y : ℕ => 5 * y / 3)^[2] r % 3 = 0 ∨ (fun y : ℕ => 5 * y / 3)^[3] r % 3 = 0 ∨
    (fun y : ℕ => 5 * y / 3)^[4] r % 3 = 0 := by
  decide

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a087704.main := by
  intro h1 h2 h3 h4 n hn
  have hsplit := Nat.mod_add_div n 243
  have step : ∀ j, j ≤ 4 → (fun y : ℕ => 5 * y / 3)^[j] (n % 243) % 3 = 0 →
      ∃ k : ℕ, (iter n k).den = 1 ∧ (n : ℚ) < iter n k := by
    intro j hj hz
    have e := iter_mod j (n % 243) (n / 243) hj
    rw [hsplit] at e
    exact reach n j hn (Nat.dvd_of_mod_eq_zero (e.trans hz))
  rcases cover (n % 243) (Nat.mod_lt _ (by norm_num)) with
    h | h | h | h | h | h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h
  · exact step 0 (by norm_num) h
  · exact step 1 (by norm_num) h
  · exact step 2 (by norm_num) h
  · exact step 3 (by norm_num) h
  · exact step 4 (by norm_num) h

end OMA.R_oeis_a087704_R1
