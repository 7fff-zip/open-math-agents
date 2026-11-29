import OMAReductions.R_Andrica_andrica_conjecture_R2

-- Step Andrica.andrica_conjecture.R2.H1: hypothesis H1 of reduction Andrica.andrica_conjecture.R2
-- Credit: @dogaozden

/-- The first 51 primes. -/
def OMA.AndR2H1.L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
lemma OMA.AndR2H1.table : ∀ i < 51,
    Nat.Prime (OMA.AndR2H1.L.getD i 0) ∧ Nat.count Nat.Prime (OMA.AndR2H1.L.getD i 0) = i := by
  decide +kernel

/-- Consecutive gaps on the table: `p ≤ q` and `(q - p - 1)^2 < 4 p`. -/
lemma OMA.AndR2H1.gaps : ∀ n < 50,
    OMA.AndR2H1.L.getD n 0 + 1 ≤ OMA.AndR2H1.L.getD (n + 1) 0 ∧
    (OMA.AndR2H1.L.getD (n + 1) 0 - OMA.AndR2H1.L.getD n 0 - 1) ^ 2 <
      4 * OMA.AndR2H1.L.getD n 0 := by
  decide +kernel

lemma OMA.AndR2H1.nth_eq (i : ℕ) (hi : i < 51) :
    Nat.nth Nat.Prime i = OMA.AndR2H1.L.getD i 0 := by
  obtain ⟨h1, h2⟩ := OMA.AndR2H1.table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- `√q - √p < 1` from `p + 1 ≤ q` and `(q - p - 1)^2 < 4 p`. -/
lemma OMA.AndR2H1.key (p q : ℕ) (hpq : p + 1 ≤ q) (h : (q - p - 1) ^ 2 < 4 * p) :
    Real.sqrt q - Real.sqrt p < 1 := by
  set d := q - p - 1 with hd
  have hq : (q : ℝ) = p + 1 + d := by
    have : q = p + 1 + d := by omega
    rw [this]; push_cast; ring
  have hdr : ((d : ℝ) / 2) ^ 2 < p := by
    have : ((d ^ 2 : ℕ) : ℝ) < ((4 * p : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  have hs : (d : ℝ) / 2 < Real.sqrt p :=
    (Real.lt_sqrt (by positivity)).mpr hdr
  have hsp := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hsp0 := Real.sqrt_nonneg (p : ℝ)
  have hlt : Real.sqrt q < Real.sqrt p + 1 := by
    rw [Real.sqrt_lt' (by positivity), hq]
    nlinarith
  linarith

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2.H1 := by
  intro n hn
  rw [OMA.AndR2H1.nth_eq (n + 1) (by omega), OMA.AndR2H1.nth_eq n (by omega)]
  obtain ⟨h1, h2⟩ := OMA.AndR2H1.gaps n hn
  exact OMA.AndR2H1.key _ _ h1 h2

