import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1

-- Step Firoozbakht.firoozbakht_conjecture.R1.H1: hypothesis H1 of reduction
-- Firoozbakht.firoozbakht_conjecture.R1
-- Credit: @dogaozden

open Real

/-- The first 51 primes. -/
def OMA.FirR1H1.L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
lemma OMA.FirR1H1.table : ∀ i < 51,
    Nat.Prime (OMA.FirR1H1.L.getD i 0) ∧ Nat.count Nat.Prime (OMA.FirR1H1.L.getD i 0) = i := by
  decide +kernel

/-- The integer form of the inequality on the table. -/
lemma OMA.FirR1H1.ineq : ∀ n < 50,
    (OMA.FirR1H1.L.getD (n + 1) 0) ^ (n + 1) < (OMA.FirR1H1.L.getD n 0) ^ (n + 2) := by
  decide +kernel

lemma OMA.FirR1H1.nth_eq (i : ℕ) (hi : i < 51) :
    Nat.nth Prime i = OMA.FirR1H1.L.getD i 0 := by
  have hP : (Prime : ℕ → Prop) = Nat.Prime := funext fun p => propext Nat.prime_iff.symm
  rw [hP]
  obtain ⟨h1, h2⟩ := OMA.FirR1H1.table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- `a^(1/(m+1)) < b^(1/m)` from `a^m < b^(m+1)`. -/
lemma OMA.FirR1H1.key (a b m : ℕ) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (h : a ^ m < b ^ (m + 1)) :
    (a : ℝ) ^ (1 / ((m : ℝ) + 1)) < (b : ℝ) ^ (1 / (m : ℝ)) := by
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb' : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx : ((a : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ (m * (m + 1)) = (a : ℝ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha', ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have hy : ((b : ℝ) ^ (1 / (m : ℝ))) ^ (m * (m + 1)) = (b : ℝ) ^ (m + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb', ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  apply lt_of_pow_lt_pow_left₀ (m * (m + 1)) (Real.rpow_nonneg hb' _)
  rw [hx, hy]
  exact_mod_cast h

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R1.H1 := by
  intro n hn
  unfold Firoozbakht.firoozbakhtSeq
  rw [OMA.FirR1H1.nth_eq (n + 1) (by omega), OMA.FirR1H1.nth_eq n (by omega)]
  have hpos : ∀ i < 51, 0 < OMA.FirR1H1.L.getD i 0 := fun i hi => (OMA.FirR1H1.table i hi).1.pos
  have := OMA.FirR1H1.key (OMA.FirR1H1.L.getD (n + 1) 0) (OMA.FirR1H1.L.getD n 0) (n + 1)
    (hpos _ (by omega)) (hpos _ (by omega)) (by omega) (OMA.FirR1H1.ineq n hn)
  convert this using 3 <;> push_cast <;> ring
