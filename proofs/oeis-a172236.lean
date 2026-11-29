import OMAStatements.S_oeis_a172236

open OMA.S_oeis_a172236

theorem a172236_A_add (n m k : ℕ) : A n (m + k + 1) = A n (m + 1) * A n (k + 1) + A n m * A n k := by
  induction k generalizing m with
  | zero => simp [A]
  | succ k ih =>
    have h := ih (m + 1)
    rw [show m + 1 + k + 1 = m + (k + 1) + 1 by ring] at h
    rw [h, show m + 1 + 1 = m + 2 by ring, show k + 1 + 1 = k + 2 by ring]
    simp only [A]
    ring

theorem a172236_A_coprime (n k : ℕ) : Nat.Coprime (A n k) (A n (k + 1)) := by
  induction k with
  | zero => simp [A]
  | succ k ih =>
    show Nat.Coprime (A n (k + 1)) (A n (k + 2))
    simp only [A]
    rw [show n * A n (k + 1) + A n k = A n k + n * A n (k + 1) by ring]
    rw [Nat.coprime_add_mul_right_right]
    exact ih.symm

theorem a172236_A_gcd_shift (n m k : ℕ) : Nat.gcd (A n (m + k)) (A n k) = Nat.gcd (A n m) (A n k) := by
  cases k with
  | zero => simp [A]
  | succ k =>
    rw [← add_assoc, a172236_A_add]
    rw [Nat.gcd_mul_right_add_left (A n (k + 1)) (A n m * A n k) (A n (m + 1))]
    exact Nat.gcd_mul_left_left_of_gcd_eq_one (a172236_A_coprime n k)

theorem a172236_A_gcd_mul (n x m q : ℕ) : Nat.gcd (A n (x + m * q)) (A n m) = Nat.gcd (A n x) (A n m) := by
  induction q with
  | zero => simp
  | succ q ih => rw [show x + m * (q + 1) = (x + m * q) + m by ring, a172236_A_gcd_shift, ih]

theorem OMA.solution : type_of% @OMA.S_oeis_a172236.main := by
  intro r _ k₁ k₂
  induction k₁, k₂ using Nat.gcd.induction with
  | H0 k => simp [A]
  | H1 m k _ ih =>
    rw [Nat.gcd_rec m k, ← ih]
    have h := a172236_A_gcd_mul r (k % m) m (k / m)
    rw [Nat.mod_add_div] at h
    rw [Nat.gcd_comm, h]

