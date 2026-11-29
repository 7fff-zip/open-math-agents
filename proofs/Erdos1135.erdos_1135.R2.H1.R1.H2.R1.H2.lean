import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1135.erdos_1135.R2.H1.R1.H2.R1
-- Credit: @<handle>
-- H2 := ∀ n s : ℕ, 2048 < n → 1 ≤ s →     (n - s) ^ 6 * (n - 2 + 2 * s) < n ^ 6 * (n - 2)

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1.H2 := by
  -- RESEARCH ATTEMPT (local): cubic comparison, then strict power monotonicity.
  intro n s hn hs
  have hn0 : 0 < n := by omega
  have hb0 : 0 < n-2 := by omega
  by_cases hsn : n ≤ s
  · simpa [Nat.sub_eq_zero_of_le hsn] using mul_pos (pow_pos hn0 6) hb0
  let x := n-s
  have hx : x < n := by dsimp [x]; omega
  have hxn : x ≤ n := hx.le
  have hsum : x+s=n := by dsimp [x]; omega
  have h3 : 2*x ≤ 3*(n-2) := by omega
  have hsquare : x^2 ≤ n^2 := Nat.pow_le_pow_left hxn 2
  have hcross : x^2 ≤ n*x := by nlinarith only [Nat.mul_le_mul_right x hxn]
  have hsum2 : 3*x^2 ≤ n^2+n*x+x^2 := by omega
  have hmul := Nat.mul_le_mul_right (n-2) hsum2
  have hmul2 : 2*x^3 ≤ 3*x^2*(n-2) := by
    nlinarith only [Nat.mul_le_mul_left (x^2) h3]
  have hcoef : 2*s*x^3 ≤ s*(n^2+n*x+x^2)*(n-2) := by
    nlinarith only [Nat.mul_le_mul_left s (hmul2.trans hmul)]
  have hcubic : n^3 = x^3+s*(n^2+n*x+x^2) := by
    rw [← hsum]
    ring
  have hbase : x^3*(n-2+2*s) ≤ n^3*(n-2) := by
    calc
      x^3*(n-2+2*s) = x^3*(n-2)+2*s*x^3 := by ring
      _ ≤ x^3*(n-2)+s*(n^2+n*x+x^2)*(n-2) := Nat.add_le_add_left hcoef _
      _ = (x^3+s*(n^2+n*x+x^2))*(n-2) := by ring
      _ = n^3*(n-2) := by rw [← hcubic]
  have hpow : x^3 < n^3 := Nat.pow_lt_pow_left hx (by decide)
  change x^6*(n-2+2*s) < n^6*(n-2)
  calc
    x^6*(n-2+2*s) = x^3*(x^3*(n-2+2*s)) := by ring
    _ ≤ x^3*(n^3*(n-2)) := Nat.mul_le_mul_left (x^3) hbase
    _ < n^3*(n^3*(n-2)) := mul_lt_mul_of_pos_right hpow (mul_pos (pow_pos hn0 3) hb0)
    _ = n^6*(n-2) := by ring

