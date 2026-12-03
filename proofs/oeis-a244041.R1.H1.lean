import OMAReductions.R_oeis_a244041_R1
import Mathlib

/-!
# Lower bound for the number of base 4/3 digits

Write `f m = 3 * (m / 4)`. Since `4 * f x ≥ 3 * x - 9`, the quantity `4^i * (f^[i] n + 9)`
is at least `3^i * (n + 9)`. Hence `f^[i] n ≠ 0` for every `i < k` as soon as
`12 * 4^k ≤ n * 3^k`, so the number `c` of indices `i < n` with `f^[i] n ≠ 0` satisfies
`n * 3^(c+1) < 12 * 4^(c+1)`. Taking logarithms gives `log n < log 12 + (c + 1) * log (4/3)`,
which is at most `12 * c` once `n ≥ 16` (then `c ≥ 1`).
-/

namespace OMA.A244041H1

/-- One step of `f` loses at most `9/4` below the factor `3/4`, in integer form. -/
theorem step_lower (x : ℕ) : 3 * (x + 9) ≤ 4 * (3 * (x / 4) + 9) := by omega

/-- `3^i * (n + 9) ≤ 4^i * (f^[i] n + 9)`. -/
theorem iter_lower (n i : ℕ) :
    3 ^ i * (n + 9) ≤ 4 ^ i * ((fun m : ℕ => 3 * (m / 4))^[i] n + 9) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set x := (fun m : ℕ => 3 * (m / 4))^[i] n
    have h := step_lower x
    calc 3 ^ (i + 1) * (n + 9) = 3 * (3 ^ i * (n + 9)) := by ring
      _ ≤ 3 * (4 ^ i * (x + 9)) := Nat.mul_le_mul_left _ ih
      _ = 4 ^ i * (3 * (x + 9)) := by ring
      _ ≤ 4 ^ i * (4 * (3 * (x / 4) + 9)) := Nat.mul_le_mul_left _ h
      _ = 4 ^ (i + 1) * (3 * (x / 4) + 9) := by ring

/-- If `12 * 4^k ≤ n * 3^k`, the first `k` iterates are nonzero. -/
theorem iter_ne_zero (n k i : ℕ) (hk : 12 * 4 ^ k ≤ n * 3 ^ k) (hi : i < k) :
    (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0 := by
  intro h0
  have h1 := iter_lower n i
  rw [h0] at h1
  have e1 : 4 ^ k = 4 ^ i * 4 ^ (k - i) := by
    rw [← pow_add]; congr 1; omega
  have e2 : 3 ^ k = 3 ^ i * 3 ^ (k - i) := by
    rw [← pow_add]; congr 1; omega
  have h34 : 3 ^ (k - i) ≤ 4 ^ (k - i) := Nat.pow_le_pow_left (by norm_num) _
  have hpos : 0 < 3 ^ (k - i) := by positivity
  have h2 : 12 * 4 ^ i * 3 ^ (k - i) ≤ n * 3 ^ i * 3 ^ (k - i) := by
    calc 12 * 4 ^ i * 3 ^ (k - i) ≤ 12 * 4 ^ i * 4 ^ (k - i) := Nat.mul_le_mul_left _ h34
      _ = 12 * 4 ^ k := by rw [e1]; ring
      _ ≤ n * 3 ^ k := hk
      _ = n * 3 ^ i * 3 ^ (k - i) := by rw [e2]; ring
  have h3 : 12 * 4 ^ i ≤ n * 3 ^ i := Nat.le_of_mul_le_mul_right h2 hpos
  have hp : 0 < 4 ^ i := by positivity
  have h4 : n * 3 ^ i ≤ 3 ^ i * (n + 9) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h5 : 12 * 4 ^ i ≤ 4 ^ i * (0 + 9) := le_trans h3 (le_trans h4 h1)
  omega

/-- If `12 * 4^k ≤ n * 3^k`, there are at least `k` digit indices. -/
theorem card_lower (n k : ℕ) (hk : 12 * 4 ^ k ≤ n * 3 ^ k) :
    k ≤ ((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card := by
  have hsub : Finset.range k ⊆
      (Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hne := iter_ne_zero n k i hk hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hne⟩
    have := OMA.R_oeis_a244041_R1.iter_le n i
    omega
  simpa using Finset.card_le_card hsub

end OMA.A244041H1

open OMA.A244041H1 in
theorem OMA.solution : OMA.R_oeis_a244041_R1.H1 := by
  refine ⟨12, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨16, fun n hn => ?_⟩
  set c := ((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card
    with hc
  have hlt : n * 3 ^ (c + 1) < 12 * 4 ^ (c + 1) := by
    by_contra h
    have := card_lower n (c + 1) (not_lt.mp h)
    omega
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0] at hlt
    norm_num at hlt
    omega
  have hreal : (n : ℝ) * 3 ^ (c + 1) < 12 * 4 ^ (c + 1) := by exact_mod_cast hlt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_lt_log (by positivity) hreal
  rw [Real.log_mul hnpos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have h43 : Real.log 4 - Real.log 3 ≤ 1 / 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    linarith
  have h12 : Real.log 12 ≤ 11 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)
    linarith
  have hc1r : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hprod : ((c + 1 : ℕ) : ℝ) * (Real.log 4 - Real.log 3) ≤ ((c + 1 : ℕ) : ℝ) * (1 / 3) :=
    mul_le_mul_of_nonneg_left h43 (by positivity)
  push_cast at hlog hprod
  nlinarith
