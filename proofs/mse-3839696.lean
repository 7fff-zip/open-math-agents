import OMAStatements.S_mse_3839696

open OMA.S_mse_3839696
open ArithmeticFunction

/-- Collect the three coefficient sums of `f n x` into one sum over `k`. -/
theorem f_eq (n : ℕ) (x : ℤ) : f n x = x ^ 4 - x ^ 3 + ∑ k ∈ Finset.Icc 1 ((n - 1) / 2),
    (12 * x ^ 2 - 60 * (k : ℤ) * x + 60 * (k : ℤ) ^ 2) *
      ((sigma 1 k : ℤ) * (sigma 1 (n - k) : ℤ)) := by
  have h : ∀ k : ℕ, (12 * x ^ 2 - 60 * (k : ℤ) * x + 60 * (k : ℤ) ^ 2) *
      ((sigma 1 k : ℤ) * (sigma 1 (n - k) : ℤ))
      = 12 * x ^ 2 * ((k : ℤ) ^ 0 * (sigma 1 k : ℤ) * (sigma 1 (n - k) : ℤ))
        - 60 * x * ((k : ℤ) ^ 1 * (sigma 1 k : ℤ) * (sigma 1 (n - k) : ℤ))
        + 60 * ((k : ℤ) ^ 2 * (sigma 1 k : ℤ) * (sigma 1 (n - k) : ℤ)) := by
    intro k; ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold f a; ring

set_option maxRecDepth 1000000 in
/-- The smallest odd abundant number, `945`, makes the quartic negative:
`f(945) = 945^2 · 944 · (2·945 - σ(945)) / 2 = -12645234000`, since `σ(945) = 1920 > 1890`. -/
theorem f_945_neg : f 945 (945 : ℤ) < 0 := by
  rw [f_eq]; decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3839696.main) := by
  intro h
  have h1 := h 945 ⟨472, by norm_num⟩ (by norm_num)
  have h2 := f_945_neg
  push_cast at h1
  omega
