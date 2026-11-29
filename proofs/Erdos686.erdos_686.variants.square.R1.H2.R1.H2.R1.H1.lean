import OMAReductions.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1

-- Step Erdos686.erdos_686.variants.square.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos686.erdos_686.variants.square.R1.H2.R1.H2.R1
-- Credit: @dogaozden

/-!
Along the chain, `X^2 = D Y^2 + 1` and `X` is odd (induction, using `x^2 = D + 1`). With
`m = (X - 3) / 2` we get `4 (m + 1)(m + 2) = X^2 - 1 = 4 (n + 1)(n + 2) Y^2`, and `Y ≥ 2` gives
`X ≥ 2n + 7`, i.e. `m ≥ n + 2`.
-/

namespace OMA.R686P

/-- The Pell step for `x = 2n + 3`, `D = 4(n + 1)(n + 2)`. -/
def pell (n : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  ((2 * n + 3) * z.1 + 4 * (n + 1) * (n + 2) * z.2, z.1 + (2 * n + 3) * z.2)

theorem inv (n : ℕ) : ∀ j : ℕ,
    ((pell n)^[j] (1, 0)).1 ^ 2 = 4 * (n + 1) * (n + 2) * ((pell n)^[j] (1, 0)).2 ^ 2 + 1 ∧
      ((pell n)^[j] (1, 0)).1 % 2 = 1
  | 0 => by simp
  | j + 1 => by
    obtain ⟨h, hodd⟩ := inv n j
    rw [Function.iterate_succ_apply']
    generalize (pell n)^[j] (1, 0) = z at h hodd
    obtain ⟨X, Y⟩ := z
    simp only [pell] at h hodd ⊢
    refine ⟨?_, ?_⟩
    · have hz : ((X : ℤ)) ^ 2 = 4 * (n + 1) * (n + 2) * (Y : ℤ) ^ 2 + 1 := by exact_mod_cast h
      have : (((2 * n + 3) * X + 4 * (n + 1) * (n + 2) * Y : ℕ) : ℤ) ^ 2 =
          4 * (n + 1) * (n + 2) * ((X + (2 * n + 3) * Y : ℕ) : ℤ) ^ 2 + 1 := by
        push_cast
        linear_combination ((2 * (n : ℤ) + 3) ^ 2 - 4 * (n + 1) * (n + 2)) * hz
      exact_mod_cast this
    · have e1 : (2 * n + 3) * X = 2 * ((n + 1) * X) + X := by ring
      have e2 : 4 * (n + 1) * (n + 2) * Y = 2 * (2 * (n + 1) * (n + 2) * Y) := by ring
      rw [e1, e2]
      omega

end OMA.R686P

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1.H1 := by
  intro N hN _ ⟨n, j, hNj'⟩
  have hNj : N = ((OMA.R686P.pell n)^[j] (1, 0)).2 ^ 2 := hNj'
  clear hNj'
  obtain ⟨h, hodd⟩ := OMA.R686P.inv n j
  generalize (OMA.R686P.pell n)^[j] (1, 0) = z
    at h hodd hNj
  obtain ⟨X, Y⟩ := z
  simp only at h hodd hNj
  subst hNj
  have hY : 2 ≤ Y := by
    by_contra hy
    push Not at hy
    interval_cases Y <;> simp at hN
  have hX : 2 * n + 5 < X := by
    by_contra hx
    push Not at hx
    have h1 : X ^ 2 ≤ (2 * n + 5) ^ 2 := Nat.pow_le_pow_left hx 2
    have h2 : 4 ≤ Y ^ 2 := by nlinarith
    have h3 : 4 * (n + 1) * (n + 2) * 4 ≤ 4 * (n + 1) * (n + 2) * Y ^ 2 := Nat.mul_le_mul_left _ h2
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, X = 2 * m + 3 := ⟨(X - 3) / 2, by omega⟩
  have hm : (m + 1) * (m + 2) = (n + 1) * (n + 2) * Y ^ 2 := by nlinarith
  refine ⟨2, le_refl _, n, m, by omega, ?_⟩
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]
  rw [Finset.prod_pair (by norm_num), Finset.prod_pair (by norm_num)]
  rw [eq_div_iff (by positivity)]
  have hmq : ((m : ℚ) + 1) * ((m : ℚ) + 2) = ((n : ℚ) + 1) * ((n : ℚ) + 2) * (Y : ℚ) ^ 2 := by
    exact_mod_cast hm
  push_cast
  linear_combination (-1 : ℚ) * hmq
