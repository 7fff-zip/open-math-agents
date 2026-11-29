import OMAStatements.S_mo_191824
import Mathlib

/-- The finite product of the factors `1 - X ^ fib k` for `2 ≤ k ≤ J`. -/
noncomputable def OMA.PP (J : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 2 J, (1 - Polynomial.X ^ Nat.fib k : Polynomial ℤ)

theorem OMA.PP_succ (J : ℕ) (hJ : 1 ≤ J) :
    OMA.PP (J + 1) = OMA.PP J * (1 - Polynomial.X ^ Nat.fib (J + 1)) := by
  unfold OMA.PP
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem OMA.PP_small (J : ℕ) (hJ : J ≤ 1) : OMA.PP J = 1 := by
  unfold OMA.PP
  rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]

/-- Multiplying by `1 - X ^ fib (J + 1)` changes the coefficient of `X ^ m` by subtracting the
coefficient of `X ^ (m - fib (J + 1))`. -/
theorem OMA.coeff_PP_succ (J : ℕ) (hJ : 1 ≤ J) (m : ℕ) :
    (OMA.PP (J + 1)).coeff m =
      (OMA.PP J).coeff m -
        (if Nat.fib (J + 1) ≤ m then (OMA.PP J).coeff (m - Nat.fib (J + 1)) else 0) := by
  rw [OMA.PP_succ J hJ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']

/-- Degree bound: `fib 2 + ... + fib J = fib (J + 2) - 2`. -/
theorem OMA.natDegree_PP (J : ℕ) (hJ : 1 ≤ J) :
    (OMA.PP J).natDegree + 2 ≤ Nat.fib (J + 2) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    rw [OMA.PP_small 1 le_rfl]
    simp [Nat.fib_add_two]
  | succ J hJ ih =>
    rw [OMA.PP_succ J hJ]
    have h0 : (1 - Polynomial.X ^ Nat.fib (J + 1) : Polynomial ℤ).natDegree ≤ Nat.fib (J + 1) := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    have h1 : (OMA.PP J * (1 - Polynomial.X ^ Nat.fib (J + 1))).natDegree
        ≤ (OMA.PP J).natDegree + Nat.fib (J + 1) :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left h0 _)
    have h2 : Nat.fib (J + 1 + 2) = Nat.fib (J + 1) + Nat.fib (J + 2) := Nat.fib_add_two
    omega

/-- Key statement: the coefficient of `X ^ (fib n - 1)` in the product up to `J` is odd as soon
as `n ≤ J + 1`. -/
theorem OMA.coeff_PP_odd (J : ℕ) :
    ∀ n : ℕ, 1 ≤ n → n ≤ J + 1 → Odd ((OMA.PP J).coeff (Nat.fib n - 1)) := by
  induction J with
  | zero =>
    intro n h1 h2
    have hn : n = 1 := by omega
    subst hn
    rw [OMA.PP_small 0 (by omega)]
    simp
  | succ J ih =>
    intro n h1 h2
    rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
    · subst hJ0
      rw [OMA.PP_small 1 le_rfl]
      have hn : n = 1 ∨ n = 2 := by omega
      rcases hn with rfl | rfl <;> simp
    · rw [OMA.coeff_PP_succ J hJpos]
      rcases Nat.lt_or_ge n (J + 2) with hlt | hge
      · have hfib : Nat.fib n ≤ Nat.fib (J + 1) := Nat.fib_mono (by omega)
        have hpos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
        rw [if_neg (by omega), sub_zero]
        exact ih n h1 (by omega)
      · have hn : n = J + 2 := by omega
        subst hn
        have hdeg := OMA.natDegree_PP J hJpos
        have hfib : Nat.fib (J + 2) = Nat.fib J + Nat.fib (J + 1) := Nat.fib_add_two
        have hpos : 0 < Nat.fib J := Nat.fib_pos.mpr hJpos
        rw [if_pos (by omega)]
        have hz : (OMA.PP J).coeff (Nat.fib (J + 2) - 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have he : Nat.fib (J + 2) - 1 - Nat.fib (J + 1) = Nat.fib J - 1 := by omega
        rw [hz, he, zero_sub]
        exact (ih J hJpos (by omega)).neg

theorem OMA.solution : type_of% @OMA.S_mo_191824.main := by
  intro n hn
  have hle : n ≤ Nat.fib n + 1 := Nat.le_fib_add_one n
  have hpos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have h := OMA.coeff_PP_odd (Nat.fib n - 1 + 2) n hn (by omega)
  exact h
