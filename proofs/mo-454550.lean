import OMAStatements.S_mo_454550
import Mathlib

open OMA.S_mo_454550

theorem mo454550_coef_id (k i : ℕ) (hi : i ≤ k) :
    ((k + 1).choose i : ℝ) * (k.descFactorial i : ℝ) / (k.factorial : ℝ)
      = (k + 1) * (k.choose i : ℝ) / ((k + 1 - i).factorial : ℝ) := by
  have h1 : (k + 1).choose i * i.factorial * (k + 1 - i).factorial = (k + 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : k.choose i * i.factorial * (k - i).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have h3 : k.descFactorial i * (k - i).factorial = k.factorial :=
    by rw [mul_comm]; exact Nat.factorial_mul_descFactorial hi
  have h4 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have e1 : ((k + 1).choose i : ℝ) * i.factorial * (k + 1 - i).factorial = (k + 1) * k.factorial := by
    exact_mod_cast h1.trans h4
  have e2 : (k.choose i : ℝ) * i.factorial * (k - i).factorial = k.factorial := by exact_mod_cast h2
  have e3 : (k.descFactorial i : ℝ) * (k - i).factorial = k.factorial := by exact_mod_cast h3
  have p1 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have p2 : (0 : ℝ) < (k + 1 - i).factorial := by exact_mod_cast (k + 1 - i).factorial_pos
  have p3 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have p4 : (0 : ℝ) < (k - i).factorial := by exact_mod_cast (k - i).factorial_pos
  rw [div_eq_div_iff p1.ne' p2.ne']
  have : (k.descFactorial i : ℝ) = k.factorial / (k - i).factorial := by
    field_simp; linarith
  rw [this]
  field_simp
  nlinarith [e1, e2]

theorem OMA.solution : type_of% @OMA.S_mo_454550.main := by
  intro F hF hpos n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set L : ℝ → ℝ := fun x => Real.log (F x) with hL
  have hLs : ContDiff ℝ (k + 1 : ℕ) L := (hF (k + 1)).log (fun x => (hpos x).ne')
  have hP : ContDiff ℝ (k + 1 : ℕ) (fun x : ℝ => x ^ k) := contDiff_id.pow k
  simp only [a, b, Nat.add_sub_cancel]
  have hmul : (fun x => x ^ k * Real.log (F x)) = (fun x : ℝ => x ^ k) * L := rfl
  rw [hmul, iteratedDeriv_mul hP.contDiffAt hLs.contDiffAt, Finset.sum_range_succ]
  simp only [iteratedDeriv_pow, one_pow, mul_one, Nat.descFactorial_of_lt (Nat.lt_succ_self k),
    Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi
  have := mo454550_coef_id k i hi'
  have p1 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  push_cast
  calc 1 / (k.factorial : ℝ) * (((k + 1).choose i : ℝ) * (k.descFactorial i : ℝ) * iteratedDeriv (k + 1 - i) L 1)
      = (((k + 1).choose i : ℝ) * (k.descFactorial i : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k + 1 - i) L 1 := by
        field_simp
    _ = ((k : ℝ) + 1) * ((k.choose i : ℝ) * iteratedDeriv (k + 1 - i) L 1 / ((k + 1 - i).factorial : ℝ)) := by
        rw [this]; ring
