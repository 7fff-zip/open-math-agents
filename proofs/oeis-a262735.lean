import OMAStatements.S_oeis_a262735
import Mathlib

open OMA.S_oeis_a262735 Polynomial

theorem OMA.a262735_Tsucc (m k : ℕ) : T (m + 1) k =
    T m k + (if 1 ≤ k then T m (k - 1) else 0) + (if 2 ≤ k then T m (k - 2) else 0) := by
  unfold T
  have h : ((1 + X + X ^ 2 : ℤ[X]) ^ (m + 1)) =
      (1 + X + X ^ 2 : ℤ[X]) ^ m + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 1
        + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2 := by ring
  rw [h, coeff_add, coeff_add, coeff_mul_X_pow', coeff_mul_X_pow']

theorem OMA.a262735_Tzero (m k : ℕ) (h : 2 * m < k) : T m k = 0 := by
  unfold T
  apply coeff_eq_zero_of_natDegree_lt
  have h2 : (1 + X + X ^ 2 : ℤ[X]).natDegree ≤ 2 := by compute_degree
  have h3 : ((1 + X + X ^ 2 : ℤ[X]) ^ m).natDegree ≤ m * 2 :=
    le_trans natDegree_pow_le (Nat.mul_le_mul_left m h2)
  omega

/-- Sum of the even-indexed trinomial coefficients along an antidiagonal. -/
noncomputable def OMA.a262735_E (n : ℕ) : ℤ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, T p.2 (2 * p.1)

/-- Sum of the odd-indexed trinomial coefficients along an antidiagonal. -/
noncomputable def OMA.a262735_O (n : ℕ) : ℤ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, T p.2 (2 * p.1 + 1)

theorem OMA.a262735_Erec (n : ℕ) :
    OMA.a262735_E (n + 2) = OMA.a262735_E (n + 1) + OMA.a262735_O n + OMA.a262735_E n := by
  unfold OMA.a262735_E OMA.a262735_O
  rw [Finset.Nat.sum_antidiagonal_succ' (n := n + 1)]
  simp only [OMA.a262735_Tsucc]
  rw [OMA.a262735_Tzero 0 (2 * (n + 1 + 1)) (by omega), zero_add, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ (n := n)
      (f := fun p => if 1 ≤ 2 * p.1 then T p.2 (2 * p.1 - 1) else 0),
    Finset.Nat.sum_antidiagonal_succ (n := n)
      (f := fun p => if 2 ≤ 2 * p.1 then T p.2 (2 * p.1 - 2) else 0)]
  have e1 : ∀ p : ℕ × ℕ, (if 1 ≤ 2 * (p.1 + 1) then T p.2 (2 * (p.1 + 1) - 1) else 0) =
      T p.2 (2 * p.1 + 1) := by
    intro p
    rw [if_pos (by omega), show 2 * (p.1 + 1) - 1 = 2 * p.1 + 1 by omega]
  have e2 : ∀ p : ℕ × ℕ, (if 2 ≤ 2 * (p.1 + 1) then T p.2 (2 * (p.1 + 1) - 2) else 0) =
      T p.2 (2 * p.1) := by
    intro p
    rw [if_pos (by omega), show 2 * (p.1 + 1) - 2 = 2 * p.1 by omega]
  simp only [e1, e2]
  simp

theorem OMA.a262735_Orec (n : ℕ) :
    OMA.a262735_O (n + 2) = OMA.a262735_O (n + 1) + OMA.a262735_E (n + 1) + OMA.a262735_O n := by
  unfold OMA.a262735_E OMA.a262735_O
  rw [Finset.Nat.sum_antidiagonal_succ' (n := n + 1)]
  simp only [OMA.a262735_Tsucc]
  rw [OMA.a262735_Tzero 0 (2 * (n + 1 + 1) + 1) (by omega), zero_add, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ (n := n)
      (f := fun p => if 2 ≤ 2 * p.1 + 1 then T p.2 (2 * p.1 + 1 - 2) else 0)]
  have e1 : ∀ p : ℕ × ℕ, (if 1 ≤ 2 * p.1 + 1 then T p.2 (2 * p.1 + 1 - 1) else 0) =
      T p.2 (2 * p.1) := by
    intro p
    rw [if_pos (by omega), show 2 * p.1 + 1 - 1 = 2 * p.1 by omega]
  have e2 : ∀ p : ℕ × ℕ, (if 2 ≤ 2 * (p.1 + 1) + 1 then T p.2 (2 * (p.1 + 1) + 1 - 2) else 0) =
      T p.2 (2 * p.1 + 1) := by
    intro p
    rw [if_pos (by omega), show 2 * (p.1 + 1) + 1 - 2 = 2 * p.1 + 1 by omega]
  simp only [e1, e2]
  simp

theorem OMA.a262735_E4 (n : ℕ) : OMA.a262735_E (n + 4) =
    2 * OMA.a262735_E (n + 3) + OMA.a262735_E (n + 2) - OMA.a262735_E (n + 1) - OMA.a262735_E n := by
  have h1 := OMA.a262735_Erec (n + 2)
  have h2 := OMA.a262735_Erec (n + 1)
  have h3 := OMA.a262735_Erec n
  have h4 := OMA.a262735_Orec n
  linarith

theorem OMA.a262735_O4 (n : ℕ) : OMA.a262735_O (n + 4) =
    2 * OMA.a262735_O (n + 3) + OMA.a262735_O (n + 2) - OMA.a262735_O (n + 1) - OMA.a262735_O n := by
  have h1 := OMA.a262735_Orec (n + 2)
  have h2 := OMA.a262735_Orec (n + 1)
  have h3 := OMA.a262735_Orec n
  have h4 := OMA.a262735_Erec (n + 1)
  linarith

theorem OMA.a262735_T00 : T 0 0 = 1 := by simp [T]

theorem OMA.a262735_base : OMA.a262735_E 0 = 1 ∧ OMA.a262735_E 1 = 1 ∧ OMA.a262735_O 0 = 0 ∧
    OMA.a262735_O 1 = 1 := by
  have t01 : T 0 1 = 0 := OMA.a262735_Tzero 0 1 (by norm_num)
  have t02 : T 0 2 = 0 := OMA.a262735_Tzero 0 2 (by norm_num)
  have t03 : T 0 3 = 0 := OMA.a262735_Tzero 0 3 (by norm_num)
  have t10 : T 1 0 = 1 := by rw [OMA.a262735_Tsucc]; simp [OMA.a262735_T00]
  have t11 : T 1 1 = 1 := by rw [OMA.a262735_Tsucc]; simp [OMA.a262735_T00, t01]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OMA.a262735_E, OMA.a262735_T00]
  · simp [OMA.a262735_E, Finset.HasAntidiagonal.antidiagonal, t10, t02]
  · simp [OMA.a262735_O, t01]
  · simp [OMA.a262735_O, Finset.HasAntidiagonal.antidiagonal, t11, t03]

theorem OMA.a262735_main (n : ℕ) : a (n + 1) = OMA.a262735_E n := by
  obtain ⟨e0, e1, o0, o1⟩ := OMA.a262735_base
  have e2 : OMA.a262735_E 2 = 2 := by
    have := OMA.a262735_Erec 0; simp only [zero_add] at this; rw [this, e1, o0, e0]; norm_num
  have o2 : OMA.a262735_O 2 = 2 := by
    have := OMA.a262735_Orec 0; simp only [zero_add] at this; rw [this, o1, e1, o0]; norm_num
  have e3 : OMA.a262735_E 3 = 4 := by
    have := OMA.a262735_Erec 1; rw [this, e2, o1, e1]; norm_num
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [e0]; rfl
    | 1, _ => rw [e1]; rfl
    | 2, _ => rw [e2]; rfl
    | 3, _ => rw [e3]; rfl
    | (k + 4), ih =>
      have h3 := ih (k + 3) (by omega)
      have h2 := ih (k + 2) (by omega)
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hr : a (k + 4 + 1) = 2 * a (k + 3 + 1) + a (k + 2 + 1) - a (k + 1 + 1) - a (k + 1) := by
        show a (k + 1 + 4) = _
        rw [a]
      rw [hr, h3, h2, h1, h0, OMA.a262735_E4]

theorem OMA.solution : type_of% @OMA.S_oeis_a262735.main := by
  intro n
  rw [OMA.a262735_main]
  unfold OMA.a262735_E
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => T j (2 * i)) n]
  symm
  apply Finset.sum_subset
  · intro x hx
    have := Finset.mem_range.mp hx
    exact Finset.mem_range.mpr (by omega)
  · intro x hx hx'
    have h1 := Finset.mem_range.mp hx
    have h2 : ¬ x < n / 2 + 1 := fun h => hx' (Finset.mem_range.mpr h)
    exact OMA.a262735_Tzero (n - x) (2 * x) (by omega)
