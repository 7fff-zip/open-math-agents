import OMAStatements.S_mo_392522
import Mathlib

open scoped BigOperators
open OMA.S_mo_392522

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392522.main) := by
  intro h
  let v : Series 1 := fun w => if w.length ≤ 1 then 1 else 0
  let y : Series 1 := fun w => if w.length = 1 then 1 else 0
  have hy : v - unit 1 = y := by
    funext w
    cases w with
    | nil => simp [v, unit, y]
    | cons x w =>
      simp [v, unit, y]
  have hp (k : ℕ) (w : List (Fin 1)) :
      tensorPower y k w = if w.length = k then 1 else 0 := by
    induction k generalizing w with
    | zero => simp [tensorPower, unit]
    | succ k ih =>
      rw [tensorPower]
      cases w with
      | nil => simp [y]
      | cons a w =>
        let ws := a :: w
        change (∑ j ∈ Finset.range (ws.length + 1),
            y (ws.take j) * tensorPower y k (ws.drop j)) =
          if ws.length = k + 1 then 1 else 0
        have hn : 1 ≤ ws.length := by simp [ws]
        have hj : 1 ∈ Finset.range (ws.length + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single_of_mem 1 hj]
        · rw [ih]
          have hlen : ws.length - 1 = k ↔ ws.length = k + 1 := by omega
          simp [y, List.length_take, min_eq_left hn, hlen]
        · intro j hmem hne
          have hle : j ≤ ws.length := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
          simp [y, List.length_take, min_eq_left hle, hne]
  have hn (z : Series 1) (n : ℕ) :
      tensorNorm z n = |z (List.ofFn (default : Fin n → Fin 1))| := by
    let _ : Unique (Fin n → Fin 1) := ⟨⟨fun _ => 0⟩, fun f => funext fun i => Subsingleton.elim _ _⟩
    simp [tensorNorm, Finset.univ_unique, Real.sqrt_sq_eq_abs]
  have he : entire v := by
    intro weight _
    apply summable_of_ne_finset_zero (s := Finset.range 2)
    intro n hn'
    have hh : ¬ n ≤ 1 := by
      rw [Finset.mem_range] at hn'
      omega
    simp [hn, v, hh]
  have hlog (n : ℕ) (w : List (Fin 1)) (hw : w.length = n + 1) :
      formalLog v w = (-1 : ℝ) ^ n / (n + 1) := by
    rw [formalLog, hy, hw]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
    · simp [hp, hw]
    · intro k hk hne
      have hh : w.length ≠ k + 1 := by omega
      simp [hp, hh]
  have hs := (h 1).1 v (by simp [v]) he 1 zero_lt_one
  simp only [one_pow, mul_one] at hs
  have ht := (summable_nat_add_iff 1).2 hs
  have hd (n : ℕ) : tensorNorm (formalLog v) (n + 1) = 1 / ((n : ℝ) + 1) := by
    rw [hn, hlog _ _ List.length_ofFn]
    simp [abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  simp_rw [hd] at ht
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa using ht
