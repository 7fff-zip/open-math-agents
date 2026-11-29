import OMAStatements.S_mo_411997
import Mathlib

open OMA.S_mo_411997

private lemma geom_fin (u : ℂ) (w : ℕ) : geom u w = ∑ b : Fin w, u^(b:ℕ) := by
  rw [Fin.sum_univ_eq_sum_range]
  by_cases hu : u=1
  · simp [geom,hu]
  · simpa [geom,hu] using (geom_sum_eq hu w).symm

private lemma fourier_count {k m : ℕ} [NeZero m] (a : Fin k → ℤ) (w : Fin k → ℕ) :
    (count m a w : ℂ) = (∑ h : ZMod m, ∏ i, geom (ZMod.stdAddChar ((a i : ZMod m)*h)) (w i)) / m := by
  classical
  let X := (i : Fin k) → Fin (w i)
  let val (x : X) : ZMod m := ∑ i, (a i : ZMod m)*((x i : ℕ) : ZMod m)
  have ortho (v : ZMod m) : (∑ h, ZMod.stdAddChar (v*h)) = if v=0 then (m:ℂ) else 0 := by
    split_ifs with hv
    · simp [hv]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hv)
  have char_sum (s : Finset (Fin k)) (v : Fin k → ZMod m) :
      ZMod.stdAddChar (∑ i ∈ s, v i) = ∏ i ∈ s, ZMod.stdAddChar (v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi,AddChar.map_add_eq_mul,ih]
  have chars (x : X) (h : ZMod m) :
      (∏ i, ZMod.stdAddChar ((a i:ZMod m)*h) ^ (x i:ℕ)) = ZMod.stdAddChar (val x*h) := by
    dsimp [val]
    rw [Finset.sum_mul,char_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
    congr 1
    ring
  apply (eq_div_iff (by exact_mod_cast (NeZero.ne m))).2
  symm
  calc
    _ = ∑ h : ZMod m, ∑ x : X, ZMod.stdAddChar (val x*h) := by
      apply Finset.sum_congr rfl
      intro h _
      simp_rw [geom_fin]
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun x _ => chars x h
    _ = ∑ x : X, (if val x=0 then (m:ℂ) else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => ortho (val x)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [count,val,X]

theorem OMA.solution : type_of% @OMA.S_mo_411997.main := by
  constructor
  · intro k m hm a c _ _
    exact fourier_count a _
  · intro t
    let X := Fin 2 → Fin (t+2)
    let z : X := fun _ => 0
    have only (x : X) : (∑ i, (1:ZMod (3*(t+1))) * (x i:ℕ)) = 0 ↔ x=z := by
      simp only [Fin.sum_univ_two,one_mul,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
      constructor
      · intro dv
        have hx := (x 0).isLt
        have hy := (x 1).isLt
        have sumzero : (x 0:ℕ)+(x 1:ℕ)=0 := by
          by_contra ne
          have := Nat.le_of_dvd (by omega) dv
          omega
        funext i
        apply Fin.ext
        fin_cases i <;> dsimp [z] <;> omega
      · rintro rfl
        simp [z]
    change (Finset.univ.filter (fun x : X => (∑ i, (1:ZMod (3*(t+1))) * (x i:ℕ)) = 0)).card = 1
    apply Finset.card_eq_one.mpr
    refine ⟨z,?_⟩
    ext x
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using only x
