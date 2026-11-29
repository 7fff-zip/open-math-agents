import OMAStatements.S_mo_159643
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159643.main) := by
  rintro ⟨B,h⟩
  let A : Fin 2 → Fin 2 → ℕ := !![1,1;1,0]
  let t := B 2 2 A + 1
  obtain ⟨q,hq,gt,cong⟩ := Nat.exists_prime_gt_modEq_one 2 (show 2^t ≠ 0 by positivity)
  let P : Fin 2 → ℕ := ![2,q]
  let signs : Fin 2 → ℤ := ![1,-1]
  have hp (j : Fin 2) : (P j).Prime := by fin_cases j <;> simp [P,hq,Nat.prime_two]
  have inj : Function.Injective P := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P] <;> omega
  have used (j : Fin 2) : ∃ i, 0 < A i j := by
    use 0
    fin_cases j <;> decide
  have sgn (i : Fin 2) : signs i = 1 ∨ signs i = -1 := by fin_cases i <;> decide
  have e : (∑ i : Fin 2, signs i * ∏ j : Fin 2, (P j : ℤ)^(A i j)) = (2*(q-1) : ℕ) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num [signs,P,A,Fin.sum_univ_two,Fin.prod_univ_two]
    ring
  have H' := h 2 2 A P hp inj used signs sgn
  dsimp only at H'
  rw [e] at H'
  have upper := H' (by exact_mod_cast (by omega : 2*(q-1) ≠ 0)) (0:Fin 2)
  change padicValNat 2 (2*(q-1)) ≤ B 2 2 A at upper
  have dvd : 2^t ∣ q-1 := (Nat.modEq_iff_dvd' (by omega)).mp cong.symm
  have big := (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1)
    (by omega : 2*(q-1) ≠ 0)).mp (dvd_mul_of_dvd_right dvd 2)
  change B 2 2 A + 1 ≤ _ at big
  omega
