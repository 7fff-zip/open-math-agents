import OMAStatements.S_oeis_a160322

namespace OMA.S_oeis_a160322

def twos (n : ℕ) : ℕ := if n = 0 then 0 else (n + 1).factorization 2 + 1

theorem decreases (n : ℕ) (hn : 0 < n) : step n < n ∨ twos (step n) < twos n := by
  by_cases he : 2 ∣ n
  · left
    have hv := Nat.prime_two.factorization_pos_of_dvd (by omega : 3*n+2 ≠ 0)
      (by omega : 2 ∣ 3*n+2)
    have hb := Nat.le_self_pow (Nat.ne_of_gt hv) 2
    have hd := Nat.div_le_div_left (a := 3*n+2) hb (by decide)
    unfold step
    omega
  · right
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hv : (3 * (2*k+1) + 2).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    have hs : step (2*k+1) = 3*k+2 := by simp [step, hv]; omega
    have h2 : (2*k+1+1) = 2*(k+1) := by omega
    have h3 : (3*k+2+1) = 3*(k+1) := by omega
    rw [hs]
    simp only [twos, show 3*k+2 ≠ 0 by omega, show 2*k+1 ≠ 0 by omega, if_false, h2, h3,
      Nat.factorization_mul (by decide : 2 ≠ 0) (Nat.succ_ne_zero k),
      Nat.factorization_mul (by decide : 3 ≠ 0) (Nat.succ_ne_zero k), Finsupp.add_apply]
    have hf2 : Nat.factorization 2 2 = 1 := by simp [Nat.prime_two.factorization]
    have hf3 : Nat.factorization 3 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega

theorem first_one (A : ℕ → ℕ) (n : ℕ) (h : A (step n) < A n) : firstDrop A n 1 := by
  refine ⟨h, ?_⟩
  intro j hj
  by_contra! hz
  have : j = 0 := by omega
  subst j
  exact lt_irrefl (A n) hj

end OMA.S_oeis_a160322

open OMA.S_oeis_a160322

theorem OMA.solution : type_of% @OMA.S_oeis_a160322.main := by
  constructor
  · let A : Fin 2 → ℕ → ℕ := ![id, twos]
    refine ⟨2, by decide, A, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨rfl, fun _ h => h⟩
      · exact ⟨by simp [A, twos], fun n h => by simp [A, twos, h.ne']⟩
    · intro n hn
      constructor
      · rcases decreases n hn with h | h
        · exact ⟨0, first_one _ _ h⟩
        · exact ⟨1, first_one _ _ h⟩
      · rintro k ⟨i, hk⟩
        by_contra! h
        obtain rfl : k = 0 := by omega
        exact lt_irrefl (A i n) hk.1
  · intro reaches
    classical
    let A (n : ℕ) := Nat.find (reaches n)
    refine ⟨A, (Nat.find_eq_zero _).2 rfl, ?_⟩
    intro n hn
    have hz := Nat.find_spec (reaches n)
    change step^[A n] n = 0 at hz
    cases h : A n with
    | zero => rw [h] at hz; exact (hn.ne' hz).elim
    | succ j =>
      rw [h, Function.iterate_succ_apply] at hz
      exact Nat.lt_succ_of_le (Nat.find_min' (reaches (step n)) hz)
