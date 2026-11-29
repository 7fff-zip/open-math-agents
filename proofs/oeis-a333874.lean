import OMAStatements.S_oeis_a333874

namespace OMA.A333874

open OMA.S_oeis_a333874

/-- `f n` computed from a list of primes with product `n`. -/
theorem f_of_factors (n : ℕ) (l : List ℕ) (hp : l.prod = n) (hs : ∀ p ∈ l, p.Prime) :
    f n = ∏ p ∈ l.toFinset, (p - 1) := by
  have h : n.primeFactors = l.toFinset :=
    (List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique hp hs)).symm
  rw [f, h]

theorem f_k : f 232158949 = 18524800 := by
  rw [f_of_factors 232158949 [11, 11, 29, 66161] (by norm_num) (by simp; norm_num)]
  decide

theorem f_k_succ : f 232158950 = 18524800 := by
  rw [f_of_factors 232158950 [2, 5, 5, 401, 11579] (by norm_num) (by simp; norm_num)]
  decide

end OMA.A333874

open OMA.S_oeis_a333874 OMA.A333874

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a333874.main) := by
  intro h
  have hd := h 232158949 (by norm_num) (by rw [f_k]; exact f_k_succ.symm)
  rw [f_k] at hd
  exact absurd hd (by norm_num)
