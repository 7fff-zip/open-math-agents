import FormalConjectures.ErdosProblems.«367»

/-! At most two factors contribute, bounded by the product of the consecutive indices. -/

open Erdos367 Finset

theorem OMA.solution : type_of% @Erdos367.erdos_367.variants.k_le_two := by
  intro k hk
  refine .of_bound 2 (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hb {m} (hm : 0 < m) : B 2 m ≤ m := Nat.le_of_dvd hm
    ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
      (Nat.prod_factorization_pow_eq_self hm.ne').dvd)
  have h₀ := hb (show 0 < n by omega)
  have h₂ := Nat.mul_le_mul h₀ (hb (Nat.succ_pos n))
  simp only [Real.norm_natCast, Real.rpow_two, norm_pow]
  norm_cast
  interval_cases k <;> simp [prod_Ico_succ_top] <;> nlinarith
