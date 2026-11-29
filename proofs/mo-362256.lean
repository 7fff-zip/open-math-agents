import OMAStatements.S_mo_362256

open OMA.S_mo_362256 Finset
open scoped BigOperators

private theorem sum_update {G : Type*} [Group G] [Fintype G]
    {n : ℕ} (j : Fin n) (x : G) (f : (Fin n → G) → ℤ) :
    (∑ v, f (Function.update v j (x * v j))) = ∑ v, f v := by
  let e : (Fin n → G) ≃ (Fin n → G) :=
    Equiv.piCongrRight (fun i => if i = j then Equiv.mulLeft x else Equiv.refl G)
  have he (v : Fin n → G) : Function.update v j (x * v j) = e v := by
    funext i
    by_cases h : i = j
    · subst i
      simp [e]
    · simp [e, h]
  simp_rw [he]
  exact e.sum_comp f

private theorem sum_labels {G : Type*} [Group G] [Fintype G] (χ : G → ℤ)
    {n : ℕ} (a : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (∑ g, weight χ (Equiv.Perm.decomposeFin.symm (a, τ)) g) =
      (Fin.cases (∑ x, χ x) (fun _ => (Fintype.card G : ℤ)) a) *
        ∑ g, weight χ τ g := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => G)).sum_comp, Fintype.sum_prod_type]
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [weight, cycleProducts, Equiv.apply_symm_apply, Fin.consEquiv_apply,
      Fin.cases_zero, Fin.cons_zero, Fin.cons_succ, List.map_cons, List.prod_cons]
    simp_rw [← mul_sum, ← sum_mul]
  · simp only [weight, cycleProducts, Equiv.apply_symm_apply, Fin.consEquiv_apply,
      Fin.cases_succ, Fin.cons_zero, Fin.cons_succ]
    have hh (x : G) :
        (∑ v : Fin n → G, ((cycleProducts n τ (Function.update v j (x * v j))).map χ).prod) =
          ∑ v : Fin n → G, ((cycleProducts n τ v).map χ).prod :=
      sum_update j x (fun v => ((cycleProducts n τ v).map χ).prod)
    simp_rw [hh]
    simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_362256.main := by
  classical
  intro G _ _ χ _ n
  induction n with
  | zero =>
    exact Fintype.sum_unique _ |>.trans (by simp [weight, cycleProducts])
  | succ n ih =>
    rw [prod_range_succ, ← ih, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [sum_labels]
    simp_rw [← mul_sum]
    rw [Fin.sum_univ_succ]
    simp [mul_comm, add_mul, mul_assoc]