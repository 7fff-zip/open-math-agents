import OMAStatements.S_mo_215600

/-!
A counterexample consisting of the cubic cube graph, K₄,₄ minus a perfect matching.
Each vertex has weight 1/4; the indicator of one side is the second weight.
-/

open scoped BigOperators
open OMA.S_mo_215600

private abbrev V := Bool × Fin 4

private def graph : SimpleGraph V where
  Adj u v := u.1 ≠ v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ ≠ _))

private noncomputable def gamma (_ : V) : ℝ := 1 / 4
private def flag (v : V) : ℝ := if v.1 then 1 else 0

private def opposite (v : V) : Fin 4 ↪ V :=
  ⟨fun i => (!v.1,i), fun _ _ eq => congrArg Prod.snd eq⟩

private theorem neighbors : ∀ v : V,
    Finset.univ.filter (graph.Adj v) = (Finset.univ.erase v.2).map (opposite v) := by decide

private theorem closed_by_side (w : Bool → ℝ) (v : V) :
    closedSum graph (fun u => w u.1) v = w v.1 + 3 * w (!v.1) := by
  rw [closedSum,neighbors,Finset.sum_map]
  change w v.1 + (∑ _i ∈ (Finset.univ : Finset (Fin 4)).erase v.2, w (!v.1)) = _
  simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ v.2),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

private theorem gamma_normalized (v : V) : closedSum graph gamma v = 1 := by
  calc
    _ = (1 / 4 : ℝ) + 3 * (1 / 4) := closed_by_side (fun _ => (1 / 4 : ℝ)) v
    _ = _ := by norm_num

private theorem marked_closed (v : V) :
    closedSum graph (fun u => flag u * gamma u) v =
      if v.1 then 1 / 4 else 3 / 4 := by
  let w := fun side : Bool => (if side then 1 else 0) * (1 / 4 : ℝ)
  calc
    _ = w v.1 + 3 * w (!v.1) := closed_by_side w v
    _ = _ := by cases h : v.1 <;> norm_num [w,h]

private theorem twice_exp_plus : 2 < 2 * Real.exp (-(1 / 4 : ℝ)) + Real.exp (-(3 / 4 : ℝ)) := by
  have y : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 16) y 4
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  have h' := pow_le_pow_left₀ (by positivity) h 3
  rw [← Real.exp_nat_mul] at h'
  norm_num at h' ⊢
  linarith

private theorem summand (v : V) :
    gamma v * Real.exp (-(Real.exp (Real.log 2) - 1) *
      closedSum graph (fun u => flag u * gamma u) v + Real.log 2 * flag v) =
    (1 / 4 : ℝ) * (if v.1 then 2 * Real.exp (-(1 / 4 : ℝ))
                   else Real.exp (-(3 / 4 : ℝ))) := by
  rw [Real.exp_log (by norm_num), marked_closed]
  cases h : v.1
  · norm_num [gamma,flag,h]
  · simp only [gamma,flag,h,if_true,mul_one]
    have e : -(2 - 1 : ℝ) * (1 / 4) + Real.log 2 = Real.log 2 + (-(1 / 4)) := by ring
    rw [e,Real.exp_add,Real.exp_log (by norm_num)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215600.main) := by
  intro main
  have H := main V graph gamma flag 2 (by decide)
    (fun _ => by norm_num [gamma,Set.mem_Icc])
    (fun v => by cases h : v.1 <;> norm_num [flag,h,Set.mem_Icc])
    gamma_normalized (by norm_num [gamma, Finset.sum_const, nsmul_eq_mul, V])
    (Real.log 2) (Real.log_pos (by norm_num))
  simp_rw [summand] at H
  have E : (∑ v : V, (1 / 4 : ℝ) * (if v.1 then 2 * Real.exp (-(1 / 4 : ℝ))
                  else Real.exp (-(3 / 4 : ℝ)))) =
      (2 * Real.exp (-(1 / 4 : ℝ)) + Real.exp (-(3 / 4 : ℝ))) := by
    simp [V, Fintype.sum_prod_type,Finset.sum_const,nsmul_eq_mul]
  rw [E] at H
  norm_num at H
  linarith [twice_exp_plus]

