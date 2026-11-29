import OMAStatements.S_mo_315740

-- Disproof of the suspected answer of MathOverflow 315740: for n = 4, v = (1, 2, 3, 4) and the
-- hyperplane x₁ - x₂ - x₃ + x₄ = 0, the 8 permutations sending {1, 4} to {1, 4} or to {2, 3}
-- (as positions) all land in the hyperplane, and 8 > 3! = 6.

namespace OMA.P315740

def vz : Fin 4 → ℤ := ![1, 2, 3, 4]
def wz : Fin 4 → ℤ := ![1, -1, -1, 1]

theorem count_int :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => ∑ i, wz i * vz (σ i) = 0).card = 8 := by
  decide

theorem count_real :
    OMA.S_mo_315740.m (fun i => (vz i : ℝ)) (fun i => (wz i : ℝ)) = 8 := by
  classical
  unfold OMA.S_mo_315740.m
  rw [← count_int]
  congr 1
  apply Finset.filter_congr
  intro σ _
  have h : (∑ i, (wz i : ℝ) * (vz (σ i) : ℝ)) = ((∑ i, wz i * vz (σ i) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [h, Int.cast_eq_zero]

end OMA.P315740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315740.main) := by
  intro h
  have hinj : Function.Injective (fun i => (OMA.P315740.vz i : ℝ)) :=
    (Int.cast_injective (α := ℝ)).comp (show Function.Injective OMA.P315740.vz by decide)
  have hpos : ∀ i, 0 < (fun i => (OMA.P315740.vz i : ℝ)) i := by
    intro i
    have : 0 < OMA.P315740.vz i := by revert i; decide
    show (0 : ℝ) < (OMA.P315740.vz i : ℝ)
    exact_mod_cast this
  have hw : (fun i => (OMA.P315740.wz i : ℝ)) ≠ 0 := by
    intro hw
    have := congrFun hw 0
    simp [OMA.P315740.wz] at this
  have := h 4 _ hinj hpos _ hw
  rw [OMA.P315740.count_real] at this
  norm_num [Nat.factorial] at this
