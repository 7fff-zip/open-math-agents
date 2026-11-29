import OMAStatements.S_mo_424824
import Mathlib

open OMA.S_mo_424824

private lemma stable {n : ℕ} [NeZero n] (H : Module.End ℂ (V n × V n))
    (W : Submodule ℂ (V n × V n)) :
    (grow H W (2*n)).map H ≤ grow H W (2*n) := by
  let p := grow H W
  have step (k : ℕ) : p k ≤ p (k+1) := le_sup_left
  have prop (i j : ℕ) (h : p i = p (i+1)) (hij : i ≤ j) : p j = p (j+1) := by
    induction j, hij using Nat.le_induction with
    | base => exact h
    | succ j _ ih =>
      change p j ⊔ (p j).map H = p (j+1) ⊔ (p (j+1)).map H
      rw [ih]
  have hd : Module.finrank ℂ (V n × V n) = 2*n := by simp [V, Module.finrank_prod, two_mul]
  by_contra h
  have neq : p (2*n) ≠ p (2*n+1) := by
    intro he
    apply h
    change (p (2*n)).map H ≤ p (2*n)
    exact le_sup_right.trans he.symm.le
  have dim (k : ℕ) (hk : k ≤ 2*n+1) : k ≤ Module.finrank ℂ (p k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hl : p k < p (k+1) := lt_of_le_of_ne (step k) (fun he => neq (prop k _ he (by omega)))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Submodule.finrank_lt_finrank_of_lt hl))
  have ub := (p (2*n+1)).finrank_le
  have lb := dim (2*n+1) (by omega)
  omega

private lemma readAt {n : ℕ} (U : Submodule ℂ (V n × V n))
    (h : Function.Bijective (first U)) (v : U) : readRoot U h v.val.1 = v.val.2 := by
  change ((LinearEquiv.ofBijective (first U) h).symm ((LinearEquiv.ofBijective (first U) h) v)).val.2 = _
  rw [LinearEquiv.symm_apply_apply]

theorem OMA.solution : type_of% @OMA.S_mo_424824.main := by
  intro n _ x T
  constructor
  · intro hT
    have inv : T.graph.map (block x) ≤ T.graph := by
      rintro _ ⟨v,hv,rfl⟩
      change convolution x v.1 = T v.2
      change v.2 = T v.1 at hv
      rw [hv, ← hT]
      rfl
    have fixed (k : ℕ) : grow (block x) T.graph k = T.graph := by
      induction k with
      | zero => rfl
      | succ k ih => simp [grow,ih,sup_eq_left.mpr inv]
    refine ⟨T.graph, ?_⟩
    dsimp only
    rw [fixed]
    have bij : Function.Bijective (first T.graph) := by
      constructor
      · intro u v e
        apply Subtype.ext
        exact Prod.ext e ((T.mem_graph_iff _).mp u.property |>.trans
          ((congrArg T e).trans ((T.mem_graph_iff _).mp v.property).symm))
      · intro v
        exact ⟨⟨(v,T v),rfl⟩,rfl⟩
    refine ⟨bij,?_⟩
    apply LinearMap.ext
    intro v
    exact (readAt T.graph bij ⟨(v,T v),rfl⟩).symm
  · rintro ⟨W,h,he⟩
    let U := grow (block x) W (2*n)
    have eqOn (v : U) : T v.val.1 = v.val.2 := he ▸ readAt U h v
    apply LinearMap.ext
    intro v
    obtain ⟨w,hw⟩ := h.surjective v
    change w.val.1 = v at hw
    subst v
    have himg : block x w.val ∈ U := stable (block x) W ⟨w.val,w.property,rfl⟩
    have hh := eqOn ⟨block x w.val,himg⟩
    change T (T w.val.1) = convolution x w.val.1
    rw [eqOn w]
    exact hh
