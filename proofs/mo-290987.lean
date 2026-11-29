import OMAStatements.S_mo_290987
import Mathlib

private theorem row_bound {n : ℕ} (Q : Finset ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (entries : ∀ i j, A i j ∈ Q) : (Set.range A.row).ncard ≤ Q.card ^ A.rank := by
  classical
  obtain ⟨T,hT,card,sp,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range A.col)
  let idx (w : Set.range A.row) := w.property.choose
  have row_eq (w : Set.range A.row) : A.row (idx w) = w.val := w.property.choose_spec
  let code (w : Set.range A.row) (c : T) : Q := ⟨c.val (idx w), by
    obtain ⟨j,hj⟩ := hT c.property
    rw [← hj]
    exact entries _ _⟩
  have inject : Function.Injective code := by
    intro u v he
    have base (c : Fin n → ℝ) (hc : c ∈ T) : c (idx u) = c (idx v) :=
      congrArg Subtype.val (congrFun he ⟨c,hc⟩)
    have whole (c : Fin n → ℝ) (hc : c ∈ Submodule.span ℝ (T : Set (Fin n → ℝ))) :
        c (idx u) = c (idx v) := by
      induction hc using Submodule.span_induction with
      | mem w hw => exact base w hw
      | zero => rfl
      | add x y _ _ hx hy => simp only [Pi.add_apply,hx,hy]
      | smul a x _ hx => simp only [Pi.smul_apply,hx]
    apply Subtype.ext
    rw [← row_eq u,← row_eq v]
    funext j
    apply whole (A.col j)
    rw [sp]
    exact Submodule.subset_span ⟨j,rfl⟩
  have h := Nat.card_le_card_of_injective code inject
  rw [Nat.card_coe_set_eq] at h
  simpa [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥Q),Nat.card_eq_fintype_card (α := ↥T),
    card, A.rank_eq_finrank_span_cols] using h

theorem OMA.solution : type_of% @OMA.S_mo_290987.main := by
  classical
  intro Q hQ
  constructor
  · intro n A entries
    exact ⟨row_bound Q A entries,by
      simpa only [Matrix.row_transpose,Matrix.rank_transpose] using
        row_bound Q A.transpose (fun i j => entries j i)⟩
  · intro s
    obtain ⟨c,hc⟩ := hQ
    let W := Fin s → Q
    let I := W ⊕ Fin s
    let A : Matrix I I ℝ := fun i j =>
      match i,j with
      | .inl w,.inr k => (w k : ℝ)
      | .inr k,.inl w => (w k : ℝ)
      | _,_ => c
    have symm : A.IsSymm := by
      ext i j
      cases i <;> cases j <;> rfl
    have inc (i j : I) : A i j ∈ Q := by
      cases i <;> cases j <;> first | exact hc | exact Subtype.prop _
    let vec : I → Fin s → ℝ := Sum.elim (fun w k => (w k : ℝ)-c) (fun _ _ => 0)
    let probe : I → Fin s → ℝ := Sum.elim (fun _ _ => 0) (fun j k => if k=j then 1 else 0)
    let X : Matrix I (Unit ⊕ (Fin s ⊕ Fin s)) ℝ := fun i =>
      Sum.elim (fun _ => 1) (Sum.elim (vec i) (probe i))
    let Y : Matrix (Unit ⊕ (Fin s ⊕ Fin s)) I ℝ := fun k j =>
      Sum.elim (fun _ => c) (Sum.elim (probe j) (vec j)) k
    have factor : A = X*Y := by
      ext i j
      rw [Matrix.mul_apply]
      cases i <;> cases j <;>
        simp [A,X,Y,probe,vec,Fintype.sum_sum_type,mul_ite,ite_mul]
    have rk : A.rank ≤ 2*s+1 := by
      rw [factor]
      have ht := (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
      simpa [two_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ht
    let f (w : W) : Set.range A.row := ⟨A.row (.inl w),⟨.inl w,rfl⟩⟩
    have hf : Function.Injective f := by
      intro v w he
      funext k
      exact Subtype.ext (congrFun (congrArg Subtype.val he) (.inr k))
    have size : Q.card^s ≤ (Set.range A.row).ncard := by
      have count := Nat.card_le_card_of_injective f hf
      rw [Nat.card_coe_set_eq] at count
      simpa [W,Nat.card_fun] using count
    refine ⟨A,symm,inc,rk,size,?_⟩
    have eq : A.col = A.row := congrArg Matrix.row symm
    rwa [eq]
