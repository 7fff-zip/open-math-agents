import OMAStatements.S_mo_269430
import Mathlib

private def suffixIndex {n : ℕ} (i : Fin n) :
    {j : Fin n // i < j} ≃ Fin (n - (i.val + 1)) where
  toFun j := ⟨j.val.val - (i.val + 1), by
    have hj : i.val < j.val.val := j.property
    have h := j.val.isLt
    omega⟩
  invFun k := ⟨⟨i.val + 1 + k.val, by
    have h := k.isLt
    omega⟩, by change i.val < i.val + 1 + k.val; omega⟩
  left_inv j := by
    apply Subtype.ext
    apply Fin.ext
    change i.val + 1 + (j.val.val - (i.val + 1)) = j.val.val
    have hj : i.val < j.val.val := j.property
    omega
  right_inv k := by
    apply Fin.ext
    change i.val + 1 + k.val - (i.val + 1) = k.val
    omega

private def involutionCongr {α β : Type} (e : α ≃ β) :
    {σ : Equiv.Perm α // Function.Involutive σ} ≃
      {σ : Equiv.Perm β // Function.Involutive σ} :=
  Equiv.subtypeEquiv e.permCongr (by
    intro σ
    constructor
    · intro h x
      simpa [Equiv.permCongr_apply] using congrArg e (h (e.symm x))
    · intro h x
      apply e.injective
      simpa [Equiv.permCongr_apply] using h (e x))

private def fixPrefix {n : ℕ} (i : Fin n) :
    {σ : Equiv.Perm {j : Fin n // i < j} // Function.Involutive σ} ≃
    {σ : Equiv.Perm (Fin n) // Function.Involutive σ ∧ ∀ j ≤ i, σ j = j} := by
  have hp (σ : {σ : Equiv.Perm (Fin n) //
      Function.Involutive σ ∧ ∀ j ≤ i, σ j = j}) :
      ∀ j, i < σ.val j ↔ i < j := by
    intro j
    constructor
    · intro h
      by_contra! hj
      rw [σ.property.2 j hj] at h
      exact (not_lt_of_ge hj) h
    · intro h
      by_contra! hj
      have he := σ.property.2 (σ.val j) hj
      rw [σ.property.1 j] at he
      exact (not_lt_of_ge hj) (he ▸ h)
  let extend (σ : {σ : Equiv.Perm {j : Fin n // i < j} // Function.Involutive σ}) :
      {σ : Equiv.Perm (Fin n) // Function.Involutive σ ∧ ∀ j ≤ i, σ j = j} :=
    ⟨Equiv.Perm.ofSubtype σ.val, by
      constructor
      · intro j
        by_cases hj : i < j
        · change Equiv.Perm.ofSubtype σ.val (Equiv.Perm.ofSubtype σ.val j) = j
          rw [Equiv.Perm.ofSubtype_apply_of_mem _ hj,
            Equiv.Perm.ofSubtype_apply_of_mem σ.val (σ.val ⟨j, hj⟩).property]
          exact congrArg Subtype.val (σ.property ⟨j, hj⟩)
        · simp [Equiv.Perm.ofSubtype_apply_of_not_mem σ.val hj]
      · intro j hj
        exact Equiv.Perm.ofSubtype_apply_of_not_mem σ.val (not_lt_of_ge hj)⟩
  let restrict (σ : {σ : Equiv.Perm (Fin n) //
      Function.Involutive σ ∧ ∀ j ≤ i, σ j = j}) :
      {σ : Equiv.Perm {j : Fin n // i < j} // Function.Involutive σ} :=
    ⟨σ.val.subtypePerm (hp σ), fun j => Subtype.ext (σ.property.1 j.val)⟩
  refine ⟨extend, restrict, ?_, ?_⟩
  · intro σ
    apply Subtype.ext
    apply Equiv.ext
    intro j
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype_apply_of_mem σ.val j.property
  · intro σ
    apply Subtype.ext
    apply Equiv.ext
    intro j
    by_cases hj : i < j
    · exact Equiv.Perm.ofSubtype_apply_of_mem (restrict σ).val hj
    · exact (Equiv.Perm.ofSubtype_apply_of_not_mem (restrict σ).val hj).trans
        (σ.property.2 j (le_of_not_gt hj)).symm

private theorem main :
    ∀ n : ℕ,
      Nat.card (Σ i : Fin n, {π : Equiv.Perm (Fin n) //
        Function.Involutive π ∧ ∀ j ≤ i, π j = j}) =
      ∑ j : Fin n, Nat.card {π : Equiv.Perm (Fin j.val) // Function.Involutive π} := by
  intro n
  let I (j : ℕ) := Nat.card {π : Equiv.Perm (Fin j) // Function.Involutive π}
  rw [Nat.card_sigma]
  calc
    _ = ∑ i : Fin n, I (n - (i.val + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.card_congr ((fixPrefix i).symm.trans (involutionCongr (suffixIndex i)))
    _ = ∑ j : Fin n, I j.val := Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
    _ = _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_269430.main := main
