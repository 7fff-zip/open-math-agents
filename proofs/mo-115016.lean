import OMAStatements.S_mo_115016
import Mathlib

private theorem main :
    (∀ (I : Type) [Preorder I] (G : I → Type)
      [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)]
      (f : ∀ i j, i ≤ j → G j →* G i),
      (∀ i j h, Continuous (f i j h)) →
      IsCompact {x : ∀ i, G i | ∀ i j (h : i ≤ j), f i j h (x j) = x i}) ∧
    (let V := ℕ →₀ ZMod 2
     letI : TopologicalSpace V := ⊥
     ∃ K : ℕ → AddSubgroup V,
       Monotone K ∧ (∀ n, IsCompact (K n : Set V)) ∧
       (∀ v : V, ∃ n, v ∈ K n) ∧
       (∀ U : Set V, IsOpen U ↔
         ∀ n, IsOpen ((fun x : K n => (x : V)) ⁻¹' U)) ∧ ¬CompactSpace V) := by
  constructor
  · intro I _ G _ _ _ _ _ f hf
    have he : {x : ∀ i, G i | ∀ i j (h : i ≤ j), f i j h (x j) = x i} =
        ⋂ i, ⋂ j, ⋂ h : i ≤ j, {x : ∀ k, G k | f i j h (x j) = x i} := by
      ext x
      simp
    rw [he]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
      isClosed_eq ((hf i j h).comp (continuous_apply j)) (continuous_apply i)).isCompact
  · let V := ℕ →₀ ZMod 2
    let _ : TopologicalSpace V := ⊥
    let _ : DiscreteTopology V := ⟨rfl⟩
    let K (n : ℕ) : AddSubgroup (ℕ →₀ ZMod 2) :=
      { carrier := {v | ∀ i ≥ n, v i = 0}
        zero_mem' := by simp
        add_mem' := by
          intro a b ha hb i hi
          simp [Finsupp.add_apply, ha i hi, hb i hi]
        neg_mem' := by
          intro a ha i hi
          simp [Finsupp.neg_apply, ha i hi] }
    refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
    · intro n m h v hv i hi
      exact hv i (h.trans hi)
    · intro n
      apply Set.Finite.isCompact
      rw [← Set.finite_coe_iff]
      refine Finite.of_injective (fun x : K n => fun i : Fin n => (x : V) i) ?_
      intro a b hab
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      by_cases hi : i < n
      · exact congrFun hab ⟨i, hi⟩
      · exact (a.property i (le_of_not_gt hi)).trans (b.property i (le_of_not_gt hi)).symm
    · intro v
      refine ⟨v.support.sup id + 1, ?_⟩
      intro i hi
      by_contra hvi
      have hle : i ≤ v.support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hvi)
      omega
    · intro U
      exact ⟨fun _ _ => isOpen_discrete _, fun _ => isOpen_discrete _⟩
    · intro hc
      let _ : CompactSpace V := hc
      let _ : Infinite V := Infinite.of_injective (fun i : ℕ => Finsupp.single i (1 : ZMod 2))
        (Finsupp.single_left_injective (by decide))
      exact (Set.infinite_univ : (Set.univ : Set V).Infinite).not_finite
        (isCompact_iff_finite.mp isCompact_univ)

theorem OMA.solution : type_of% @OMA.S_mo_115016.main := main
