import OMAStatements.S_mo_323928
import Mathlib

open OMA.S_mo_323928 Module

-- Yes, always: `K`-linearly independent solutions are `L`-linearly independent, so there are at
-- most `n` of them. Induct on the family. If `v a = ∑ cᵢ vᵢ` over `L` with the `vᵢ` independent
-- over `L`, applying `A` and `σ` gives `∑ (σ cᵢ - cᵢ) σ(vᵢ) = 0`. The vectors `σ(vᵢ)` are again
-- independent over `L` (a left inverse of the matrix of the `vᵢ`, made from coordinate
-- functionals of an extended basis, maps under `σ` to a left inverse of the matrix of the
-- `σ(vᵢ)`). Hence `σ cᵢ = cᵢ`, so all `cᵢ ∈ K`, contradicting independence over `K`.

namespace OMA.P_mo_323928

variable {L : Type} [Field L] (σ : L →+* L) {n : ℕ}

/-- `σ` applied in each coordinate. -/
def sv (x : Fin n → L) : Fin n → L := fun k => σ (x k)

theorem star {ι : Type} (v : ι → Fin n → L) (s : Set ι) (hv : LinearIndepOn L v s) :
    LinearIndepOn L (fun i => sv σ (v i)) s := by
  classical
  rw [linearIndepOn_iff]
  intro l hl hcomb
  have hsupp : ∀ i ∈ l.support, i ∈ s := fun i hi => (Finsupp.mem_supported L l).1 hl hi
  have hS : LinearIndepOn L id (v '' s) := hv.id_image
  ext j
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hj : j ∈ s
  · have hjmem : v j ∈ hS.extend (Set.subset_univ _) :=
      hS.subset_extend (Set.subset_univ _) (Set.mem_image_of_mem v hj)
    let φ := (Basis.extend hS).coord ⟨v j, hjmem⟩
    have hφ : ∀ i ∈ s, φ (v i) = if i = j then 1 else 0 := by
      intro i hi
      have himem : v i ∈ hS.extend (Set.subset_univ _) :=
        hS.subset_extend (Set.subset_univ _) (Set.mem_image_of_mem v hi)
      have hvi : v i = Basis.extend hS ⟨v i, himem⟩ := by
        rw [Basis.extend_apply_self]
      rw [hvi, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : (⟨v i, himem⟩ : hS.extend (Set.subset_univ _)) ≠ ⟨v j, hjmem⟩ := by
          intro h
          exact hij (hv.injOn hi hj (congrArg Subtype.val h))
        rw [if_neg hne, if_neg hij]
    let B : Fin n → L := fun k => φ (fun m => if k = m then 1 else 0)
    have hφsum : ∀ x : Fin n → L, φ x = ∑ k, x k * B k := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ φ x]
      rfl
    have key : ∀ i ∈ s, ∑ k, σ (v i k) * σ (B k) = if i = j then 1 else 0 := by
      intro i hi
      have h1 := hφ i hi
      rw [hφsum] at h1
      have h2 := congrArg σ h1
      rw [map_sum] at h2
      simp only [map_mul] at h2
      rw [h2]
      split_ifs <;> simp
    have hk : ∀ k, ∑ i ∈ l.support, l i * σ (v i k) = 0 := by
      intro k
      have := congrFun hcomb k
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      simpa [sv, Finset.sum_apply] using this
    calc l j = ∑ i ∈ l.support, l i * (if i = j then 1 else 0) := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
          split_ifs with h
          · rfl
          · push_neg at h
            exact h
      _ = ∑ i ∈ l.support, l i * ∑ k, σ (v i k) * σ (B k) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [key i (hsupp i hi)]
      _ = ∑ k, σ (B k) * ∑ i ∈ l.support, l i * σ (v i k) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by simp [hk]
  · by_contra h
    exact hj (hsupp j (Finsupp.mem_support_iff.2 h))

theorem descent {ι : Type} (A : Matrix (Fin n) (Fin n) L) (v : ι → Fin n → L)
    (hsol : ∀ i, A.mulVec (v i) = sv σ (v i)) (s : Finset ι) :
    LinearIndepOn (fixedField σ) v ↑s → LinearIndepOn L v ↑s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.coe_empty]
    exact linearIndepOn_empty L v
  | insert a t ha ih =>
    intro hK
    rw [Finset.coe_insert] at hK ⊢
    have ha' : a ∉ (↑t : Set ι) := by simpa using ha
    rw [linearIndepOn_insert ha'] at hK ⊢
    obtain ⟨hKt, hKa⟩ := hK
    have hLt := ih hKt
    refine ⟨hLt, fun hmem => hKa ?_⟩
    obtain ⟨l, hl, hla⟩ := (Finsupp.mem_span_image_iff_linearCombination L).1 hmem
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hla
    have hsupp : ∀ i ∈ l.support, i ∈ (↑t : Set ι) := fun i hi => (Finsupp.mem_supported L l).1 hl hi
    have e1 : ∀ k, ∑ i ∈ l.support, σ (l i) * σ (v i k) = σ (v a k) := by
      intro k
      rw [← hla]
      simp [Finset.sum_apply, map_sum, map_mul]
    have hA : A.mulVec (v a) = ∑ i ∈ l.support, l i • sv σ (v i) := by
      rw [← hla, Matrix.mulVec_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mulVec_smul, hsol]
    have e2 : ∀ k, ∑ i ∈ l.support, l i * σ (v i k) = σ (v a k) := by
      intro k
      have h1 := congrFun (hsol a) k
      rw [hA] at h1
      simpa [sv, Finset.sum_apply] using h1
    have hfix : ∀ i ∈ l.support, σ (l i) = l i := by
      have hstar := star σ v _ hLt
      rw [linearIndepOn_iff] at hstar
      let l' : ι →₀ L := Finsupp.mapRange (fun x => σ x - x) (by simp) l
      have hl' : l' ∈ Finsupp.supported L L (↑t : Set ι) := by
        rw [Finsupp.mem_supported] at hl ⊢
        exact (Finsupp.support_mapRange).trans hl
      have hcomb : Finsupp.linearCombination L (fun i => sv σ (v i)) l' = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro i; simp)]
        rw [Finsupp.sum]
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sv, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, e1, e2, sub_self]
      have h0 := hstar l' hl' hcomb
      intro i _
      have := congrArg (fun f : ι →₀ L => f i) h0
      simp only [l', Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    rw [← hla]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have hiK : l i ∈ fixedField σ := by
      simp [fixedField, hfix i hi]
    have hvi : v i ∈ Submodule.span (fixedField σ) (v '' ↑t) :=
      Submodule.subset_span ⟨i, hsupp i hi, rfl⟩
    have := Submodule.smul_mem (Submodule.span (fixedField σ) (v '' ↑t))
      (⟨l i, hiK⟩ : fixedField σ) hvi
    exact this

end OMA.P_mo_323928

open OMA.P_mo_323928

theorem OMA.solution : type_of% @OMA.S_mo_323928.main := by
  intro L _ σ n m A v hsol hK
  have hK' : LinearIndepOn (fixedField σ) v ↑(Finset.univ : Finset (Fin m)) := by
    rw [Finset.coe_univ]
    exact linearIndepOn_univ_iff.2 hK
  have hL := descent σ A v hsol Finset.univ hK'
  rw [Finset.coe_univ, linearIndepOn_univ_iff] at hL
  have := hL.fintype_card_le_finrank
  simpa using this
