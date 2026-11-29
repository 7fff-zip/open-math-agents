import OMAStatements.S_mo_418670
import Mathlib

open DihedralGroup

private theorem main :
    letI : TopologicalSpace (DihedralGroup 0) := ⊥
    ∃ (x : DihedralGroup 0) (K : Subgroup (DihedralGroup 0)),
      orderOf x = 2 ∧ IsCompact (K : Set (DihedralGroup 0)) ∧
      (∀ L : Subgroup (DihedralGroup 0), K ≤ L →
        IsCompact (L : Set (DihedralGroup 0)) → L = K) ∧
      (∀ g : DihedralGroup 0, g * x * g⁻¹ ∉ K) ∧
      (∀ (T : Subgroup (DihedralGroup 0)), IsConnected (T : Set (DihedralGroup 0)) →
        ∀ g : DihedralGroup 0, g * x * g⁻¹ ∉ T) := by
  let _ : TopologicalSpace (DihedralGroup 0) := ⊥
  let _ : DiscreteTopology (DihedralGroup 0) := ⟨rfl⟩
  let K : Subgroup (DihedralGroup 0) :=
    { carrier := {1, sr 0}
      one_mem' := by simp
      mul_mem' := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      inv_mem' := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro a (rfl | rfl) <;> simp }
  have onlyZero (L : Subgroup (DihedralGroup 0))
      (hc : IsCompact (L : Set (DihedralGroup 0))) {i : ZMod 0} (hi : r i ∈ L) :
      i = 0 := by
    let _ : Finite L := Set.finite_coe_iff.mpr (isCompact_iff_finite.mp hc)
    have hfin : IsOfFinOrder (r i : DihedralGroup 0) :=
      L.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨r i, hi⟩ : L))
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    rw [r_pow, ← r_zero, r.injEq] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast hk.ne')
  have notIdentity (g : DihedralGroup 0) : g * sr 1 * g⁻¹ ≠ 1 := by
    intro h
    cases g <;> simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr, ← r_zero] at h <;> cases h
  refine ⟨sr 1, K, orderOf_sr 1, ?_, ?_, ?_, ?_⟩
  · change IsCompact ({1, sr 0} : Set (DihedralGroup 0))
    exact ((Set.finite_singleton _).insert _).isCompact
  · intro L hKL hLc
    have hsr : sr 0 ∈ L := hKL (show sr 0 ∈ K by simp [K])
    apply le_antisymm ?_ hKL
    intro y hy
    cases y with
    | r i =>
      have hi := onlyZero L hLc hy
      simp [hi, K]
    | sr i =>
      have hr : r i ∈ L := by simpa using L.mul_mem hsr hy
      have hi := onlyZero L hLc hr
      simp [hi, K]
  · intro g hg
    change g * sr 1 * g⁻¹ = 1 ∨ g * sr 1 * g⁻¹ = sr 0 at hg
    rcases hg with h | h
    · exact notIdentity g h
    · cases g with
      | r i =>
        simp only [inv_r, r_mul_sr, sr_mul_r, sr.injEq] at h
        change (1 : ℤ) - i.valMinAbs + -i.valMinAbs = 0 at h
        omega
      | sr i =>
        simp only [inv_sr, sr_mul_sr, r_mul_sr, sr.injEq] at h
        change i.valMinAbs - (1 - i.valMinAbs) = 0 at h
        omega
  · intro T hc g hg
    exact notIdentity g (hc.isPreconnected.subsingleton hg T.one_mem)

theorem OMA.solution : type_of% @OMA.S_mo_418670.main := main
