import OMAStatements.S_mo_417447
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finite

open DihedralGroup

namespace OMA.P_mo_417447

/-- Doubling on the infinite dihedral group. -/
def dbl : DihedralGroup 0 → DihedralGroup 0
  | r i => r (2 * i)
  | sr i => sr (2 * i)

def phi : DihedralGroup 0 →* DihedralGroup 0 where
  toFun := dbl
  map_one' := by
    show dbl (r 0) = r 0
    simp [dbl]
  map_mul' := by
    rintro (a | a) (b | b) <;> simp [dbl, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;> ring

lemma phi_inj : Function.Injective phi := by
  rintro (a | a) (b | b) h <;> simp [phi, dbl] at h
  · rw [h]
  · rw [h]

lemma mem_range_r (i : ZMod 0) : r i ∈ phi.range ↔ Even i := by
  constructor
  · rintro ⟨(a | a), h⟩ <;> simp [phi, dbl] at h
    exact ⟨a, by rw [← h]; ring⟩
  · rintro ⟨a, rfl⟩
    exact ⟨r a, by simp [phi, dbl]; ring⟩

lemma mem_range_sr (i : ZMod 0) : sr i ∈ phi.range ↔ Even i := by
  constructor
  · rintro ⟨(a | a), h⟩ <;> simp [phi, dbl] at h
    exact ⟨a, by rw [← h]; ring⟩
  · rintro ⟨a, rfl⟩
    exact ⟨sr a, by simp [phi, dbl]; ring⟩

lemma even_xor (i : ℤ) : Xor (Even (i + 1)) (Even i) := by
  rcases Int.even_or_odd i with h | h
  · exact Or.inr ⟨h, by rw [Int.even_add_one]; exact not_not.2 h⟩
  · exact Or.inl ⟨by rw [Int.even_add_one]; exact Int.not_even_iff_odd.2 h, Int.not_even_iff_odd.2 h⟩

lemma phi_index : phi.range.index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨r 1, ?_⟩
  rintro (b | b)
  · rw [r_mul_r, mem_range_r, mem_range_r]; exact even_xor b
  · rw [sr_mul_r, mem_range_sr, mem_range_sr]; exact even_xor b

lemma fg : Group.FG (DihedralGroup 0) := by
  refine ⟨⟨{sr 0, sr 1}, ?_⟩⟩
  rw [eq_top_iff]
  rintro g -
  have h0 : sr (0 : ZMod 0) ∈ Subgroup.closure (({sr 0, sr 1} : Finset (DihedralGroup 0)) :
      Set (DihedralGroup 0)) := Subgroup.subset_closure (by simp)
  have h1 : sr (1 : ZMod 0) ∈ Subgroup.closure (({sr 0, sr 1} : Finset (DihedralGroup 0)) :
      Set (DihedralGroup 0)) := Subgroup.subset_closure (by simp)
  have hr : ∀ i : ZMod 0, r i ∈ Subgroup.closure (({sr 0, sr 1} : Finset (DihedralGroup 0)) :
      Set (DihedralGroup 0)) := by
    intro i
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    have e : r (k : ZMod 0) = (sr 0 * sr 1 : DihedralGroup 0) ^ k := by
      rw [sr_mul_sr, sub_zero, r_one_zpow]
    rw [e]
    exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ h0 h1) _
  rcases g with i | i
  · exact hr i
  · have e : sr i = sr 0 * r i := by rw [sr_mul_r, zero_add]
    rw [e]
    exact Subgroup.mul_mem _ h0 (hr i)

lemma sq_one (g : DihedralGroup 0) : Abelianization.of g ^ 2 = 1 := by
  have hs : ∀ i : ZMod 0, Abelianization.of (sr i) ^ 2 = 1 := by
    intro i
    rw [← map_pow, pow_two, sr_mul_self, map_one]
  rcases g with i | i
  · have e : r i = sr 0 * sr i := by rw [sr_mul_sr, sub_zero]
    rw [e, map_mul, mul_pow, hs, hs, one_mul]
  · exact hs i

lemma rank_zero : Module.rank ℤ (Additive (Abelianization (DihedralGroup 0))) = 0 := by
  rw [rank_eq_zero_iff]
  intro x
  refine ⟨2, two_ne_zero, ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  have h := sq_one g
  have hx : x = Additive.ofMul (Abelianization.of g) := by
    rw [show Abelianization.of g = Additive.toMul x from hg]; rfl
  rw [hx, ← ofMul_zpow]
  simp [h]

end OMA.P_mo_417447

open OMA.P_mo_417447 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417447.main) := by
  intro h
  have := h (DihedralGroup 0) fg ⟨phi, phi_inj, by rw [phi_index]; norm_num⟩
  rw [rank_zero] at this
  exact lt_irrefl _ this
