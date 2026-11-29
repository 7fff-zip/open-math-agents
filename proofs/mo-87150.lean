import OMAStatements.S_mo_87150
import Mathlib

namespace OMA.P_mo_87150

open IsLocalRing

instance fact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem residue_two : (residue ℤ_[2] (2 : ℤ_[2])) = 0 := by
  rw [residue_eq_zero_iff]
  have h := PadicInt.maximalIdeal_eq_span_p (p := 2)
  rw [h]
  exact_mod_cast Ideal.subset_span (Set.mem_singleton _)

theorem der_zero (D : Derivation ℤ ℤ_[2] (ResidueField ℤ_[2])) : D = 0 := by
  ext x
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
  obtain ⟨y, hy⟩ := hn
  have hx : x = (n : ℤ_[2]) + 2 * y := by
    have : x = (n : ℤ_[2]) + (x - n) := by ring
    rw [this, hy]; push_cast; ring
  rw [hx, D.map_add, D.leibniz]
  have h1 : D (n : ℤ_[2]) = 0 := D.map_natCast n
  have h2 : D (2 : ℤ_[2]) = 0 := by
    have := D.map_natCast 2
    simpa using this
  rw [h1, h2, smul_zero, add_zero, zero_add]
  rw [Algebra.smul_def]
  show (algebraMap ℤ_[2] (ResidueField ℤ_[2])) 2 * D y = 0
  rw [ResidueField.algebraMap_eq, residue_two, zero_mul]

theorem not_field : ¬ IsField ℤ_[2] := by
  intro h
  have h2 : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  obtain ⟨b, hb⟩ := h.mul_inv_cancel h2
  have : IsUnit (2 : ℤ_[2]) := ⟨⟨2, b, hb, by rw [mul_comm]; exact hb⟩, rfl⟩
  have hm : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact_mod_cast Ideal.subset_span (Set.mem_singleton _)
  exact (mem_maximalIdeal _).mp hm this

end OMA.P_mo_87150

open OMA.P_mo_87150 in
theorem OMA.solution : type_of% @OMA.S_mo_87150.main := by
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, der_zero, ?_⟩
  rw [← not_subsingleton_iff_nontrivial, IsLocalRing.subsingleton_cotangentSpace_iff]
  exact not_field
