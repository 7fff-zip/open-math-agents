import OMAStatements.S_mo_364090
import Mathlib

namespace H364090

open Polynomial

lemma exists_irr (p : ℕ) [Fact p.Prime] :
    ∃ z : ℤ_[p], z ^ 2 - z + ((p : ℤ_[p]) + p) = 0 := by
  have hn : ‖(X ^ 2 - X + (C (p : ℤ) + C (p : ℤ)) : ℤ[X]).aeval (0 : ℤ_[p])‖ <
      ‖(X ^ 2 - X + (C (p : ℤ) + C (p : ℤ)) : ℤ[X]).derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    simp
    rw [PadicInt.norm_lt_one_iff_dvd]
    exact Dvd.intro 2 (by ring)
  obtain ⟨z, hz, -⟩ := hensels_lemma hn
  refine ⟨z, ?_⟩
  simpa using hz

lemma not_rat (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) (hz : z ^ 2 - z + ((p : ℤ_[p]) + p) = 0)
    (q : ℚ) : ((z : ℚ_[p])) ≠ (q : ℚ_[p]) := by
  intro h
  have h1 : ((z ^ 2 - z + ((p : ℤ_[p]) + p) : ℤ_[p]) : ℚ_[p]) = 0 := by rw [hz]; simp
  push_cast at h1
  rw [h] at h1
  have h2 : ((q ^ 2 - q + ((p : ℚ) + p) : ℚ) : ℚ_[p]) = ((0 : ℚ) : ℚ_[p]) := by
    push_cast; exact h1
  have h3 := Rat.cast_injective h2
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  nlinarith [sq_nonneg (q - 1/2)]

lemma lin_indep {p : ℕ} [Fact p.Prime] (w : ℚ_[p]) (hw : ∀ q : ℚ, w ≠ (q : ℚ_[p])) :
    LinearIndepOn ℚ id ({1, w} : Set ℚ_[p]) := by
  refine linearIndepOn_id_pair one_ne_zero ?_
  intro a h
  apply hw a
  rw [← h, Rat.smul_def, mul_one]

lemma key (p : ℕ) [Fact p.Prime] : ∃ (w : ℤ_[p]) (σ : ℚ_[p] ≃ₗ[ℚ] ℚ_[p]),
    σ 1 = (w : ℚ_[p]) ∧ σ (w : ℚ_[p]) = 1 ∧ (w : ℚ_[p]) ^ 2 ≠ 1 := by
  classical
  obtain ⟨z, hz⟩ := exists_irr p
  have hw := not_rat p z hz
  have hs := lin_indep (z : ℚ_[p]) hw
  let b := Module.Basis.extend hs
  have h1 : (1 : ℚ_[p]) ∈ hs.extend (Set.subset_univ _) :=
    hs.subset_extend _ (by simp)
  have h2 : (z : ℚ_[p]) ∈ hs.extend (Set.subset_univ _) :=
    hs.subset_extend _ (by simp)
  let i1 : hs.extend (Set.subset_univ _) := ⟨1, h1⟩
  let i2 : hs.extend (Set.subset_univ _) := ⟨z, h2⟩
  refine ⟨z, b.equiv b (Equiv.swap i1 i2), ?_, ?_, ?_⟩
  · have := b.equiv_apply i1 b (Equiv.swap i1 i2)
    simp only [Equiv.swap_apply_left] at this
    simpa [b, i1, i2] using this
  · have := b.equiv_apply i2 b (Equiv.swap i1 i2)
    simp only [Equiv.swap_apply_right] at this
    simpa [b, i1, i2] using this
  · intro h
    have : ((z : ℚ_[p]) - 1) * ((z : ℚ_[p]) + 1) = 0 := by ring_nf; rw [h]; ring
    rcases mul_eq_zero.1 this with h' | h'
    · exact hw 1 (by simp; linear_combination h')
    · exact hw (-1) (by simp; linear_combination h')

end H364090

theorem OMA.solution : type_of% @OMA.S_mo_364090.main := by
  intro p _
  obtain ⟨w, σ, h1, h2, h3⟩ := H364090.key p
  refine ⟨ℚ_[p], inferInstance, fun a m => (a : ℚ_[p]) * m,
    fun a m => σ ((a : ℚ_[p]) * σ.symm m), ?_, ?_, ?_⟩
  · exact ⟨fun a b m => by push_cast; ring, fun a m n => by ring,
      fun a b m => by push_cast; ring, fun m => by simp⟩
  · refine ⟨fun a b m => ?_, fun a m n => ?_, fun a b m => ?_, fun m => ?_⟩
    · push_cast; rw [add_mul, map_add]
    · rw [map_add, mul_add, map_add]
    · simp only [LinearEquiv.symm_apply_apply]; push_cast; rw [mul_assoc]
    · simp
  · intro h
    have := congrFun (congrFun h w) (w : ℚ_[p])
    have hs : σ.symm (w : ℚ_[p]) = 1 := by rw [← h1]; simp
    simp only [hs, mul_one, h2] at this
    exact h3 (by rw [sq]; exact this)
