import OMAStatements.S_mo_388960
import Mathlib

/-! Disproof: in the space `Fin 3 → ℝ` with the sup norm (the space ℓ∞ of dimension 3) every
basis is extremal. For a vertex `s` of the cube `[-1,1]^3` and a direction `v`, the line
`s + ℝ v` enters the open unit ball only if `s = sgn v` or `s = -sgn v`; three directions exclude
at most six of the eight vertices, and any remaining vertex witnesses extremality. -/

namespace OMA.P_mo_388960

abbrev E := Fin 3 → ℝ

/-- The vertex of the cube with sign pattern `b`. -/
def vert (b : Fin 3 → Bool) : E := fun j => if b j then 1 else -1

/-- The sign pattern of `v`. -/
noncomputable def sgn (v : E) : E := fun j => if 0 < v j then 1 else -1

lemma vert_injective : Function.Injective vert := by
  intro b c h
  funext j
  have := congrFun h j
  unfold vert at this
  cases hb : b j <;> cases hc : c j <;> simp_all <;> norm_num at this

lemma norm_vert (b : Fin 3 → Bool) : ‖vert b‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    unfold vert; split_ifs <;> simp
  · have := norm_le_pi_norm (vert b) 0
    refine le_trans ?_ this
    unfold vert; split_ifs <;> simp

lemma key (b : Fin 3 → Bool) (v : E) (t : ℝ) (h : ‖vert b + t • v‖ < 1) :
    vert b = sgn v ∨ vert b = -sgn v := by
  have hj : ∀ j, |vert b j + t * v j| < 1 := by
    intro j
    have := (pi_norm_lt_iff zero_lt_one).1 h j
    simpa [Real.norm_eq_abs] using this
  rcases lt_trichotomy t 0 with ht | ht | ht
  · left
    funext j
    have := hj j
    unfold vert sgn at *
    rw [abs_lt] at this
    split_ifs at * with h1 h2 h2
    · rfl
    · exfalso; push Not at h2
      nlinarith [mul_nonneg_of_nonpos_of_nonpos ht.le h2]
    · exfalso
      nlinarith [mul_neg_of_neg_of_pos ht h2]
    · rfl
  · exfalso
    subst ht
    simp [norm_vert] at h
  · right
    funext j
    have := hj j
    unfold vert sgn at *
    rw [abs_lt] at this
    simp only [Pi.neg_apply]
    split_ifs at * with h1 h2 h2
    · exfalso
      nlinarith [mul_pos ht h2]
    · norm_num
    · norm_num
    · exfalso; push Not at h2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le h2]

lemma good (ι : Type) [Fintype ι] (hι : Fintype.card ι ≤ 3) (v : ι → E) :
    ∃ b : Fin 3 → Bool, ∀ i, vert b ≠ sgn (v i) ∧ vert b ≠ -sgn (v i) := by
  classical
  let B : Finset E :=
    Finset.univ.image (fun p : ι × Bool => if p.2 then sgn (v p.1) else -sgn (v p.1))
  have hB : B.card ≤ 6 := by
    refine (Finset.card_image_le).trans ?_
    simp [Finset.card_univ, Fintype.card_prod]
    omega
  let V : Finset E := Finset.univ.image vert
  have hV : V.card = 8 := by
    rw [Finset.card_image_of_injective _ vert_injective]
    simp
  obtain ⟨x, hxV, hxB⟩ : ∃ x ∈ V, x ∉ B := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card hc
    omega
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hxV
  refine ⟨b, fun i => ⟨fun h => hxB ?_, fun h => hxB ?_⟩⟩
  · exact Finset.mem_image.2 ⟨(i, true), Finset.mem_univ _, by simp [h]⟩
  · exact Finset.mem_image.2 ⟨(i, false), Finset.mem_univ _, by simp [h]⟩

end OMA.P_mo_388960

open OMA.P_mo_388960 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388960.main) := by
  intro h
  obtain ⟨e, he⟩ := h E
  apply he
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) ≤ 3 := by simp
  obtain ⟨b, hb⟩ := good _ hc (fun i => e i)
  refine ⟨vert b, norm_vert b, fun i t ht => ?_⟩
  rcases ht.lt_or_eq with hlt | heq
  · exfalso
    rcases key b (e i) t hlt with h1 | h1
    · exact (hb i).1 h1
    · exact (hb i).2 h1
  · exact heq
