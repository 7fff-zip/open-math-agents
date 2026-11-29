import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31
-- Graph L^4 identity: sum over (r, s) of |sum_h e(r h + s xi(h))|^4 = q^2 * #{additive quadruples of the graph of xi}.
-- Proof: |z|^4 = (z * conj z)^2 and the phase is the standard additive character chi of ZMod q, so the fourth power
-- is a sum over t = (h1, h2, h3, h4) of chi(r (h1 + h2 - h3 - h4)) * chi(s (xi h1 + xi h2 - xi h3 - xi h4)).
-- Orthogonality in s and in r turns each term into q * q or 0 according to the two additive conditions.

namespace OMAW1LFour

open Filter Real Finset
open scoped BigOperators

lemma phase_eq {q : ℕ} [Fact q.Prime] (j : ZMod q) :
    Complex.exp (2 * π * Complex.I * ((j.val : ℕ) : ℂ) / (q : ℂ)) = (ZMod.stdAddChar j : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma orth {q : ℕ} [Fact q.Prime] (b : ZMod q) :
    ∑ x : ZMod q, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)
  simpa [ZMod.card] using h

lemma normsq_expand {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) (r s : ZMod q) :
    ((‖∑ h : ZMod q, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ : ℝ) : ℂ) ^ 2 =
      ∑ h : ZMod q, ∑ h' : ZMod q,
        (ZMod.stdAddChar (r * (h - h')) : ℂ) * (ZMod.stdAddChar (s * (ξ h - ξ h')) : ℂ) := by
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun h' _ => ?_))
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma quad {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) (r s : ZMod q) :
    (∑ h : ZMod q, ∑ h' : ZMod q,
        (ZMod.stdAddChar (r * (h - h')) : ℂ) * (ZMod.stdAddChar (s * (ξ h - ξ h')) : ℂ)) ^ 2 =
      ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
        (ZMod.stdAddChar (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) : ℂ) *
          (ZMod.stdAddChar (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2))) : ℂ) := by
  rw [sq, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem l4 : ∀ (q : ℕ) [Fact q.Prime] (ξ : ZMod q → ZMod q),
    ∑ r : ZMod q, ∑ s : ZMod q,
      ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 4 =
    (q : ℝ) ^ 2 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
          ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2)).card : ℕ) : ℝ) := by
  intro q _ ξ
  simp_rw [phase_eq]
  rw [Finset.card_filter]
  apply Complex.ofReal_injective
  push_cast
  rw [Finset.mul_sum]
  have e4 : ∀ z : ℂ, z ^ 4 = (z ^ 2) ^ 2 := fun z => by ring
  simp_rw [e4, normsq_expand, quad]
  have stepA : ∀ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
      (ZMod.stdAddChar (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) : ℂ) *
        (ZMod.stdAddChar (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2))) : ℂ) =
      ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
        (ZMod.stdAddChar (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) : ℂ) *
          (if ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2) = 0 then (q : ℂ) else 0) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finset.mul_sum, orth]
  simp_rw [stepA]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Finset.sum_mul, orth]
  by_cases h1 : t.1 + t.2.1 = t.2.2.1 + t.2.2.2 <;>
    by_cases h2 : ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2 <;>
    simp [h1, h2, sub_eq_zero, sq]
end OMAW1LFour

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31.H1 := by
  intro q _ ξ
  exact OMAW1LFour.l4 q ξ
