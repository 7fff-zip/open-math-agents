import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R1.H4.R31
-- Graph Parseval: sum over (r, s) of |sum_h e(r h + s xi(h))|^2 = q^3.
-- Proof: |z|^2 = z * conj z, the phase is the standard additive character of ZMod q, conj chi(x) = chi(-x), so the
-- square is a double sum over (h, h') of chi(r (h - h')) * chi(s (xi h - xi h')).  Orthogonality in s leaves
-- xi h = xi h', orthogonality in r leaves h = h', and the diagonal has q terms, each q * q.

namespace OMAW1Parseval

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
    ((‖∑ h : ZMod q, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h : ZMod q, ∑ h' : ZMod q,
        (ZMod.stdAddChar (r * (h - h')) : ℂ) * (ZMod.stdAddChar (s * (ξ h - ξ h')) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun h' _ => ?_))
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem parseval : ∀ (q : ℕ) [Fact q.Prime] (ξ : ZMod q → ZMod q),
    ∑ r : ZMod q, ∑ s : ZMod q,
      ‖∑ h : ZMod q, Complex.exp (2 * π * Complex.I * (((r * h + s * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 =
    (q : ℝ) ^ 3 := by
  intro q _ ξ
  simp_rw [phase_eq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, normsq_expand]
  -- sum over s first (orthogonality in s)
  have step : ∀ r : ZMod q, ∑ s : ZMod q, ∑ h : ZMod q, ∑ h' : ZMod q,
      (ZMod.stdAddChar (r * (h - h')) : ℂ) * (ZMod.stdAddChar (s * (ξ h - ξ h')) : ℂ) =
      ∑ h : ZMod q, ∑ h' : ZMod q, (ZMod.stdAddChar (r * (h - h')) : ℂ) *
        (if ξ h - ξ h' = 0 then (q : ℂ) else 0) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h' _ => ?_)
    rw [← Finset.mul_sum, orth]
  simp_rw [step]
  -- then over r (orthogonality in r)
  rw [Finset.sum_comm]
  have step2 : ∀ h : ZMod q, ∑ r : ZMod q, ∑ h' : ZMod q, (ZMod.stdAddChar (r * (h - h')) : ℂ) *
        (if ξ h - ξ h' = 0 then (q : ℂ) else 0) = (q : ℂ) * (q : ℂ) := by
    intro h
    rw [Finset.sum_comm]
    have hin : ∀ h' : ZMod q, ∑ r : ZMod q, (ZMod.stdAddChar (r * (h - h')) : ℂ) *
        (if ξ h - ξ h' = 0 then (q : ℂ) else 0) =
        (if h - h' = 0 then (q : ℂ) else 0) * (if ξ h - ξ h' = 0 then (q : ℂ) else 0) := by
      intro h'
      rw [← Finset.sum_mul, orth]
    simp_rw [hin]
    rw [Finset.sum_eq_single h]
    · simp
    · intro h' _ hne
      have hd : h - h' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      simp [hd]
    · intro hh
      exact absurd (Finset.mem_univ h) hh
  simp_rw [step2]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  push_cast
  simp only [nsmul_eq_mul]
  ring
end OMAW1Parseval

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31.H2 := by
  intro q _ ξ
  exact OMAW1Parseval.parseval q ξ
