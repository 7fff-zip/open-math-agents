import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R2_H2_R1_H4_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H1.R2.H2.R1.H4.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H1.R2.H2.R1.H4.R1
-- Credit: @futurum-dev

/-! Fourier analysis on ZMod p x ZMod p. With e the standard additive character and
S(r, s) = sum_h e(r h + s xi(h)), orthogonality of characters gives
sum_(r,s) |S(r,s)|^4 = p^2 E (E the additive energy of the graph of xi) and sum_(r,s) |S(r,s)|^2 = p^3.
Also S(r, 0) = p if r = 0 and 0 otherwise. Taking (r0, s0) with s0 nonzero maximising |S|^2 = M:
p^2 E <= p^4 + M p^3, i.e. E - p^2 <= p M. -/

namespace OMA142Four

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The exponential sum along the graph of xi. -/
noncomputable def S (ξ : ZMod p → ZMod p) (r s : ZMod p) : ℂ :=
  ∑ h : ZMod p, ZMod.stdAddChar (r * h + s * ξ h)

lemma orth (b : ZMod p) :
    ∑ x : ZMod p, (ZMod.stdAddChar (N := p)) (x * b) = if b = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) b (ZMod.isPrimitive_stdAddChar p)
  rw [h, ZMod.card]
  split_ifs <;> simp

lemma orth2 (X Y : ZMod p) :
    ∑ rs : ZMod p × ZMod p, (ZMod.stdAddChar (N := p)) (rs.1 * X + rs.2 * Y)
      = (if X = 0 then (p : ℂ) else 0) * (if Y = 0 then (p : ℂ) else 0) := by
  rw [Fintype.sum_prod_type, ← orth X, ← orth Y, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  rw [AddChar.map_add_eq_mul]

lemma pair_expand (ξ : ZMod p → ZMod p) (r s : ZMod p) :
    S ξ r s * (starRingEnd ℂ) (S ξ r s)
      = ∑ ac : ZMod p × ZMod p,
          (ZMod.stdAddChar (N := p)) (r * (ac.1 - ac.2) + s * (ξ ac.1 - ξ ac.2)) := by
  rw [Fintype.sum_prod_type]
  unfold S
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma moment2 (ξ : ZMod p → ZMod p) :
    ∑ rs : ZMod p × ZMod p, S ξ rs.1 rs.2 * (starRingEnd ℂ) (S ξ rs.1 rs.2)
      = (p : ℂ) * ((p : ℂ) * (p : ℂ)) := by
  simp_rw [pair_expand]
  rw [Finset.sum_comm]
  simp_rw [orth2]
  rw [Fintype.sum_prod_type]
  have hin : ∀ a : ZMod p, ∑ c : ZMod p,
      (if a - c = 0 then (p : ℂ) else 0) * (if ξ a - ξ c = 0 then (p : ℂ) else 0)
        = (p : ℂ) * (p : ℂ) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca
      have : a - c ≠ 0 := sub_ne_zero.2 (Ne.symm hca)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hin]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

lemma moment4 (ξ : ZMod p → ZMod p) :
    ∑ rs : ZMod p × ZMod p, (S ξ rs.1 rs.2 * (starRingEnd ℂ) (S ξ rs.1 rs.2)) ^ 2
      = (p : ℂ) * (p : ℂ) *
        (((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
          (fun x => (x.1.1 - x.1.2) + (x.2.1 - x.2.2) = 0 ∧
            (ξ x.1.1 - ξ x.1.2) + (ξ x.2.1 - ξ x.2.2) = 0)).card : ℂ) := by
  have hsq : ∀ rs : ZMod p × ZMod p,
      (S ξ rs.1 rs.2 * (starRingEnd ℂ) (S ξ rs.1 rs.2)) ^ 2
        = ∑ x : (ZMod p × ZMod p) × (ZMod p × ZMod p),
            (ZMod.stdAddChar (N := p)) (rs.1 * ((x.1.1 - x.1.2) + (x.2.1 - x.2.2))
              + rs.2 * ((ξ x.1.1 - ξ x.1.2) + (ξ x.2.1 - ξ x.2.2))) := by
    intro rs
    rw [sq, pair_expand, Finset.sum_mul_sum]
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simp_rw [orth2]
  have hite : ∀ x : (ZMod p × ZMod p) × (ZMod p × ZMod p),
      (if (x.1.1 - x.1.2) + (x.2.1 - x.2.2) = 0 then (p : ℂ) else 0) *
        (if (ξ x.1.1 - ξ x.1.2) + (ξ x.2.1 - ξ x.2.2) = 0 then (p : ℂ) else 0)
      = if ((x.1.1 - x.1.2) + (x.2.1 - x.2.2) = 0 ∧
            (ξ x.1.1 - ξ x.1.2) + (ξ x.2.1 - ξ x.2.2) = 0) then (p : ℂ) * (p : ℂ) else 0 := by
    intro x
    by_cases h1 : (x.1.1 - x.1.2) + (x.2.1 - x.2.2) = 0 <;>
      by_cases h2 : (ξ x.1.1 - ξ x.1.2) + (ξ x.2.1 - ξ x.2.2) = 0 <;> simp [h1, h2]
  simp_rw [hite]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma energy_card (ξ : ZMod p → ZMod p) :
    ((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (fun x => (x.1.1 - x.1.2) + (x.2.1 - x.2.2) = 0 ∧
        (ξ x.1.1 - ξ x.1.2) + (ξ x.2.1 - ξ x.2.2) = 0)).card
    = ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card := by
  refine Finset.card_nbij' (fun x => (x.1.1, x.2.1, x.1.2, x.2.2))
    (fun q => ((q.1, q.2.2.1), (q.2.1, q.2.2.2))) ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)
    · linear_combination hx'.1
    · linear_combination hx'.2
  · intro q hq
    have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)
    · linear_combination hq'.1
    · linear_combination hq'.2
  · intro x _; rfl
  · intro q _; rfl

lemma S_zero (ξ : ZMod p → ZMod p) (r : ZMod p) :
    S ξ r 0 = if r = 0 then (p : ℂ) else 0 := by
  rw [← orth r]
  unfold S
  refine Finset.sum_congr rfl (fun h _ => ?_)
  congr 1
  ring

theorem main (ξ : ZMod p → ZMod p) :
    ∃ r₀ s₀ : ZMod p, s₀ ≠ 0 ∧
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) - (p : ℝ) ^ 2 ≤
        (p : ℝ) * ‖S ξ r₀ s₀‖ ^ 2 := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  set E : ℕ := ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card with hE
  have h4 : ∑ rs : ZMod p × ZMod p, (‖S ξ rs.1 rs.2‖ ^ 2) ^ 2 = (p : ℝ) * (p : ℝ) * (E : ℝ) := by
    have h := moment4 ξ
    rw [energy_card ξ] at h
    simp only [Complex.mul_conj'] at h
    exact_mod_cast h
  have h2 : ∑ rs : ZMod p × ZMod p, ‖S ξ rs.1 rs.2‖ ^ 2 = (p : ℝ) * ((p : ℝ) * (p : ℝ)) := by
    have h := moment2 ξ
    simp only [Complex.mul_conj'] at h
    exact_mod_cast h
  have hne : ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun rs => rs.2 ≠ 0)).Nonempty := by
    haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    exact ⟨(0, 1), Finset.mem_filter.2 ⟨Finset.mem_univ _, one_ne_zero⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun rs : ZMod p × ZMod p => ‖S ξ rs.1 rs.2‖ ^ 2) hne
  have hm2 : m.2 ≠ 0 := (Finset.mem_filter.1 hm).2
  have hM0 : (0 : ℝ) ≤ ‖S ξ m.1 m.2‖ ^ 2 := by positivity
  refine ⟨m.1, m.2, hm2, ?_⟩
  have hterm : ∀ rs : ZMod p × ZMod p, (‖S ξ rs.1 rs.2‖ ^ 2) ^ 2 ≤
      ‖S ξ m.1 m.2‖ ^ 2 * ‖S ξ rs.1 rs.2‖ ^ 2 +
        (if rs = (0, 0) then ((p : ℝ) * (p : ℝ)) * ((p : ℝ) * (p : ℝ)) else 0) := by
    rintro ⟨r, s⟩
    have hn0 : (0 : ℝ) ≤ ‖S ξ r s‖ ^ 2 := by positivity
    have hite : (0 : ℝ) ≤ (if ((r, s) : ZMod p × ZMod p) = (0, 0)
        then ((p : ℝ) * (p : ℝ)) * ((p : ℝ) * (p : ℝ)) else 0) := by
      split_ifs
      · positivity
      · exact le_refl _
    by_cases hs : s = 0
    · subst hs
      by_cases hr : r = 0
      · subst hr
        have hS : S ξ (0 : ZMod p) 0 = (p : ℂ) := by rw [S_zero]; simp
        have hn : ‖S ξ (0 : ZMod p) 0‖ ^ 2 = (p : ℝ) * (p : ℝ) := by
          rw [hS, Complex.norm_natCast]; ring
        simp only [hn, if_true]
        nlinarith [mul_nonneg hM0 (mul_nonneg hp.le hp.le)]
      · have hS : S ξ r 0 = 0 := by rw [S_zero]; simp [hr]
        have hn : ‖S ξ r 0‖ ^ 2 = 0 := by rw [hS]; simp
        simp only [hn]
        have : ((r, (0 : ZMod p)) : ZMod p × ZMod p) ≠ (0, 0) := by
          intro h; exact hr (Prod.ext_iff.1 h).1
        simp [this]
    · have hle : ‖S ξ r s‖ ^ 2 ≤ ‖S ξ m.1 m.2‖ ^ 2 :=
        hmax (r, s) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
      have := mul_le_mul_of_nonneg_right hle hn0
      simp only at this ⊢
      nlinarith
  have hsum : (p : ℝ) * (p : ℝ) * (E : ℝ) ≤
      ‖S ξ m.1 m.2‖ ^ 2 * ((p : ℝ) * ((p : ℝ) * (p : ℝ))) + ((p : ℝ) * (p : ℝ)) * ((p : ℝ) * (p : ℝ)) := by
    rw [← h4, ← h2, Finset.mul_sum]
    calc ∑ rs : ZMod p × ZMod p, (‖S ξ rs.1 rs.2‖ ^ 2) ^ 2
        ≤ ∑ rs : ZMod p × ZMod p, (‖S ξ m.1 m.2‖ ^ 2 * ‖S ξ rs.1 rs.2‖ ^ 2 +
          (if rs = (0, 0) then ((p : ℝ) * (p : ℝ)) * ((p : ℝ) * (p : ℝ)) else 0)) :=
          Finset.sum_le_sum (fun rs _ => hterm rs)
      _ = ∑ rs : ZMod p × ZMod p, ‖S ξ m.1 m.2‖ ^ 2 * ‖S ξ rs.1 rs.2‖ ^ 2
          + ((p : ℝ) * (p : ℝ)) * ((p : ℝ) * (p : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ((0, 0) : ZMod p × ZMod p)]
          simp
  have hpp : (0 : ℝ) < (p : ℝ) * (p : ℝ) := mul_pos hp hp
  have hfin : (p : ℝ) * (p : ℝ) * ((E : ℝ) - (p : ℝ) ^ 2) ≤
      (p : ℝ) * (p : ℝ) * ((p : ℝ) * ‖S ξ m.1 m.2‖ ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hfin hpp

end OMA142Four

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R2_H2_R1_H4_R1.H1 := by
  intro p _ ξ
  obtain ⟨r₀, s₀, hs, h⟩ := OMA142Four.main ξ
  refine ⟨r₀, s₀, hs, ?_⟩
  have hS : ∑ h : ZMod p,
      Complex.exp (2 * Real.pi * Complex.I * (((r₀ * h + s₀ * ξ h).val : ℕ) : ℂ) / (p : ℂ))
        = OMA142Four.S ξ r₀ s₀ := by
    unfold OMA142Four.S
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rw [hS]
  exact h
