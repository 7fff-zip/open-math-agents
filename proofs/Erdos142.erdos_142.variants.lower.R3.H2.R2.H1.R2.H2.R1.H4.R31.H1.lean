import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1_H4_R31

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R2.H2.R1.H4.R31.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R2.H2.R1.H4.R31
-- Popular differences.  Write D_s(h) = xi(h + s) - xi(h) and c(s, h) = #{h' : D_s(h') = D_s(h)}.
-- A quadruple (h1, h2, h3, h4) with h1 + h2 = h3 + h4 and xi h1 + xi h2 = xi h3 + xi h4 is determined by
-- (s, h3, h2) with s = h1 - h3, and then D_s(h2) = D_s(h3); so the energy is at most the sum over s and h of c(s, h).
-- If s is not popular, every c(s, h) is below theta p / 2, so the inner sum is at most p * theta p / 2; in any case
-- it is at most p * p.  Hence theta p^3 <= #popular * p^2 + theta p^3 / 2, which is the claim.

namespace OMAW1PopDiff

open Filter Real Finset
open scoped BigOperators


theorem popdiff : ∀ (p : ℕ) [Fact p.Prime] (ξ : ZMod p → ZMod p) (θ : ℝ),
    θ * (p : ℝ) ^ 3 ≤
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) →
    θ * (p : ℝ) / 2 ≤
      ((((Finset.univ : Finset (ZMod p)).filter (fun s =>
        ∃ η : ZMod p, θ * (p : ℝ) / 2 ≤
          ((((Finset.univ : Finset (ZMod p)).filter
            (fun h => ξ (h + s) - ξ h = η)).card : ℕ) : ℝ))).card : ℕ) : ℝ) := by
  intro p _ ξ θ hE
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases hθ : θ ≤ 0
  · have h1 : θ * (p : ℝ) / 2 ≤ 0 := by
      have : θ * (p : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ hp0.le
      linarith
    exact h1.trans (Nat.cast_nonneg _)
  have hθ' : 0 < θ := lt_of_not_ge hθ
  set S := (Finset.univ : Finset (ZMod p)).filter (fun s =>
        ∃ η : ZMod p, θ * (p : ℝ) / 2 ≤
          ((((Finset.univ : Finset (ZMod p)).filter
            (fun h => ξ (h + s) - ξ h = η)).card : ℕ) : ℝ)) with hS
  -- quadruples inject into triples (s, h, h') with equal differences
  have hQT : ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card ≤
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun t => ξ (t.2.2 + t.1) - ξ t.2.2 = ξ (t.2.1 + t.1) - ξ t.2.1)).card := by
    apply Finset.card_le_card_of_injOn (fun r => (r.1 - r.2.2.1, r.2.2.1, r.2.1))
    · rintro ⟨a, b, c, d⟩ hr
      have hr' := (Finset.mem_filter.mp hr).2
      dsimp only at hr'
      obtain ⟨h1, h2⟩ := hr'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have e1 : b + (a - c) = d := by linear_combination h1
      have e2 : c + (a - c) = a := by ring
      rw [e1, e2]
      linear_combination (-1 : ZMod p) * h2
    · rintro ⟨a, b, c, d⟩ hr ⟨a', b', c', d'⟩ hr' heq
      have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
      have h' := (Finset.mem_filter.mp (Finset.mem_coe.mp hr')).2
      dsimp only at h h' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨q1, q2, q3⟩ := heq
      obtain ⟨g1, -⟩ := h
      obtain ⟨g1', -⟩ := h'
      have ea : a = a' := by linear_combination q1 + q2
      have ed : d = d' := by linear_combination ea + q3 - q2 - g1 + g1'
      simp only [Prod.mk.injEq]
      exact ⟨ea, q3, q2, ed⟩
  -- the triples, counted as a double sum of fibre sizes
  have hTsum : ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun t => ξ (t.2.2 + t.1) - ξ t.2.2 = ξ (t.2.1 + t.1) - ξ t.2.1)).card : ℕ) : ℝ) =
      ∑ s : ZMod p, ∑ h : ZMod p,
        ((((Finset.univ : Finset (ZMod p)).filter
          (fun h' => ξ (h' + s) - ξ h' = ξ (h + s) - ξ h)).card : ℕ) : ℝ) := by
    simp only [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have hcard : ∀ s h : ZMod p, ((((Finset.univ : Finset (ZMod p)).filter
          (fun h' => ξ (h' + s) - ξ h' = ξ (h + s) - ξ h)).card : ℕ) : ℝ) ≤ (p : ℝ) := by
    intro s h
    have := Finset.card_le_univ ((Finset.univ : Finset (ZMod p)).filter
          (fun h' => ξ (h' + s) - ξ h' = ξ (h + s) - ξ h))
    rw [ZMod.card] at this
    exact_mod_cast this
  have hsmall : ∀ s : ZMod p, s ∉ S → ∀ h : ZMod p, ((((Finset.univ : Finset (ZMod p)).filter
          (fun h' => ξ (h' + s) - ξ h' = ξ (h + s) - ξ h)).card : ℕ) : ℝ) ≤ θ * (p : ℝ) / 2 := by
    intro s hs h
    by_contra hcon
    exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ξ (h + s) - ξ h, le_of_lt (lt_of_not_ge hcon)⟩)
  have hF : ∀ s : ZMod p, ∑ h : ZMod p, ((((Finset.univ : Finset (ZMod p)).filter
          (fun h' => ξ (h' + s) - ξ h' = ξ (h + s) - ξ h)).card : ℕ) : ℝ) ≤
        (if s ∈ S then (p : ℝ) * (p : ℝ) else 0) + (p : ℝ) * (θ * (p : ℝ) / 2) := by
    intro s
    have hnn : 0 ≤ (p : ℝ) * (θ * (p : ℝ) / 2) := by positivity
    by_cases hs : s ∈ S
    · rw [if_pos hs]
      have : ∑ h : ZMod p, ((((Finset.univ : Finset (ZMod p)).filter
          (fun h' => ξ (h' + s) - ξ h' = ξ (h + s) - ξ h)).card : ℕ) : ℝ) ≤ ∑ _h : ZMod p, (p : ℝ) :=
        Finset.sum_le_sum (fun h _ => hcard s h)
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
      linarith
    · rw [if_neg hs, zero_add]
      have : ∑ h : ZMod p, ((((Finset.univ : Finset (ZMod p)).filter
          (fun h' => ξ (h' + s) - ξ h' = ξ (h + s) - ξ h)).card : ℕ) : ℝ) ≤
          ∑ _h : ZMod p, (θ * (p : ℝ) / 2) := Finset.sum_le_sum (fun h _ => hsmall s hs h)
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
      exact this
  have htotal : θ * (p : ℝ) ^ 3 ≤ (S.card : ℝ) * ((p : ℝ) * (p : ℝ)) + (p : ℝ) * ((p : ℝ) * (θ * (p : ℝ) / 2)) := by
    calc θ * (p : ℝ) ^ 3 ≤ _ := hE
      _ ≤ _ := by exact_mod_cast hQT
      _ = _ := hTsum
      _ ≤ ∑ s : ZMod p, ((if s ∈ S then (p : ℝ) * (p : ℝ) else 0) + (p : ℝ) * (θ * (p : ℝ) / 2)) :=
          Finset.sum_le_sum (fun s _ => hF s)
      _ = (S.card : ℝ) * ((p : ℝ) * (p : ℝ)) + (p : ℝ) * ((p : ℝ) * (θ * (p : ℝ) / 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul]
  have hp2 : (0 : ℝ) < (p : ℝ) * (p : ℝ) := by positivity
  have hfin : θ * (p : ℝ) / 2 * ((p : ℝ) * (p : ℝ)) ≤ (S.card : ℝ) * ((p : ℝ) * (p : ℝ)) := by
    nlinarith [htotal]
  exact le_of_mul_le_mul_right hfin hp2
end OMAW1PopDiff

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1_H4_R31.H1 := by
  intro p _ ξ θ hE
  exact OMAW1PopDiff.popdiff p ξ θ hE
