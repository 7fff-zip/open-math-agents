import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R9.H2.R2.H2.R3.H1: a popular pair of points in the projective plane. Two
-- planes of W through two non-proportional points of V are proportional (both are proportional to
-- the cross product of the points), hence equal. So for s in B the sets (points of w other than s)
-- x (points of z other than s), over ordered pairs w /= z of planes of W through s, are disjoint,
-- and each has 9 elements: at least 9 D (D - 1) pairs (a, b) per s. Double counting over the pairs
-- (a, b) in V x V gives a pair served by at least 9 |B| D (D - 1) / |V| ^ 2 >= c ^ 3 |V| points s
-- of B, and a /= b because no s can serve a pair (a, a).

namespace OMAStepE101PopularPair3

open Finset
open scoped Classical

/-- Incidence of a projective point and a plane through the origin. -/
def Inc (w v : Fin 3 → ℝ) : Prop := w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0

theorem prop_of_par (u v : Fin 3 → ℝ) (hv : v ≠ 0) (h01 : u 0 * v 1 = u 1 * v 0)
    (h02 : u 0 * v 2 = u 2 * v 0) (h12 : u 1 * v 2 = u 2 * v 1) : ∃ t : ℝ, u = t • v := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := by
        intro h2
        apply hv
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      refine ⟨u 2 / v 2, ?_⟩
      funext i
      fin_cases i
      · show u 0 = u 2 / v 2 * v 0
        rw [div_mul_eq_mul_div, eq_div_iff h2]
        linarith
      · show u 1 = u 2 / v 2 * v 1
        rw [div_mul_eq_mul_div, eq_div_iff h2]
        linarith
      · show u 2 = u 2 / v 2 * v 2
        field_simp
    · refine ⟨u 1 / v 1, ?_⟩
      funext i
      fin_cases i
      · show u 0 = u 1 / v 1 * v 0
        rw [div_mul_eq_mul_div, eq_div_iff h1]
        linarith
      · show u 1 = u 1 / v 1 * v 1
        field_simp
      · show u 2 = u 1 / v 1 * v 2
        rw [div_mul_eq_mul_div, eq_div_iff h1]
        linarith
  · refine ⟨u 0 / v 0, ?_⟩
    funext i
    fin_cases i
    · show u 0 = u 0 / v 0 * v 0
      field_simp
    · show u 1 = u 0 / v 0 * v 1
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linarith
    · show u 2 = u 0 / v 0 * v 2
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linarith

/-- Two planes through two non-proportional points have proportional normals. -/
theorem planes_par (w w' s a : Fin 3 → ℝ) (ha : a ≠ 0) (hsa : ∀ t : ℝ, s ≠ t • a)
    (hws : w 0 * s 0 + w 1 * s 1 + w 2 * s 2 = 0) (hwa : w 0 * a 0 + w 1 * a 1 + w 2 * a 2 = 0)
    (hw's : w' 0 * s 0 + w' 1 * s 1 + w' 2 * s 2 = 0)
    (hw'a : w' 0 * a 0 + w' 1 * a 1 + w' 2 * a 2 = 0) :
    w 0 * w' 1 = w 1 * w' 0 ∧ w 0 * w' 2 = w 2 * w' 0 ∧ w 1 * w' 2 = w 2 * w' 1 := by
  set c0 := s 1 * a 2 - s 2 * a 1 with hc0
  set c1 := s 2 * a 0 - s 0 * a 2 with hc1
  set c2 := s 0 * a 1 - s 1 * a 0 with hc2
  have hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨e0, e1, e2⟩ := hcon
    obtain ⟨t, ht⟩ := prop_of_par s a ha (by rw [hc2] at e2; linarith)
      (by rw [hc1] at e1; linarith) (by rw [hc0] at e0; linarith)
    exact hsa t ht
  have p01 : w 0 * c1 = w 1 * c0 := by
    rw [hc0, hc1]
    linear_combination s 2 * hwa - a 2 * hws
  have p02 : w 0 * c2 = w 2 * c0 := by
    rw [hc0, hc2]
    linear_combination a 1 * hws - s 1 * hwa
  have p12 : w 1 * c2 = w 2 * c1 := by
    rw [hc1, hc2]
    linear_combination s 0 * hwa - a 0 * hws
  have q01 : w' 0 * c1 = w' 1 * c0 := by
    rw [hc0, hc1]
    linear_combination s 2 * hw'a - a 2 * hw's
  have q02 : w' 0 * c2 = w' 2 * c0 := by
    rw [hc0, hc2]
    linear_combination a 1 * hw's - s 1 * hw'a
  have q12 : w' 1 * c2 = w' 2 * c1 := by
    rw [hc1, hc2]
    linear_combination s 0 * hw'a - a 0 * hw's
  rcases hc with h | h | h
  · refine ⟨mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_⟩
    · linear_combination (-w 0) * q01 + w' 0 * p01
    · linear_combination (-w 0) * q02 + w' 0 * p02
    · linear_combination (-w 1) * q02 + w 2 * q01 + w' 0 * p12
  · refine ⟨mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_⟩
    · linear_combination (-w 1) * q01 + w' 1 * p01
    · linear_combination (-w 0) * q12 - w 2 * q01 + w' 1 * p02
    · linear_combination (-w 1) * q12 + w' 1 * p12
  · refine ⟨mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_⟩
    · linear_combination w' 1 * p02 - w' 0 * p12 - w 2 * q01
    · linear_combination (-w 2) * q02 + w' 2 * p02
    · linear_combination (-w 2) * q12 + w' 2 * p12

/-- At most one plane of `W` passes through two distinct points of `V`. -/
theorem unique_plane (V W : Finset (Fin 3 → ℝ)) (hV0 : ∀ v ∈ V, v ≠ 0)
    (hVp : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) (hW0 : ∀ w ∈ W, w ≠ 0)
    (hWp : ∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z) {s a w w' : Fin 3 → ℝ}
    (hs : s ∈ V) (ha : a ∈ V) (hsa : s ≠ a) (hw : w ∈ W) (hw' : w' ∈ W) (h1 : Inc w s)
    (h2 : Inc w a) (h3 : Inc w' s) (h4 : Inc w' a) : w = w' := by
  by_contra hne
  obtain ⟨e01, e02, e12⟩ := planes_par w w' s a (hV0 a ha) (hVp s hs a ha hsa) h1 h2 h3 h4
  obtain ⟨t, ht⟩ := prop_of_par w w' (hW0 w' hw') e01 e02 e12
  exact hWp w hw w' hw' hne t ht

/-- The point `s` sees the pair `ab` through two distinct planes of `W`. -/
def Good (W : Finset (Fin 3 → ℝ)) (s : Fin 3 → ℝ) (ab : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Prop :=
  s ≠ ab.1 ∧ s ≠ ab.2 ∧ ∃ w ∈ W, ∃ z ∈ W, w ≠ z ∧ Inc w s ∧ Inc w ab.1 ∧ Inc z s ∧ Inc z ab.2

/-- A point of degree at least `D` serves at least `9 D (D - 1)` ordered pairs. -/
theorem count_star (V W : Finset (Fin 3 → ℝ)) (D : ℕ) (L Ws : (Fin 3 → ℝ) → Finset (Fin 3 → ℝ))
    (hL : ∀ w v, v ∈ L w ↔ v ∈ V ∧ Inc w v) (hWs : ∀ s w, w ∈ Ws s ↔ w ∈ W ∧ Inc w s)
    (hV0 : ∀ v ∈ V, v ≠ 0) (hVp : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW0 : ∀ w ∈ W, w ≠ 0) (hW4 : ∀ w ∈ W, (L w).card = 4)
    (hWp : ∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z)
    (s : Fin 3 → ℝ) (hs : s ∈ V) (hdeg : D ≤ (Ws s).card) :
    9 * (D * (D - 1)) ≤ ((V ×ˢ V).filter (fun ab => Good W s ab)).card := by
  have hblock : ∀ p ∈ (Ws s).offDiag, (((L p.1).erase s) ×ˢ ((L p.2).erase s)).card = 9 := by
    intro p hp
    obtain ⟨h1, h2, _⟩ := mem_offDiag.mp hp
    obtain ⟨h1w, h1s⟩ := (hWs s p.1).mp h1
    obtain ⟨h2w, h2s⟩ := (hWs s p.2).mp h2
    have e1 := card_erase_of_mem ((hL p.1 s).mpr ⟨hs, h1s⟩)
    have e2 := card_erase_of_mem ((hL p.2 s).mpr ⟨hs, h2s⟩)
    rw [hW4 _ h1w] at e1
    rw [hW4 _ h2w] at e2
    rw [card_product, e1, e2]
  have hcard : ((Ws s).offDiag.sigma (fun p => ((L p.1).erase s) ×ˢ ((L p.2).erase s))).card =
      9 * ((Ws s).card * (Ws s).card - (Ws s).card) := by
    rw [card_sigma, sum_const_nat hblock, offDiag_card]
    exact Nat.mul_comm _ _
  have hle : ((Ws s).offDiag.sigma (fun p => ((L p.1).erase s) ×ˢ ((L p.2).erase s))).card ≤
      ((V ×ˢ V).filter (fun ab => Good W s ab)).card := by
    apply card_le_card_of_injOn (fun x => x.2)
    · intro x hx
      obtain ⟨hp, hab⟩ := mem_sigma.mp (mem_coe.mp hx)
      obtain ⟨h1, h2, h12⟩ := mem_offDiag.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      obtain ⟨has, haL⟩ := mem_erase.mp ha
      obtain ⟨hbs, hbL⟩ := mem_erase.mp hb
      obtain ⟨h1w, h1s⟩ := (hWs s x.1.1).mp h1
      obtain ⟨h2w, h2s⟩ := (hWs s x.1.2).mp h2
      obtain ⟨haV, haI⟩ := (hL x.1.1 x.2.1).mp haL
      obtain ⟨hbV, hbI⟩ := (hL x.1.2 x.2.2).mp hbL
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨haV, hbV⟩, ?_⟩)
      exact ⟨Ne.symm has, Ne.symm hbs, x.1.1, h1w, x.1.2, h2w, h12, h1s, haI, h2s, hbI⟩
    · intro x hx x' hx' hxx
      have hxx' : x.2 = x'.2 := hxx
      obtain ⟨hp, hab⟩ := mem_sigma.mp (mem_coe.mp hx)
      obtain ⟨hp', hab'⟩ := mem_sigma.mp (mem_coe.mp hx')
      obtain ⟨h1, h2, _⟩ := mem_offDiag.mp hp
      obtain ⟨h1', h2', _⟩ := mem_offDiag.mp hp'
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      obtain ⟨ha', hb'⟩ := mem_product.mp hab'
      obtain ⟨has, haL⟩ := mem_erase.mp ha
      obtain ⟨hbs, hbL⟩ := mem_erase.mp hb
      obtain ⟨_, haL'⟩ := mem_erase.mp ha'
      obtain ⟨_, hbL'⟩ := mem_erase.mp hb'
      obtain ⟨h1w, h1s⟩ := (hWs s x.1.1).mp h1
      obtain ⟨h2w, h2s⟩ := (hWs s x.1.2).mp h2
      obtain ⟨h1w', h1s'⟩ := (hWs s x'.1.1).mp h1'
      obtain ⟨h2w', h2s'⟩ := (hWs s x'.1.2).mp h2'
      obtain ⟨haV, haI⟩ := (hL x.1.1 x.2.1).mp haL
      obtain ⟨hbV, hbI⟩ := (hL x.1.2 x.2.2).mp hbL
      obtain ⟨_, haI'⟩ := (hL x'.1.1 x'.2.1).mp haL'
      obtain ⟨_, hbI'⟩ := (hL x'.1.2 x'.2.2).mp hbL'
      rw [← hxx'] at haI' hbI'
      have e1 : x.1.1 = x'.1.1 :=
        unique_plane V W hV0 hVp hW0 hWp hs haV (Ne.symm has) h1w h1w' h1s haI h1s' haI'
      have e2 : x.1.2 = x'.1.2 :=
        unique_plane V W hV0 hVp hW0 hWp hs hbV (Ne.symm hbs) h2w h2w' h2s hbI h2s' hbI'
      exact Sigma.ext (Prod.ext e1 e2) (heq_of_eq hxx')
  have hk : D * (D - 1) ≤ (Ws s).card * (Ws s).card - (Ws s).card := by
    rw [← Nat.mul_sub_one]
    exact Nat.mul_le_mul hdeg (Nat.sub_le_sub_right hdeg 1)
  calc 9 * (D * (D - 1)) ≤ 9 * ((Ws s).card * (Ws s).card - (Ws s).card) :=
        Nat.mul_le_mul_left 9 hk
    _ = _ := hcard.symm
    _ ≤ _ := hle

theorem double_count (V W B : Finset (Fin 3 → ℝ)) :
    ∑ ab ∈ V ×ˢ V, (B.filter (fun s => Good W s ab)).card =
      ∑ s ∈ B, ((V ×ˢ V).filter (fun ab => Good W s ab)).card := by
  simp only [card_filter]
  exact sum_comm

theorem main (c : ℝ) (hc : 0 < c) (V W B : Finset (Fin 3 → ℝ)) (D : ℕ)
    (L Ws : (Fin 3 → ℝ) → Finset (Fin 3 → ℝ))
    (hL : ∀ w v, v ∈ L w ↔ v ∈ V ∧ Inc w v) (hWs : ∀ s w, w ∈ Ws s ↔ w ∈ W ∧ Inc w s)
    (hN : ⌈2 / c⌉₊ ≤ V.card) (hV0 : ∀ v ∈ V, v ≠ 0)
    (hVp : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW0 : ∀ w ∈ W, w ≠ 0) (hW4 : ∀ w ∈ W, (L w).card = 4)
    (hWp : ∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z)
    (hB : B ⊆ V) (hBc : c * V.card ≤ (B.card : ℝ)) (hD : c * V.card ≤ (D : ℝ))
    (hdeg : ∀ s ∈ B, D ≤ (Ws s).card) :
    ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ ∃ S ⊆ B, c ^ 3 * V.card ≤ (S.card : ℝ) ∧
      ∀ s ∈ S, s ≠ a ∧ s ≠ b ∧
        ∃ w ∈ W, ∃ z ∈ W, w ≠ z ∧ Inc w s ∧ Inc w a ∧ Inc z s ∧ Inc z b := by
  have hcn : 2 ≤ c * V.card := by
    have h1 : 2 / c ≤ (V.card : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    rw [div_le_iff₀ hc] at h1
    linarith
  have hn : 0 < (V.card : ℝ) := by nlinarith
  have hVne : V.Nonempty := card_pos.mp (by exact_mod_cast hn)
  obtain ⟨ab, hab, hmax⟩ := exists_max_image (V ×ˢ V)
    (fun ab => (B.filter (fun s => Good W s ab)).card) (hVne.product hVne)
  have hsum : B.card * (9 * (D * (D - 1))) ≤
      (V.card * V.card) * (B.filter (fun s => Good W s ab)).card := by
    calc B.card * (9 * (D * (D - 1))) = ∑ s ∈ B, 9 * (D * (D - 1)) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ B, ((V ×ˢ V).filter (fun ab => Good W s ab)).card :=
          sum_le_sum (fun s hs => count_star V W D L Ws hL hWs hV0 hVp hW0 hW4 hWp s (hB hs)
            (hdeg s hs))
      _ = ∑ ab ∈ V ×ˢ V, (B.filter (fun s => Good W s ab)).card := (double_count V W B).symm
      _ ≤ (V ×ˢ V).card • (B.filter (fun s => Good W s ab)).card :=
          sum_le_card_nsmul _ _ _ hmax
      _ = _ := by rw [smul_eq_mul, card_product]
  have hD1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ D := by linarith
    exact_mod_cast this
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hsum
  have hsumR : (B.card : ℝ) * (9 * (((E : ℝ) + 1) * E)) ≤
      (V.card : ℝ) * V.card * (B.filter (fun s => Good W s ab)).card := by
    exact_mod_cast hsum
  push_cast at hD
  have hg : c ^ 3 * V.card ≤ ((B.filter (fun s => Good W s ab)).card : ℝ) := by
    have h1 : (c * V.card) * (c * V.card - 1) ≤ ((E : ℝ) + 1) * E := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hD)
        (by linarith : (0 : ℝ) ≤ (E : ℝ) + 1 + c * V.card - 1)]
    have h2 : (c * V.card) * (9 * ((c * V.card) * (c * V.card - 1))) ≤
        (B.card : ℝ) * (9 * (((E : ℝ) + 1) * E)) := by
      refine mul_le_mul hBc (by linarith) ?_ (Nat.cast_nonneg _)
      have : 0 ≤ (c * V.card) * (c * V.card - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    have h3 : c ^ 3 * V.card * (V.card * V.card) ≤
        (c * V.card) * (9 * ((c * V.card) * (c * V.card - 1))) := by
      have : 0 ≤ (c * V.card) ^ 2 * (8 * (c * V.card) - 9) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith [this]
    have h4 : c ^ 3 * V.card * (V.card * V.card) ≤
        ((B.filter (fun s => Good W s ab)).card : ℝ) * (V.card * V.card) := by
      nlinarith [hsumR, h2, h3]
    exact le_of_mul_le_mul_right h4 (mul_pos hn hn)
  have hgpos : 0 < (B.filter (fun s => Good W s ab)).card := by
    have : (0 : ℝ) < (B.filter (fun s => Good W s ab)).card :=
      lt_of_lt_of_le (mul_pos (pow_pos hc 3) hn) hg
    exact_mod_cast this
  obtain ⟨s0, hs0⟩ := card_pos.mp hgpos
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  obtain ⟨hs0B, hs0g⟩ := mem_filter.mp hs0
  refine ⟨ab.1, ha, ab.2, hb, ?_, B.filter (fun s => Good W s ab), filter_subset _ _, hg, ?_⟩
  · intro h12
    obtain ⟨hsa, _, w, hw, z, hz, hwz, h1, h2, h3, h4⟩ := hs0g
    rw [← h12] at h4
    exact hwz (unique_plane V W hV0 hVp hW0 hWp (hB hs0B) ha hsa hw hz h1 h2 h3 h4)
  · intro s hs
    exact (mem_filter.mp hs).2

end OMAStepE101PopularPair3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3.H1 := by
  intro c hc
  refine ⟨c ^ 3, pow_pos hc 3, ⌈2 / c⌉₊, ?_⟩
  intro V W B D hN hV0 hVp hW hWp hB hBc hD hdeg
  refine OMAStepE101PopularPair3.main c hc V W B D _ _ ?_ ?_ hN hV0 hVp
    (fun w hw => (hW w hw).1) (fun w hw => (hW w hw).2) hWp hB hBc hD hdeg
  · intro w v
    exact Finset.mem_filter
  · intro s w
    exact Finset.mem_filter
