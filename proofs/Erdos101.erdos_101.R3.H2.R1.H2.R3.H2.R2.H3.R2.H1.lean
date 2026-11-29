import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2
import Mathlib

namespace OMAProof61884
open EuclideanGeometry Finset
open scoped Classical

theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  intro η hη
  set κ : ℝ := η ^ 2 / 4 with hκdef
  have hκ : 0 < κ := by positivity
  refine ⟨κ, hκ, ⌈2 / η ^ 2⌉₊ + 1, ?_⟩
  intro n X Y E hN hX hY hE hEcard
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 _) hN)
  have hnpos : (0 : ℝ) < n := by linarith
  have hn2 : 2 / η ^ 2 ≤ (n : ℝ) := by
    have h1 : 2 / η ^ 2 ≤ (⌈2 / η ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / η ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
    push_cast at h2
    linarith
  -- degrees and codegrees
  set deg : ℝ² → ℕ := fun t => (X.filter (fun x => (x, t) ∈ E)).card with hdeg
  set codeg : ℝ² × ℝ² → ℕ := fun c => (Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card
    with hcodeg
  -- double counting
  have hid : ∑ c ∈ X ×ˢ X, codeg c = ∑ t ∈ Y, deg t ^ 2 := by
    have h1 : ∀ t, deg t ^ 2 = ((X ×ˢ X).filter (fun c => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card := by
      intro t
      show (X.filter (fun x => (x, t) ∈ E)).card ^ 2 = _
      rw [sq, ← Finset.card_product,
        ← Finset.filter_product (fun x => (x, t) ∈ E) (fun x => (x, t) ∈ E)]
    simp only [h1, hcodeg, Finset.card_filter]
    exact Finset.sum_comm
  -- sum of degrees
  have hsumdeg : E.card ≤ ∑ t ∈ Y, deg t := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y)
      (fun a ha => (Finset.mem_product.mp (hE ha)).2)]
    refine Finset.sum_le_sum (fun t _ => ?_)
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hE ha'.1)).1, ?_⟩
      have : (a.1, t) = a := Prod.ext rfl ha'.2.symm
      rw [this]; exact ha'.1
    · intro a ha b hb hab
      exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  -- Cauchy-Schwarz
  have hCS : ((∑ t ∈ Y, deg t : ℕ) : ℝ) ^ 2 ≤ (Y.card : ℝ) * ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := by
    push_cast
    exact sq_sum_le_card_mul_sum_sq
  have hS2 : η ^ 2 * (n : ℝ) ^ 3 ≤ ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := by
    have hE' : η * (n : ℝ) ^ 2 ≤ ((∑ t ∈ Y, deg t : ℕ) : ℝ) :=
      hEcard.trans (by exact_mod_cast hsumdeg)
    have hsq : (η * (n : ℝ) ^ 2) ^ 2 ≤ ((∑ t ∈ Y, deg t : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE' 2
    have hYn : (Y.card : ℝ) ≤ n := by exact_mod_cast hY
    have hS0 : 0 ≤ ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have h3 : (η * (n : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) * ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 :=
      hsq.trans (hCS.trans (mul_le_mul_of_nonneg_right hYn hS0))
    have h4 : (n : ℝ) * (η ^ 2 * (n : ℝ) ^ 3) ≤ (n : ℝ) * ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_left h4 hnpos
  -- upper bound on codegree sum
  set G := (X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧
      κ * (n : ℝ) ≤ ((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ)) with hG
  set D := (X ×ˢ X).filter (fun c => c.1 = c.2) with hD
  have hcodeg_le : ∀ c, (codeg c : ℝ) ≤ n := by
    intro c
    have h0 : codeg c ≤ Y.card := Finset.card_filter_le _ _
    have h1 : (codeg c : ℝ) ≤ Y.card := by exact_mod_cast h0
    have h2 : (Y.card : ℝ) ≤ n := by exact_mod_cast hY
    linarith
  have hpt : ∀ c ∈ X ×ˢ X, (codeg c : ℝ) ≤
      (n : ℝ) * (if c ∈ G then 1 else 0) + κ * n + (n : ℝ) * (if c ∈ D then 1 else 0) := by
    intro c hc
    by_cases hg : c ∈ G
    · have := hcodeg_le c
      have h0 : (0 : ℝ) ≤ (n : ℝ) * (if c ∈ D then 1 else 0) := by split_ifs <;> positivity
      rw [if_pos hg]; nlinarith
    · by_cases hd : c ∈ D
      · have := hcodeg_le c
        rw [if_neg hg, if_pos hd]; nlinarith
      · rw [if_neg hg, if_neg hd]
        have hne : c.1 ≠ c.2 := fun h => hd (Finset.mem_filter.mpr ⟨hc, h⟩)
        have : ¬ (κ * (n : ℝ) ≤ (codeg c : ℝ)) := fun h =>
          hg (Finset.mem_filter.mpr ⟨hc, hne, h⟩)
        push Not at this
        linarith
  have hsum_up : (∑ c ∈ X ×ˢ X, (codeg c : ℝ)) ≤
      (n : ℝ) * G.card + κ * n * (X ×ˢ X).card + (n : ℝ) * D.card := by
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      nsmul_eq_mul]
    have e1 : (X ×ˢ X).filter (fun c => c ∈ G) = G := by
      ext c; simp only [Finset.mem_filter, hG]; tauto
    have e2 : (X ×ˢ X).filter (fun c => c ∈ D) = D := by
      ext c; simp only [Finset.mem_filter, hD]; tauto
    rw [e1, e2]; ring
  have hDcard : D.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro a ha; exact (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Prod.ext hab (by rw [← ha', ← hb']; exact hab)
  have hXn : (X.card : ℝ) ≤ n := by exact_mod_cast hX
  have hX0 : (0 : ℝ) ≤ X.card := by positivity
  have hXX : ((X ×ˢ X).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Finset.card_product]; push_cast; nlinarith
  have hDn : (D.card : ℝ) ≤ n := le_trans (by exact_mod_cast hDcard) hXn
  have hid' : (∑ c ∈ X ×ˢ X, (codeg c : ℝ)) = ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hid
  have hmain : η ^ 2 * (n : ℝ) ^ 3 ≤ (n : ℝ) * G.card + κ * n * (n : ℝ) ^ 2 + (n : ℝ) * n := by
    have := hsum_up
    rw [hid'] at this
    have hk : κ * n * ((X ×ˢ X).card : ℝ) ≤ κ * n * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hXX (by positivity)
    have hd : (n : ℝ) * D.card ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hDn hnpos.le
    linarith
  have hsmall : (n : ℝ) * n ≤ (η ^ 2 / 2) * (n : ℝ) ^ 3 := by
    have hη2 : 0 < η ^ 2 := by positivity
    have : 2 ≤ η ^ 2 * n := by
      have := mul_le_mul_of_nonneg_left hn2 hη2.le
      rwa [mul_div_cancel₀ _ hη2.ne'] at this
    nlinarith
  have hfin : (n : ℝ) * (κ * (n : ℝ) ^ 2) ≤ (n : ℝ) * G.card := by
    rw [hκdef] at hmain ⊢; nlinarith
  exact le_of_mul_le_mul_left hfin hnpos

end OMAProof61884

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2.H1 := OMAProof61884.main
