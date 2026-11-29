import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H1.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction
-- Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H1.R1.H1.R1.H4.R1 (LordMike, PR 71119).
-- Large additive energy of the graph of xi forces a nontrivial Fourier coefficient S(r0, s0), s0 /= 0.
-- With psi = ZMod.stdAddChar and S(r, s) = sum_h psi(r h + s xi(h)):
--   orth2: sum_r sum_s sum_i psi(r X_i + s Y_i) = p^2 card{i : X_i = 0 and Y_i = 0}  (AddChar.sum_mulShift);
--   fourth: sum_{r,s} |S|^4 = p^2 E(xi)   (quadruples a + b = c + d, xi a + xi b = xi c + xi d);
--   second_le: sum_{r,s} |S|^2 <= p^3   (the diagonal a = c);
--   slice_zero_sum: sum_r |S(r, 0)|^4 = p^4, since S(r, 0) = p [r = 0].
-- Taking (r0, s0) with s0 /= 0 maximising |S|^2 gives p^2 E <= p^4 + |S(r0, s0)|^2 p^3.
-- The helpers ee and sn are copied from the merged proof
-- proofs/Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R2.H2.R3.H3.R31.H1.lean (yusuke8h), which took them from
-- the merged proof proofs/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H1.R2.H2.lean (Jiho Lee); orth follows
-- the AddChar.sum_mulShift step of the same files. The rest is new.

namespace Desk5Energy

open Finset

variable {p : ℕ} [NeZero p]

lemma ee (a : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar a : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma sn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma orth (b : ZMod p) :
    ∑ x : ZMod p, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

lemma orth2 {ι : Type*} [Fintype ι] (X Y : ι → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p, ∑ i : ι, (ZMod.stdAddChar (r * X i + s * Y i) : ℂ) =
      (p : ℂ) ^ 2 * ((univ.filter (fun i => X i = 0 ∧ Y i = 0)).card : ℂ) := by
  classical
  have h1 : ∀ r s : ZMod p, ∀ i : ι, (ZMod.stdAddChar (r * X i + s * Y i) : ℂ) =
      ZMod.stdAddChar (r * X i) * ZMod.stdAddChar (s * Y i) := by
    intro r s i; rw [AddChar.map_add_eq_mul]
  simp_rw [h1]
  have hswap : ∀ F : ZMod p → ZMod p → ι → ℂ,
      ∑ r : ZMod p, ∑ s : ZMod p, ∑ i : ι, F r s i = ∑ i : ι, ∑ r : ZMod p, ∑ s : ZMod p, F r s i := by
    intro F
    calc ∑ r : ZMod p, ∑ s : ZMod p, ∑ i : ι, F r s i
        = ∑ r : ZMod p, ∑ i : ι, ∑ s : ZMod p, F r s i := sum_congr rfl fun r _ => sum_comm
      _ = ∑ i : ι, ∑ r : ZMod p, ∑ s : ZMod p, F r s i := sum_comm
  rw [hswap]
  simp_rw [← sum_mul_sum, orth]
  rw [card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : X i = 0 <;> by_cases hy : Y i = 0 <;> simp [hx, hy]; ring

noncomputable def S (ξ : ZMod p → ZMod p) (r s : ZMod p) : ℂ :=
  ∑ h : ZMod p, ZMod.stdAddChar (r * h + s * ξ h)

lemma sq_expand (ξ : ZMod p → ZMod p) (r s : ZMod p) :
    S ξ r s * (starRingEnd ℂ) (S ξ r s) =
      ∑ a : ZMod p, ∑ c : ZMod p, (ZMod.stdAddChar (r * (a - c) + s * (ξ a - ξ c)) : ℂ) := by
  unfold S
  rw [map_sum, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1; ring

lemma fourth_pt (ξ : ZMod p → ZMod p) (r s : ZMod p) :
    ((‖S ξ r s‖ ^ 4 : ℝ) : ℂ) = ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
      (ZMod.stdAddChar (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2) +
        s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2)) : ℂ) := by
  have h4 : ((‖S ξ r s‖ ^ 4 : ℝ) : ℂ) =
      ((‖S ξ r s‖ ^ 2 : ℝ) : ℂ) * ((‖S ξ r s‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h4, sn, sq_expand, sum_mul_sum]
  simp_rw [sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1; ring

lemma second_pt (ξ : ZMod p → ZMod p) (r s : ZMod p) :
    ((‖S ξ r s‖ ^ 2 : ℝ) : ℂ) = ∑ q : ZMod p × ZMod p,
      (ZMod.stdAddChar (r * (q.1 - q.2) + s * (ξ q.1 - ξ q.2)) : ℂ) := by
  rw [sn, sq_expand, Fintype.sum_prod_type]

lemma fourth (ξ : ZMod p → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 4 = (p : ℝ) ^ 2 *
      ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
            ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, fourth_pt]
  rw [orth2]
  push_cast
  congr 3
  ext q
  simp only [mem_filter, mem_univ, true_and, sub_sub, sub_eq_zero]

lemma second_le (ξ : ZMod p → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
  classical
  have hc : ∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 2 = (p : ℝ) ^ 2 *
      ((((univ : Finset (ZMod p × ZMod p)).filter
          (fun q => q.1 - q.2 = 0 ∧ ξ q.1 - ξ q.2 = 0)).card : ℕ) : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, second_pt]
    rw [orth2]
    push_cast
    rfl
  rw [hc]
  have hcard : ((univ : Finset (ZMod p × ZMod p)).filter
          (fun q => q.1 - q.2 = 0 ∧ ξ q.1 - ξ q.2 = 0)).card ≤ p := by
    calc _ ≤ ((univ : Finset (ZMod p)).image (fun a => (a, a))).card := by
          apply card_le_card
          intro q hq
          simp only [mem_filter, mem_univ, true_and, sub_eq_zero] at hq
          simp only [mem_image, mem_univ, true_and]
          exact ⟨q.1, Prod.ext rfl hq.1⟩
      _ ≤ (univ : Finset (ZMod p)).card := card_image_le
      _ = p := by rw [card_univ, ZMod.card]
  have : ((((univ : Finset (ZMod p × ZMod p)).filter
          (fun q => q.1 - q.2 = 0 ∧ ξ q.1 - ξ q.2 = 0)).card : ℕ) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hcard
  calc (p : ℝ) ^ 2 * _ ≤ (p : ℝ) ^ 2 * (p : ℝ) := by gcongr
    _ = (p : ℝ) ^ 3 := by ring

lemma slice_zero (ξ : ZMod p → ZMod p) (r : ZMod p) :
    S ξ r 0 = if r = 0 then (p : ℂ) else 0 := by
  unfold S
  simp only [zero_mul, add_zero]
  simp_rw [mul_comm r]
  exact orth r

lemma slice_zero_sum (ξ : ZMod p → ZMod p) :
    ∑ r : ZMod p, ‖S ξ r 0‖ ^ 4 = (p : ℝ) ^ 4 := by
  simp_rw [slice_zero]
  rw [sum_eq_single (0 : ZMod p)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_univ _) h

end Desk5Energy

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro p _ ξ
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hne : ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ.erase (0 : ZMod p))).Nonempty :=
    ⟨(0, 1), by simp⟩
  obtain ⟨⟨r₀, s₀⟩, hmem, hmax⟩ := Finset.exists_max_image _
    (fun rs : ZMod p × ZMod p => ‖Desk5Energy.S ξ rs.1 rs.2‖ ^ 2) hne
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and] at hmem
  refine ⟨r₀, s₀, hmem.1, ?_⟩
  have hS : (∑ h : ZMod p, Complex.exp (2 * Real.pi * Complex.I *
      (((r₀ * h + s₀ * ξ h).val : ℕ) : ℂ) / (p : ℂ))) = Desk5Energy.S ξ r₀ s₀ := by
    unfold Desk5Energy.S
    exact Finset.sum_congr rfl fun h _ => Desk5Energy.ee _
  rw [hS]
  have h4 := Desk5Energy.fourth ξ
  have h2 := Desk5Energy.second_le ξ
  have h0 := Desk5Energy.slice_zero_sum ξ
  have hsplit : ∑ r : ZMod p, ∑ s : ZMod p, ‖Desk5Energy.S ξ r s‖ ^ 4 =
      ∑ r : ZMod p, ‖Desk5Energy.S ξ r 0‖ ^ 4 +
        ∑ r : ZMod p, ∑ s ∈ Finset.univ.erase (0 : ZMod p), ‖Desk5Energy.S ξ r s‖ ^ 4 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
  have hM : 0 ≤ ‖Desk5Energy.S ξ r₀ s₀‖ ^ 2 := by positivity
  have hbound : ∑ r : ZMod p, ∑ s ∈ Finset.univ.erase (0 : ZMod p), ‖Desk5Energy.S ξ r s‖ ^ 4 ≤
      ‖Desk5Energy.S ξ r₀ s₀‖ ^ 2 * ∑ r : ZMod p, ∑ s : ZMod p, ‖Desk5Energy.S ξ r s‖ ^ 2 := by
    calc _ ≤ ∑ r : ZMod p, ∑ s ∈ Finset.univ.erase (0 : ZMod p),
          ‖Desk5Energy.S ξ r₀ s₀‖ ^ 2 * ‖Desk5Energy.S ξ r s‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro r _
          apply Finset.sum_le_sum
          intro s hs
          have hle := hmax (r, s) (by
            simp only [Finset.mem_product, Finset.mem_univ, true_and]
            exact hs)
          rw [show ‖Desk5Energy.S ξ r s‖ ^ 4 = ‖Desk5Energy.S ξ r s‖ ^ 2 * ‖Desk5Energy.S ξ r s‖ ^ 2
            by ring]
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ‖Desk5Energy.S ξ r₀ s₀‖ ^ 2 * ∑ r : ZMod p, ∑ s ∈ Finset.univ.erase (0 : ZMod p),
          ‖Desk5Energy.S ξ r s‖ ^ 2 := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
      _ ≤ _ := by
          gcongr with r
          exact Finset.erase_subset _ _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [hsplit, h0] at h4
  have key : (p : ℝ) ^ 2 * ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
            ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) ≤
      (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 + (p : ℝ) * ‖Desk5Energy.S ξ r₀ s₀‖ ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_left h2 hM
    nlinarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith
