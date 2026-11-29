import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H1.R1.H1.R1.H1.R1.H1, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R4.H1.R1.H1.R1.H1.R1.H1.R1.H1 has the same statement.

/-!
# Step H1: a weight with no `k`-term progression in its support correlates with a character

For a prime `N ≥ 64 k` and `μ : ℕ → ℝ` whose support in `[0, N)` has no `k`-term progression, the function
`G(a, d) = ∏_{j < k} μ((a + j d).val) - 1` on `(ZMod N)^2` has a Fourier coefficient larger than `1 / (128 k)`.

Proof. Let `m₁ = N / 4`, `m₂ = N / (4 k)`, `B = [0, m₁) × [0, m₂)` and `w₀ = (m₁, m₂)`. Every point
`w₀ + b - b'` with `b, b' ∈ B` is `(u, v)` with `0 < v` and `u + (k - 1) v < N`, so the progression
`u, u + v, …` does not wrap around, one of its points is outside the support, and `G = -1` there. Hence
`∑_{b, b' ∈ B} G(w₀ + b - b') = -|B|^2`. On the other hand Fourier inversion (`inversion`) writes this sum as
`∑_ψ ψ(-w₀) |∑_{b ∈ B} ψ(b)|^2 Ĝ(ψ)`, and `∑_ψ |∑_{b ∈ B} ψ(b)|^2 = N^2 |B|` (`parseval_box`), so if every
coefficient were at most `ε` we would get `|B| ≤ ε N^2` (`box_sum_le`). But `|B| = m₁ m₂ ≥ N^2 / (64 k)`.

This proof was written for this step from the statement alone. The positivity of `μ` and the primality of `N` are
not used.
-/

namespace E142Char

open Real Set
open scoped BigOperators ComplexConjugate

section Abstract

variable {α : Type*} [AddCommGroup α] [Fintype α]

/-- Fourier inversion at a point. -/
lemma inversion [DecidableEq α] (G : α → ℂ) (w : α) :
    ∑ ψ : AddChar α ℂ, ψ (-w) * 𝔼 z, ψ z * G z = G w := by
  have hc : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ ψ : AddChar α ℂ, ψ (-w) * 𝔼 z, ψ z * G z =
      (∑ z, G z * ψ (z - w)) / (Fintype.card α : ℂ) := by
    intro ψ
    rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [h1]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h2 : ∀ z : α, ∑ ψ : AddChar α ℂ, G z * ψ (z - w) =
      if z = w then G z * (Fintype.card α : ℂ) else 0 := by
    intro z
    rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
    by_cases hzw : z = w
    · rw [if_pos hzw, if_pos (sub_eq_zero.mpr hzw)]
    · rw [if_neg hzw, if_neg (fun h0 => hzw (sub_eq_zero.mp h0)), mul_zero]
  simp_rw [h2]
  rw [Finset.sum_ite_eq' Finset.univ w, if_pos (Finset.mem_univ w), mul_div_assoc, div_self hc, mul_one]

lemma coeff_eq (ψ : AddChar α ℂ) (B : Finset α) (w0 : α) :
    ∑ b ∈ B, ∑ b' ∈ B, ψ (-(w0 + b - b')) =
      ψ (-w0) * (conj (∑ b ∈ B, ψ b) * ∑ b ∈ B, ψ b) := by
  rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b' _ => ?_)
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  abel

lemma parseval_box [DecidableEq α] (B : Finset α) :
    ∑ ψ : AddChar α ℂ, ‖∑ b ∈ B, ψ b‖ ^ 2 = (Fintype.card α : ℝ) * B.card := by
  have h : ∑ ψ : AddChar α ℂ, (conj (∑ b ∈ B, ψ b) * ∑ b ∈ B, ψ b) =
      (Fintype.card α : ℂ) * B.card := by
    calc ∑ ψ : AddChar α ℂ, (conj (∑ b ∈ B, ψ b) * ∑ b ∈ B, ψ b)
        = ∑ ψ : AddChar α ℂ, ∑ b ∈ B, ∑ b' ∈ B, ψ (b' - b) := by
          refine Finset.sum_congr rfl (fun ψ _ => ?_)
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
          rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
      _ = ∑ b ∈ B, ∑ b' ∈ B, ∑ ψ : AddChar α ℂ, ψ (b' - b) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
      _ = ∑ b ∈ B, ∑ b' ∈ B, (if b' = b then (Fintype.card α : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
          rw [AddChar.sum_apply_eq_ite]
          simp only [sub_eq_zero]
      _ = (Fintype.card α : ℂ) * B.card := by
          have h3 : ∀ b ∈ B, ∑ b' ∈ B, (if b' = b then (Fintype.card α : ℂ) else 0) =
              (Fintype.card α : ℂ) := by
            intro b hb
            rw [Finset.sum_ite_eq' B b, if_pos hb]
          rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ((∑ ψ : AddChar α ℂ, ‖∑ b ∈ B, ψ b‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card α : ℝ) * B.card : ℝ) : ℂ) := by
    push_cast
    rw [← h]
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    rw [Complex.conj_mul']
  exact_mod_cast h2

/-- If every Fourier coefficient of `G` has size at most `ε`, the sum of `G` over the translated difference set
of `B` is at most `ε |α| |B|`. -/
lemma box_sum_le [DecidableEq α] (G : α → ℂ) (B : Finset α) (w0 : α) (ε : ℝ)
    (h : ∀ ψ : AddChar α ℂ, ‖𝔼 z, ψ z * G z‖ ≤ ε) :
    ‖∑ b ∈ B, ∑ b' ∈ B, G (w0 + b - b')‖ ≤ ε * ((Fintype.card α : ℝ) * B.card) := by
  have h1 : ∑ b ∈ B, ∑ b' ∈ B, G (w0 + b - b') =
      ∑ ψ : AddChar α ℂ, (ψ (-w0) * (conj (∑ b ∈ B, ψ b) * ∑ b ∈ B, ψ b)) * 𝔼 z, ψ z * G z := by
    have h0 : ∀ ψ : AddChar α ℂ,
        (ψ (-w0) * (conj (∑ b ∈ B, ψ b) * ∑ b ∈ B, ψ b)) * 𝔼 z, ψ z * G z =
          ∑ b ∈ B, ∑ b' ∈ B, ψ (-(w0 + b - b')) * 𝔼 z, ψ z * G z := by
      intro ψ
      rw [← coeff_eq ψ B w0, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_mul]
    simp_rw [h0]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (AddChar α ℂ))) (t := B)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm (s := (Finset.univ : Finset (AddChar α ℂ))) (t := B)]
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    exact (inversion G _).symm
  rw [h1]
  calc ‖∑ ψ : AddChar α ℂ, (ψ (-w0) * (conj (∑ b ∈ B, ψ b) * ∑ b ∈ B, ψ b)) * 𝔼 z, ψ z * G z‖
      ≤ ∑ ψ : AddChar α ℂ,
          ‖(ψ (-w0) * (conj (∑ b ∈ B, ψ b) * ∑ b ∈ B, ψ b)) * 𝔼 z, ψ z * G z‖ := norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar α ℂ, ‖∑ b ∈ B, ψ b‖ ^ 2 * ε := by
        refine Finset.sum_le_sum (fun ψ _ => ?_)
        rw [norm_mul, norm_mul, norm_mul, AddChar.norm_apply, one_mul, Complex.norm_conj, ← sq]
        exact mul_le_mul_of_nonneg_left (h ψ) (by positivity)
    _ = ε * ((Fintype.card α : ℝ) * B.card) := by
        rw [← Finset.sum_mul, parseval_box, mul_comm]

end Abstract

theorem char_corr : ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (hp : N.Prime),
    letI : NeZero N := ⟨hp.ne_zero⟩
    ∀ μ : ℕ → ℝ, 64*k ≤ N → (∀ i < N, 0 ≤ μ i) →
      (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ μ (u+j*v) ≠ 0) →
      ∃ χ : AddChar (ZMod N × ZMod N) ℂ,
        ε < ‖𝔼 z, χ z * ((∏ j : Fin k, ((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ))-1)‖ := by
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨1 / (128 * k), by positivity, ?_⟩
  intro N hp
  have : NeZero N := ⟨hp.ne_zero⟩
  intro μ hN _hμ hfree
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  -- the box
  have hkpos : 0 < 4 * k := by omega
  have h4 : N / 4 * 4 ≤ N := Nat.div_mul_le_self N 4
  have h4k : N / (4 * k) * (4 * k) ≤ N := Nat.div_mul_le_self N (4 * k)
  have h4' : N < N / 4 * 4 + 4 := Nat.lt_div_mul_add (by norm_num)
  have h4k' : N < N / (4 * k) * (4 * k) + 4 * k := Nat.lt_div_mul_add hkpos
  generalize hm₁ : N / 4 = m₁ at h4 h4'
  generalize hm₂ : N / (4 * k) = m₂ at h4k h4k'
  have hm₁N : m₁ < N := by omega
  have hm₂N : m₂ ≤ N := by nlinarith
  have hbox := box_sum_le _
    ((Finset.range m₁ ×ˢ Finset.range m₂).image (fun q : ℕ × ℕ => ((q.1 : ZMod N), (q.2 : ZMod N))))
    ((m₁ : ZMod N), (m₂ : ZMod N)) (1 / (128 * k)) hcon
  have hcard : ((Finset.range m₁ ×ˢ Finset.range m₂).image
      (fun q : ℕ × ℕ => ((q.1 : ZMod N), (q.2 : ZMod N)))).card = m₁ * m₂ := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro q hq q' hq' heq
    have hq1 := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    have hq1' := Finset.mem_product.mp (Finset.mem_coe.mp hq')
    have ha := Finset.mem_range.mp hq1.1
    have hb := Finset.mem_range.mp hq1.2
    have ha' := Finset.mem_range.mp hq1'.1
    have hb' := Finset.mem_range.mp hq1'.2
    have e1 : ((q.1 : ZMod N)) = (q'.1 : ZMod N) := congrArg Prod.fst heq
    have e2 : ((q.2 : ZMod N)) = (q'.2 : ZMod N) := congrArg Prod.snd heq
    have f1 := congrArg ZMod.val e1
    have f2 := congrArg ZMod.val e2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at f1 f2
    exact Prod.ext f1 f2
  -- the value of the function on the difference set
  have hval : ∀ b ∈ (Finset.range m₁ ×ˢ Finset.range m₂).image
      (fun q : ℕ × ℕ => ((q.1 : ZMod N), (q.2 : ZMod N))),
      ∀ b' ∈ (Finset.range m₁ ×ˢ Finset.range m₂).image
        (fun q : ℕ × ℕ => ((q.1 : ZMod N), (q.2 : ZMod N))),
      (fun z : ZMod N × ZMod N =>
        (∏ j : Fin k, ((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ))-1)
        (((m₁ : ZMod N), (m₂ : ZMod N)) + b - b') = -1 := by
    intro b hb b' hb'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hb'
    have hq1 := Finset.mem_product.mp hq
    have hq1' := Finset.mem_product.mp hq'
    have hx := Finset.mem_range.mp hq1.1
    have hx' := Finset.mem_range.mp hq1.2
    have hy := Finset.mem_range.mp hq1'.1
    have hy' := Finset.mem_range.mp hq1'.2
    have hv : 0 < m₂ + q.2 - q'.2 := by omega
    have hbound : ∀ j < k, (m₁ + q.1 - q'.1) + j * (m₂ + q.2 - q'.2) < N := by
      intro j hj
      have h1 : j * (m₂ + q.2 - q'.2) ≤ k * (2 * m₂) := Nat.mul_le_mul hj.le (by omega)
      have h2 : m₁ + q.1 - q'.1 < 2 * m₁ := by omega
      nlinarith
    obtain ⟨j, hj, hμ0⟩ : ∃ j < k, μ ((m₁ + q.1 - q'.1) + j * (m₂ + q.2 - q'.2)) = 0 := by
      by_contra hne
      exact hfree ⟨m₁ + q.1 - q'.1, m₂ + q.2 - q'.2, hv,
        fun j hj => ⟨hbound j hj, fun h0 => hne ⟨j, hj, h0⟩⟩⟩
    have hprod : (∏ j : Fin k, ((μ ((((m₁ : ZMod N), (m₂ : ZMod N)) +
        ((q.1 : ZMod N), (q.2 : ZMod N)) - ((q'.1 : ZMod N), (q'.2 : ZMod N))).1 +
        (j.val : ZMod N) * (((m₁ : ZMod N), (m₂ : ZMod N)) +
        ((q.1 : ZMod N), (q.2 : ZMod N)) - ((q'.1 : ZMod N), (q'.2 : ZMod N))).2).val : ℝ) : ℂ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin k)) ?_
      have e : (((m₁ : ZMod N), (m₂ : ZMod N)) +
          ((q.1 : ZMod N), (q.2 : ZMod N)) - ((q'.1 : ZMod N), (q'.2 : ZMod N))).1 +
          ((j : ℕ) : ZMod N) * (((m₁ : ZMod N), (m₂ : ZMod N)) +
          ((q.1 : ZMod N), (q.2 : ZMod N)) - ((q'.1 : ZMod N), (q'.2 : ZMod N))).2 =
          (((m₁ + q.1 - q'.1) + j * (m₂ + q.2 - q'.2) : ℕ) : ZMod N) := by
        have c1 : q'.1 ≤ m₁ + q.1 := by omega
        have c2 : q'.2 ≤ m₂ + q.2 := by omega
        simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]
        push_cast [Nat.cast_sub c1, Nat.cast_sub c2]
        ring
      simp only [e, ZMod.val_natCast_of_lt (hbound j hj), hμ0, Complex.ofReal_zero]
    simp only [hprod, zero_sub]
  -- the contradiction
  have hsum : ∑ b ∈ (Finset.range m₁ ×ˢ Finset.range m₂).image
        (fun q : ℕ × ℕ => ((q.1 : ZMod N), (q.2 : ZMod N))),
      ∑ b' ∈ (Finset.range m₁ ×ˢ Finset.range m₂).image
        (fun q : ℕ × ℕ => ((q.1 : ZMod N), (q.2 : ZMod N))),
      (fun z : ZMod N × ZMod N =>
        (∏ j : Fin k, ((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ))-1)
        (((m₁ : ZMod N), (m₂ : ZMod N)) + b - b') = -(((m₁ * m₂ : ℕ) : ℂ) * ((m₁ * m₂ : ℕ) : ℂ)) := by
    rw [Finset.sum_congr rfl (fun b hb => Finset.sum_congr rfl (fun b' hb' => hval b hb b' hb'))]
    simp only [Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  rw [hsum, hcard, norm_neg, norm_mul, Complex.norm_natCast, Fintype.card_prod, ZMod.card] at hbox
  have hNr : (64 : ℝ) * k ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have r1 : (N : ℝ) < m₁ * 4 + 4 := by exact_mod_cast h4'
  have r2 : (N : ℝ) < m₂ * (4 * k) + 4 * k := by exact_mod_cast h4k'
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hm₁r : (N : ℝ) ≤ 8 * m₁ := by linarith
  have hm₂r : (N : ℝ) ≤ 8 * k * m₂ := by linarith
  have hm₁pos : (0 : ℝ) < m₁ := by linarith
  have hm₂0 : 0 < m₂ := by
    by_contra h0
    have h1 : m₂ = 0 := by omega
    subst h1
    omega
  have hm₂pos : (0 : ℝ) < m₂ := by exact_mod_cast hm₂0
  have hMpos : (0 : ℝ) < ((m₁ * m₂ : ℕ) : ℝ) := by push_cast; positivity
  have hbig : (N : ℝ) * N ≤ 64 * k * ((m₁ * m₂ : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_le_mul hm₁r hm₂r hNpos.le (by positivity : (0 : ℝ) ≤ 8 * m₁)]
  have hsmall : 128 * k * ((m₁ * m₂ : ℕ) : ℝ) ≤ (N : ℝ) * N := by
    have h5 : ((m₁ * m₂ : ℕ) : ℝ) * ((m₁ * m₂ : ℕ) : ℝ) ≤
        1 / (128 * k) * ((((N * N : ℕ) : ℝ)) * ((m₁ * m₂ : ℕ) : ℝ)) := hbox
    have h6 : ((m₁ * m₂ : ℕ) : ℝ) ≤ 1 / (128 * k) * ((N * N : ℕ) : ℝ) := by
      have h7 : 1 / (128 * k) * ((((N * N : ℕ) : ℝ)) * ((m₁ * m₂ : ℕ) : ℝ)) =
          (1 / (128 * k) * ((N * N : ℕ) : ℝ)) * ((m₁ * m₂ : ℕ) : ℝ) := by ring
      rw [h7] at h5
      exact le_of_mul_le_mul_right h5 hMpos
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h6
    push_cast at h6 ⊢
    linarith
  nlinarith [mul_pos hk0 hMpos]

end E142Char

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  E142Char.char_corr
