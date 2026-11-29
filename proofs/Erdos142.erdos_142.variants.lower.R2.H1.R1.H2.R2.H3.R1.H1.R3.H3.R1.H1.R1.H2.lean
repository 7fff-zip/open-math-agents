import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1
import Mathlib
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H3.R1.H2.R1.H3, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R1.H1.R3.H3.R1.H1.R1.H2 has the same statement.
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R2.H1.R3.H3, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H3.R1.H2.R1.H3 has the same statement.
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R3.H2.R2.H2, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R2.H1.R3.H3 has the same statement.

/-!
# Step: the `U^4` cube sum is at most `p` times a sum of squared Fourier coefficients of second derivatives

For `f : ZMod p → ℝ` bounded by one and `G` a multiplicative derivative of `f` in fixed shifts, there is a frequency
map `ξ` with `U sum ≤ p ∑_shifts |∑_x G x e(x ξ(shifts))|^2`.

Proof. For fixed outer shifts the inner sum over the last two shifts and `x` is `∑_u (∑_y G y G (y + u))^2`, which
is `(1/p) ∑_ζ |Ĝ ζ|^4` (`fourth_moment`). That is at most `(1/p) max_ζ |Ĝ ζ|^2 ∑_ζ |Ĝ ζ|^2 = max_ζ |Ĝ ζ|^2 ∑_y G y^2
≤ p max_ζ |Ĝ ζ|^2` by Parseval (`u2_le`). Take `ξ` of the outer shifts to be a maximizing frequency and sum over
the outer shifts (`u4_parseval`).

The lemmas from `namespace E142GowersSV` up to and including `fourth_moment` (characters of `ZMod p`, `plancherel`,
`parseval`, `fourth_moment`) are copied unchanged from this fleet's own file
`lanes/e142-fresh-a/final_R3H1R1H2R1_H2.lean`; they are part of the proof this fleet has merged upstream as step
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2` (pull request #51368). `u2_le`,
`u5_parseval` and `u4_parseval` are new.
-/

namespace E142GowersSV

open Finset

section General

lemma sum_rot {ι : Type*} [Fintype ι] (G : ι → ι → ι → ι → ℝ) :
    ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := by
  calc ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ x, ∑ h₁, ∑ h₃, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ => Finset.sum_comm))
    _ = ∑ x, ∑ h₃, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := Finset.sum_comm

lemma sum_swap4 {ι κ : Type*} (s : Finset ι) (t : Finset κ) (G : ι → ι → κ → κ → ℂ) :
    ∑ u ∈ s, ∑ y ∈ s, ∑ γ ∈ t, ∑ γ' ∈ t, G u y γ γ'
      = ∑ γ ∈ t, ∑ γ' ∈ t, ∑ u ∈ s, ∑ y ∈ s, G u y γ γ' := by
  calc ∑ u ∈ s, ∑ y ∈ s, ∑ γ ∈ t, ∑ γ' ∈ t, G u y γ γ'
      = ∑ u ∈ s, ∑ γ ∈ t, ∑ y ∈ s, ∑ γ' ∈ t, G u y γ γ' :=
        Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = ∑ γ ∈ t, ∑ u ∈ s, ∑ y ∈ s, ∑ γ' ∈ t, G u y γ γ' := Finset.sum_comm
    _ = ∑ γ ∈ t, ∑ u ∈ s, ∑ γ' ∈ t, ∑ y ∈ s, G u y γ γ' :=
        Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun u _ => Finset.sum_comm))
    _ = ∑ γ ∈ t, ∑ γ' ∈ t, ∑ u ∈ s, ∑ y ∈ s, G u y γ γ' :=
        Finset.sum_congr rfl (fun γ _ => Finset.sum_comm)

lemma sum_card_filter_eq {β : Type*} (A : Finset β) (R : β → β → Prop) [DecidableRel R] :
    ∑ v ∈ A, (A.filter (fun a => R a v)).card = ((A ×ˢ A).filter (fun q => R q.1 q.2)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_product]
  exact Finset.sum_comm

lemma abs_mul_le_one' {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hx (abs_nonneg _) hy

/-- Cauchy-Schwarz over the differences of a finite set: the energy bounds the sum of `Φ (γ - γ')`. -/
lemma energy_cs {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α] (Γ : Finset α)
    (Φ : α → ℝ) :
    (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Φ (γ - γ')) ^ 2 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
        * ∑ d : α, Φ d ^ 2 := by
  have h1 : ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Φ (γ - γ')
      = ∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) * Φ d := by
    rw [← Finset.sum_product' Γ Γ (fun γ γ' => Φ (γ - γ')),
      ← Finset.sum_fiberwise' (Γ ×ˢ Γ) (fun q : α × α => q.1 - q.2) Φ]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2n : ∑ d : α, ((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card ^ 2
      ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    have e1 : ∑ d : α, ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card ^ 2
        = ∑ d : α, ∑ _q ∈ (Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d),
            ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card := by
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_const, smul_eq_mul, sq]
    have e2 := Finset.sum_fiberwise' (Γ ×ˢ Γ) (fun q : α × α => q.1 - q.2)
      (fun d => ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card)
    have e3 := sum_card_filter_eq (Γ ×ˢ Γ) (fun q u : α × α => q.1 - q.2 = u.1 - u.2)
    have e4 : (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun w : (α × α) × (α × α) => w.1.1 - w.1.2 = w.2.1 - w.2.2)).card
        ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q : (α × α) × (α × α) => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
      refine Finset.card_le_card_of_injOn
        (fun w : (α × α) × (α × α) => ((w.1.1, w.2.2), (w.2.1, w.1.2))) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product] at hw
        obtain ⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hd⟩ := hw
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product]
        exact ⟨⟨⟨h11, h22⟩, ⟨h21, h12⟩⟩, sub_eq_sub_iff_add_eq_add.mp hd⟩
      · intro w _ w' _ h
        have h1 := (Prod.mk.injEq _ _ _ _).mp h
        have h2 := (Prod.mk.injEq _ _ _ _).mp h1.1
        have h3 := (Prod.mk.injEq _ _ _ _).mp h1.2
        exact Prod.ext (Prod.ext h2.1 h3.2) (Prod.ext h3.1 h2.2)
    rw [e1, e2, e3]
    exact e4
  have h2 : ∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) ^ 2
      ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    exact_mod_cast h2n
  rw [h1]
  calc (∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) * Φ d) ^ 2
      ≤ (∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) ^ 2)
          * ∑ d : α, Φ d ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
          * ∑ d : α, Φ d ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg (fun d _ => sq_nonneg _))

end General

section Char

variable {p : ℕ} [Fact p.Prime]

lemma exp_eq_stdAddChar (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma norm_char (t : ZMod p) : ‖(ZMod.stdAddChar t : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_char (t : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_char t)]

lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (ZMod.stdAddChar (x * t) : ℂ) :=
    Finset.sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero

lemma card_zmod_real : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
  rw [Finset.card_univ, ZMod.card]

lemma plancherel (c d : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (∑ u : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, (d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (p : ℂ) * ∑ u : ZMod p, ((c u * d u : ℝ) : ℂ) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  have h : ∀ v : ZMod p, ∑ ξ : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ) *
        ((d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (c u : ℂ) * (d v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
    intro v
    rw [← sum_char (u - v), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have h3 : (ZMod.stdAddChar (u * ξ) : ℂ) * ZMod.stdAddChar (-(v * ξ))
        = ZMod.stdAddChar ((u - v) * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (c u : ℂ) * (d v : ℂ) * h3
  simp_rw [h]
  rw [Finset.sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    push_cast
    ring
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ u) h'

lemma normSq_expand (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        (∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (-(y * ξ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]

lemma normSq_fourier (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
  rw [normSq_expand, Finset.mul_sum]
  have h2 : ∀ y : ZMod p, (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        ((a y : ℂ) * ZMod.stdAddChar (-(y * ξ)))
      = ∑ u : ZMod p, ((a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
    intro y
    rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
    have h3 : (ZMod.stdAddChar ((y + u) * ξ) : ℂ) * ZMod.stdAddChar (-(y * ξ))
        = ZMod.stdAddChar (u * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [Equiv.coe_addLeft, Complex.ofReal_mul]
    linear_combination (-(a y : ℂ) * (a (y + u) : ℂ)) * h3
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]

lemma parseval (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ y : ZMod p, a y ^ 2 := by
  have h : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ y : ZMod p, a y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_expand]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

lemma fourth_moment (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2
      = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 := by
  have key : ∀ ξ : ZMod p,
      (((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ))) := by
    intro ξ
    have h1 := normSq_fourier a ξ
    have h2 : (starRingEnd ℂ)
          ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ)) := by
      rw [h1, map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]
    rw [Complex.conj_ofReal] at h2
    rw [← h1, ← h2]
    push_cast
    ring
  have h : ((∑ ξ : ZMod p,
        (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h


/-- The `U^2` sum of a function bounded by one is at most `p` times its largest squared Fourier coefficient.
New in this file. -/
lemma u2_le (G : ZMod p → ℝ) (hG : ∀ x, |G x| ≤ 1) :
    ∃ ξ : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
        (G x * G (x + u)) * (G (x + v) * G (x + v + u)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ξ, -, hξ⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ⟨0, Finset.mem_univ _⟩
  refine ⟨ξ, ?_⟩
  have h1 : ∀ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
      (G x * G (x + u)) * (G (x + v) * G (x + v + u)) = (∑ y : ZMod p, G y * G (y + u)) ^ 2 := by
    intro u
    rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun v => rfl)
  have h2 := fourth_moment G
  have h3 : ∑ ζ : ZMod p, (‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2) ^ 2 ≤
      ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 *
        ∑ ζ : ZMod p, ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ζ _ => ?_)
    rw [sq (‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (hξ ζ (Finset.mem_univ _)) (sq_nonneg _)
  rw [parseval G] at h3
  have h5 : ∑ y : ZMod p, G y ^ 2 ≤ (p : ℝ) := by
    calc ∑ y : ZMod p, G y ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hG y)
      _ = (p : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_zmod_real]
  have h6 : (p : ℝ) * ∑ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
      (G x * G (x + u)) * (G (x + v) * G (x + v + u)) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) := by
    calc (p : ℝ) * ∑ u : ZMod p, ∑ v : ZMod p, ∑ x : ZMod p,
          (G x * G (x + u)) * (G (x + v) * G (x + v + u))
        = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, G y * G (y + u)) ^ 2 := by
          rw [Finset.sum_congr rfl (fun u _ => h1 u)]
      _ = ∑ ζ : ZMod p, (‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ζ)‖ ^ 2) ^ 2 := h2.symm
      _ ≤ ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 *
            ((p : ℝ) * ∑ y : ZMod p, G y ^ 2) := h3
      _ ≤ ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hp0.le) (sq_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 hp0

/-- The `U^5` cube sum, written with iterated multiplicative derivatives, is at most `p` times the sum over three
shifts of one squared Fourier coefficient of the third derivative. New in this file. -/
theorem u5_parseval : ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  intro p _ f hf g1 g2 g3 g4
  have hg1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => abs_mul_le_one' (hf x) (hf (x + h₁))
  have hg2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 :=
    fun h₁ h₂ x => abs_mul_le_one' (hg1 h₁ x) (hg1 h₁ (x + h₂))
  have hg3 : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 :=
    fun h₁ h₂ h₃ x => abs_mul_le_one' (hg2 h₁ h₂ x) (hg2 h₁ h₂ (x + h₃))
  choose ξ hξ using fun h₁ h₂ h₃ => u2_le (g3 h₁ h₂ h₃) (hg3 h₁ h₂ h₃)
  refine ⟨ξ, ?_⟩
  simp only [exp_eq_stdAddChar]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun h₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun h₂ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun h₃ _ => ?_)
  exact hξ h₁ h₂ h₃

/-- The `U^4` cube sum, written out, is at most `p` times the sum over two shifts of one squared Fourier
coefficient of the second derivative. New in this file. -/
theorem u4_parseval : ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  intro p _ f hf
  have hG : ∀ h₁ h₂ x : ZMod p, |f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)| ≤ 1 :=
    fun h₁ h₂ x => abs_mul_le_one' (abs_mul_le_one' (abs_mul_le_one' (hf x) (hf (x + h₁)))
      (hf (x + h₂))) (hf (x + h₁ + h₂))
  choose ξ hξ using fun h₁ h₂ =>
    u2_le (fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) (hG h₁ h₂)
  refine ⟨ξ, ?_⟩
  simp only [exp_eq_stdAddChar]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun h₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun h₂ _ => ?_)
  refine le_trans (le_of_eq ?_) (hξ h₁ h₂)
  refine Finset.sum_congr rfl (fun h₃ _ => Finset.sum_congr rfl (fun h₄ _ =>
    Finset.sum_congr rfl (fun x _ => ?_)))
  ring_nf

end Char

end E142GowersSV

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R3_H3_R1_H1_R1.H2 :=
  E142GowersSV.u4_parseval
