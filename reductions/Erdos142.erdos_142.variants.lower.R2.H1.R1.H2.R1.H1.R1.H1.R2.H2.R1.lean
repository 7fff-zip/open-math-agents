import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R2.H1.R2.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R2.H2.

/-!
# Gowers inverse reduction (d3_R3H2R1H2R3H2_R3)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

open Filter Real Finset
open scoped BigOperators NNReal

/-- Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

/-- Gowers `U^5` non-uniformity of 6-AP-free subsets of `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    2 ≤ α ^ 5 * (p : ℝ) →
    (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)

/-- Gowers `U^4` Parseval 2-fold derivative-spectrum extraction on `ZMod p`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Super-polylogarithmic 5-AP, 6-AP from `U^5`, and `k`-AP for `k ≥ 7`. -/
def H4 : Prop :=
(  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) ∧
(  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
(  ∀ k : ℕ, 7 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * exp (-c * log (log (N : ℝ)) ^ A) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S)

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma cyclic_embed_5ap_free {N p : ℕ} (hp : p.Prime) (hpN : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i : ℕ, i < 5 → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < 5), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega); have h1 := hxseq 1 (by omega); rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < 5), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < 5), xs i hi = xs 0 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]; exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < 5), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < 5), xs (4 - i) (by omega) = xs 4 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (4 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (4 - (i + 1) + 1) (by omega) = xs (4 - i) (by omega) := by congr 1; omega
        rw [hEq] at hs
        have : xs (4 - (i + 1)) (by omega) = xs (4 - i) (by omega) + δ := by omega
        rw [this, hprev]; ring
    refine hfree ⟨xs 4 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]; exact hxsS (4 - i) (by omega)

lemma cyclic_embed_6ap_free {N p : ℕ} (hp : p.Prime) (hpN : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 6, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i : ℕ, i < 6 → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < 6), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega); have h1 := hxseq 1 (by omega); rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < 6), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < 6), xs i hi = xs 0 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]; exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < 6), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < 6), xs (5 - i) (by omega) = xs 5 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (5 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (5 - (i + 1) + 1) (by omega) = xs (5 - i) (by omega) := by congr 1; omega
        rw [hEq] at hs
        have : xs (5 - (i + 1)) (by omega) = xs (5 - i) (by omega) + δ := by omega
        rw [this, hprev]; ring
    refine hfree ⟨xs 5 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]; exact hxsS (5 - i) (by omega)

lemma superpolylog_beats_rpow {A c β C_add K L : ℝ} (hA : 1 < A) (hc : 0 < c)
    (hβ0 : 0 < β) (hAβ : 1 < A * β) (hK : 0 < K) (_hCadd : 0 ≤ C_add) (hL : 0 ≤ L) (Q₀ : ℕ) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      t ^ (1 / β) + C_add < c * t ^ A ∧
      K * t ^ (1 / β) + L ≤ Real.exp t ∧
      (Q₀ : ℝ) ≤ Real.exp (Real.exp t) := by
  have hlt : 1 / β < A := (div_lt_iff₀ hβ0).mpr (by linarith)
  have hdiff : 0 < A - 1 / β := by linarith
  have h1 : ∀ᶠ t : ℝ in atTop, 2 / c ≤ t ^ (A - 1 / β) :=
    (tendsto_rpow_atTop hdiff).eventually_ge_atTop (2 / c)
  have h2 : ∀ᶠ t : ℝ in atTop, (C_add + 1) / (c / 2) ≤ t ^ A :=
    (tendsto_rpow_atTop (by linarith : 0 < A)).eventually_ge_atTop ((C_add + 1) / (c / 2))
  let m : ℕ := ⌈1 / β⌉₊ + 1
  have hm_ge : 1 / β ≤ ((m - 1 : ℕ) : ℝ) := by
    have : m - 1 = ⌈1 / β⌉₊ := by omega
    rw [this]; exact Nat.le_ceil _
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp h1
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp h2
  let T₀ : ℝ := max (max (max 2 T1) (max T2 (2 * K * (Nat.factorial m : ℝ) + 2 * L + 2)))
    (Real.log (Real.log ((Q₀ : ℝ) + 3) + 3) + 2)
  refine ⟨T₀, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT1t : 2 / c ≤ t ^ (A - 1 / β) :=
    hT1 t (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) ht)
  have hT2t : (C_add + 1) / (c / 2) ≤ t ^ A :=
    hT2 t (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) ht)
  have hT3t : 2 * K * (Nat.factorial m : ℝ) + 2 * L + 2 ≤ t :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) ht
  have hT4t : Real.log (Real.log ((Q₀ : ℝ) + 3) + 3) + 2 ≤ t :=
    le_trans (le_max_right _ _) ht
  refine ⟨?_, ?_, ?_⟩
  · have hmul_A : t ^ A = t ^ (1 / β) * t ^ (A - 1 / β) := by
      rw [← Real.rpow_add htpos]; congr 1; ring
    have hpart1 : t ^ (1 / β) ≤ (c / 2) * t ^ A := by
      rw [hmul_A]
      have hrp : 0 ≤ t ^ (1 / β) := Real.rpow_nonneg htpos.le _
      have hmul := mul_le_mul_of_nonneg_left hT1t hrp
      have hdiv : (c / 2) * (t ^ (1 / β) * (2 / c)) = t ^ (1 / β) := by field_simp [hc.ne']
      have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ c / 2 by positivity)
      linarith
    have hpart2 : C_add + 1 ≤ (c / 2) * t ^ A := by
      rwa [div_le_iff₀ (show 0 < c / 2 by positivity), mul_comm] at hT2t
    linarith
  · have hpow_le : t ^ (1 / β) ≤ t ^ (m - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht1 hm_ge
    have hm_pos : 1 ≤ m := by omega
    have htm : t ^ (m - 1) * t = t ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hfac : t ^ m / (Nat.factorial m : ℝ) ≤ Real.exp t :=
      Real.pow_div_factorial_le_exp t htpos.le m
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have htm_le : t ^ m ≤ (Nat.factorial m : ℝ) * Real.exp t := by
      rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
    have h1_le : K * t ^ (1 / β) ≤ (1 / 2) * Real.exp t := by
      have hKt : K * t ^ (1 / β) * t ≤ K * ((Nat.factorial m : ℝ) * Real.exp t) := by
        calc K * t ^ (1 / β) * t ≤ K * t ^ (m - 1) * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK.le) htpos.le
          _ = K * (t ^ (m - 1) * t) := by ring
          _ = K * t ^ m := by rw [htm]
          _ ≤ K * ((Nat.factorial m : ℝ) * Real.exp t) := by nlinarith
      have h2Kt : 2 * K * (Nat.factorial m : ℝ) ≤ t := by linarith
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      have : (2 * K * (Nat.factorial m : ℝ)) * Real.exp t ≤ t * Real.exp t :=
        mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
      nlinarith
    have h2_le : L ≤ (1 / 2) * Real.exp t := by
      have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      have hKfac : 0 ≤ 2 * K * (Nat.factorial m : ℝ) := by positivity
      linarith
    linarith
  · have hQ3 : 0 < (Q₀ : ℝ) + 3 := by positivity
    have hlogQ3_pos : 0 < Real.log ((Q₀ : ℝ) + 3) + 3 := by
      have : 0 ≤ Real.log ((Q₀ : ℝ) + 3) := Real.log_nonneg (by linarith)
      linarith
    have hexp1 : Real.log ((Q₀ : ℝ) + 3) + 3 ≤ Real.exp t := by
      have hle : Real.log (Real.log ((Q₀ : ℝ) + 3) + 3) ≤ t := by linarith
      exact (Real.log_le_iff_le_exp hlogQ3_pos).mp hle
    have hexp2 : (Q₀ : ℝ) + 3 ≤ Real.exp (Real.exp t) := by
      have hle : Real.log ((Q₀ : ℝ) + 3) ≤ Real.exp t := by linarith
      exact (Real.log_le_iff_le_exp hQ3).mp hle
    linarith

lemma contra_5ap_spec {A c β T₀ : ℝ} {Q₀ : ℕ}
    (hvn : H1)
    (hpars : ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
      ∃ ξ : ZMod p → ZMod p → ZMod p,
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
        (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2)
    (hQ₀ : ∀ q ≥ Q₀, ∀ [Fact q.Prime] (E : Finset (ZMod q)),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E)
    (hβ0 : 0 < β)
    (hT₀ : ∀ t : ℝ, T₀ ≤ t →
      t ^ (1 / β) + Real.log 2 < c * t ^ A ∧
      4 * t ^ (1 / β) + Real.log 32 ≤ Real.exp t ∧
      ((max Q₀ 16 : ℕ) : ℝ) ≤ Real.exp (Real.exp t))
    {N : ℕ} {S : Finset ℕ} (hN1 : 1 < N) (hSne : S.Nonempty) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S)
    (hTlog : T₀ ≤ Real.log (Real.log (N : ℝ)))
    (hp_bud : (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β ≤ Real.log (Real.log (N : ℝ))) :
    False := by
  set p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hN_lt_q : (N : ℝ) < (q : ℝ) := by exact_mod_cast (show N < q by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hlogN_le_logq : Real.log (N : ℝ) ≤ Real.log (q : ℝ) := Real.log_le_log hN_pos hN_lt_q.le
  have ht_ge_logN : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (q : ℝ)) :=
    Real.log_le_log hlogN_pos hlogN_le_logq
  set t : ℝ := Real.log (Real.log (q : ℝ))
  have ht_ge : T₀ ≤ t := le_trans hTlog ht_ge_logN
  obtain ⟨hbeat1, hbeat2, hbeat3⟩ := hT₀ t ht_ge
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlogN_pos hlogN_le_logq
  have hexpt : Real.exp t = Real.log (q : ℝ) := Real.exp_log hlogq_pos
  have hexpexpt : Real.exp (Real.exp t) = (q : ℝ) := by rw [hexpt, Real.exp_log hq_pos]
  have hq_ge_Q0 : Q₀ ≤ q := by
    have h1 : ((max Q₀ 16 : ℕ) : ℝ) ≤ (q : ℝ) := by rwa [hexpexpt] at hbeat3
    have h2 : max Q₀ 16 ≤ q := by exact_mod_cast h1
    omega
  have hp_le_trpow : p ≤ t ^ (1 / β) := by
    have h1 : p ^ β ≤ t := le_trans hp_bud ht_ge_logN
    have h2 : (p ^ β) ^ (1 / β) ≤ t ^ (1 / β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) h1 (by positivity)
    rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h2
    exact h2
  have hE := cyclic_embed_5ap_free hq_prime hq_gt hS hfree
  set E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  have hEcard : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hE.1
  have hlog_le_p : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ p := le_max_right _ _
  have h2N_le : 2 * (N : ℝ) / (S.card : ℝ) ≤ Real.exp p :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog_le_p
  have hS_ge : 2 * (N : ℝ) * Real.exp (-p) ≤ (S.card : ℝ) := by
    rw [Real.exp_neg]
    have h1 : 2 * (N : ℝ) ≤ Real.exp p * (S.card : ℝ) := by rwa [div_le_iff₀ hScard_pos] at h2N_le
    rw [mul_inv_le_iff₀ (Real.exp_pos p)]; linarith
  have hq_le4N : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show q ≤ 4 * N by omega)
  set α : ℝ := (E.card : ℝ) / (q : ℝ)
  have hα_ge : Real.exp (-p) / 2 ≤ α := by
    dsimp only [α]; rw [hEcard, div_le_div_iff₀ (by norm_num) hq_pos]
    have := mul_le_mul_of_nonneg_right hq_le4N (Real.exp_pos (-p)).le; linarith
  have hα_exp : Real.exp (-(p + Real.log 2)) ≤ α := by
    have heq : Real.exp (-(p + Real.log 2)) = Real.exp (-p) / 2 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
    rwa [heq]
  have hEgt : (q : ℝ) * Real.exp (-c * t ^ A) < (E.card : ℝ) := by
    have hexp_lt : Real.exp (-c * t ^ A) < Real.exp (-(p + Real.log 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h1 := mul_lt_mul_of_pos_left (lt_of_lt_of_le hexp_lt hα_exp) hq_pos
    have hqα : (q : ℝ) * α = (E.card : ℝ) := mul_div_cancel₀ (E.card : ℝ) hq_pos.ne'
    rwa [hqα] at h1
  have hdense : 2 ≤ α ^ 4 * (q : ℝ) := by
    have h4p : 4 * p + Real.log 32 ≤ Real.log (q : ℝ) := by rw [← hexpt]; linarith
    have hexp_le_q : Real.exp (4 * p + Real.log 32) ≤ (q : ℝ) := (Real.le_log_iff_exp_le hq_pos).mp h4p
    have h32 : Real.exp (4 * p + Real.log 32) = 32 * Real.exp (4 * p) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 32), mul_comm]
    rw [h32] at hexp_le_q
    have hα4 : (Real.exp (-p) / 2) ^ 4 ≤ α ^ 4 := pow_le_pow_left₀ (by positivity) hα_ge 4
    have hexp_prod : Real.exp (-p) ^ 4 * Real.exp (4 * p) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (2 : ℝ) = (Real.exp (-p) / 2) ^ 4 * (32 * Real.exp (4 * p)) := by
          have : (Real.exp (-p) / 2) ^ 4 * (32 * Real.exp (4 * p)) =
              2 * (Real.exp (-p) ^ 4 * Real.exp (4 * p)) := by ring
          rw [this, hexp_prod, mul_one]
      _ ≤ α ^ 4 * (32 * Real.exp (4 * p)) := mul_le_mul_of_nonneg_right hα4 (by positivity)
      _ ≤ α ^ 4 * (q : ℝ) := mul_le_mul_of_nonneg_left hexp_le_q (by positivity)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hu4 := hvn q E hE.2 hdense
  obtain ⟨ξ, hξ⟩ := hpars q f (balanced_abs_le_one E)
  have hmul : (q : ℝ) * ((q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) ≤
      (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    have hpow : (q : ℝ) * ((q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) = (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 := by ring
    rw [hpow]; exact hu4.trans hξ
  exact hE.2 (hQ₀ q hq_ge_Q0 E hEgt ⟨ξ, le_of_mul_le_mul_left hmul hq_pos⟩)

lemma contra_6ap_u5 {A c β T₀ : ℝ} {Q₀ : ℕ}
    (hvn : H2)
    (hQ₀ : ∀ q ≥ Q₀, ∀ [Fact q.Prime] (E : Finset (ZMod q)),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E)
    (hβ0 : 0 < β)
    (hT₀ : ∀ t : ℝ, T₀ ≤ t →
      t ^ (1 / β) + Real.log 2 < c * t ^ A ∧
      5 * t ^ (1 / β) + Real.log 64 ≤ Real.exp t ∧
      ((max Q₀ 16 : ℕ) : ℝ) ≤ Real.exp (Real.exp t))
    {N : ℕ} {S : Finset ℕ} (hN1 : 1 < N) (hSne : S.Nonempty) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 6, a + i * d ∈ S)
    (hTlog : T₀ ≤ Real.log (Real.log (N : ℝ)))
    (hp_bud : (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β ≤ Real.log (Real.log (N : ℝ))) :
    False := by
  set p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hN_lt_q : (N : ℝ) < (q : ℝ) := by exact_mod_cast (show N < q by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hlogN_le_logq : Real.log (N : ℝ) ≤ Real.log (q : ℝ) := Real.log_le_log hN_pos hN_lt_q.le
  have ht_ge_logN : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (q : ℝ)) :=
    Real.log_le_log hlogN_pos hlogN_le_logq
  set t : ℝ := Real.log (Real.log (q : ℝ))
  have ht_ge : T₀ ≤ t := le_trans hTlog ht_ge_logN
  obtain ⟨hbeat1, hbeat2, hbeat3⟩ := hT₀ t ht_ge
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlogN_pos hlogN_le_logq
  have hexpt : Real.exp t = Real.log (q : ℝ) := Real.exp_log hlogq_pos
  have hexpexpt : Real.exp (Real.exp t) = (q : ℝ) := by rw [hexpt, Real.exp_log hq_pos]
  have hq_ge_Q0 : Q₀ ≤ q := by
    have h1 : ((max Q₀ 16 : ℕ) : ℝ) ≤ (q : ℝ) := by rwa [hexpexpt] at hbeat3
    have h2 : max Q₀ 16 ≤ q := by exact_mod_cast h1
    omega
  have hp_le_trpow : p ≤ t ^ (1 / β) := by
    have h1 : p ^ β ≤ t := le_trans hp_bud ht_ge_logN
    have h2 : (p ^ β) ^ (1 / β) ≤ t ^ (1 / β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) h1 (by positivity)
    rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h2
    exact h2
  have hE := cyclic_embed_6ap_free hq_prime hq_gt hS hfree
  set E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  have hEcard : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hE.1
  have hlog_le_p : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ p := le_max_right _ _
  have h2N_le : 2 * (N : ℝ) / (S.card : ℝ) ≤ Real.exp p :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog_le_p
  have hS_ge : 2 * (N : ℝ) * Real.exp (-p) ≤ (S.card : ℝ) := by
    rw [Real.exp_neg]
    have h1 : 2 * (N : ℝ) ≤ Real.exp p * (S.card : ℝ) := by rwa [div_le_iff₀ hScard_pos] at h2N_le
    rw [mul_inv_le_iff₀ (Real.exp_pos p)]; linarith
  have hq_le4N : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show q ≤ 4 * N by omega)
  set α : ℝ := (E.card : ℝ) / (q : ℝ)
  have hα_ge : Real.exp (-p) / 2 ≤ α := by
    dsimp only [α]; rw [hEcard, div_le_div_iff₀ (by norm_num) hq_pos]
    have := mul_le_mul_of_nonneg_right hq_le4N (Real.exp_pos (-p)).le; linarith
  have hα_exp : Real.exp (-(p + Real.log 2)) ≤ α := by
    have heq : Real.exp (-(p + Real.log 2)) = Real.exp (-p) / 2 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
    rwa [heq]
  have hEgt : (q : ℝ) * Real.exp (-c * t ^ A) < (E.card : ℝ) := by
    have hexp_lt : Real.exp (-c * t ^ A) < Real.exp (-(p + Real.log 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h1 := mul_lt_mul_of_pos_left (lt_of_lt_of_le hexp_lt hα_exp) hq_pos
    have hqα : (q : ℝ) * α = (E.card : ℝ) := mul_div_cancel₀ (E.card : ℝ) hq_pos.ne'
    rwa [hqα] at h1
  have hdense : 2 ≤ α ^ 5 * (q : ℝ) := by
    have h5p : 5 * p + Real.log 64 ≤ Real.log (q : ℝ) := by rw [← hexpt]; linarith
    have hexp_le_q : Real.exp (5 * p + Real.log 64) ≤ (q : ℝ) := (Real.le_log_iff_exp_le hq_pos).mp h5p
    have h64 : Real.exp (5 * p + Real.log 64) = 64 * Real.exp (5 * p) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 64), mul_comm]
    rw [h64] at hexp_le_q
    have hα5 : (Real.exp (-p) / 2) ^ 5 ≤ α ^ 5 := pow_le_pow_left₀ (by positivity) hα_ge 5
    have hexp_prod : Real.exp (-p) ^ 5 * Real.exp (5 * p) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hq_pos.le
    calc (2 : ℝ) = (Real.exp (-p) / 2) ^ 5 * (64 * Real.exp (5 * p)) := by
          have : (Real.exp (-p) / 2) ^ 5 * (64 * Real.exp (5 * p)) =
              2 * (Real.exp (-p) ^ 5 * Real.exp (5 * p)) := by ring
          rw [this, hexp_prod, mul_one]
      _ ≤ α ^ 5 * (64 * Real.exp (5 * p)) :=
          mul_le_mul_of_nonneg_right hα5 (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      _ ≤ α ^ 5 * (q : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_le_q (pow_nonneg hα_nn 5)
  exact hE.2 (hQ₀ q hq_ge_Q0 E hEgt (hvn q E hE.2 hdense))

lemma contra_hi_ap {k : ℕ} {A c β T₀ : ℝ} {N₀ : ℕ}
    (hN₀ : ∀ N ≥ N₀, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * exp (-c * log (log (N : ℝ)) ^ A) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S)
    (hβ0 : 0 < β)
    (hT₀ : ∀ t : ℝ, T₀ ≤ t →
      t ^ (1 / β) + 0 < c * t ^ A ∧
      1 * t ^ (1 / β) + 0 ≤ Real.exp t ∧
      ((max N₀ 16 : ℕ) : ℝ) ≤ Real.exp (Real.exp t))
    {N : ℕ} {S : Finset ℕ} (hN1 : 1 < N) (hSne : S.Nonempty) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S)
    (hTlog : T₀ ≤ Real.log (Real.log (N : ℝ)))
    (hp_bud : (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β ≤ Real.log (Real.log (N : ℝ))) :
    False := by
  set p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set t : ℝ := Real.log (Real.log (N : ℝ))
  obtain ⟨hbeat1, _, hbeat3⟩ := hT₀ t hTlog
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hexpexpt : Real.exp (Real.exp t) = (N : ℝ) := by
    dsimp only [t]; rw [Real.exp_log hlogN_pos, Real.exp_log hN_pos]
  have hN_ge_N0 : N₀ ≤ N := by
    have h1 : ((max N₀ 16 : ℕ) : ℝ) ≤ (N : ℝ) := by rwa [hexpexpt] at hbeat3
    have h2 : max N₀ 16 ≤ N := by exact_mod_cast h1
    omega
  have hp_le_trpow : p ≤ t ^ (1 / β) := by
    have h2 : (p ^ β) ^ (1 / β) ≤ t ^ (1 / β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) hp_bud (by positivity)
    rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h2
    exact h2
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hlog_le_p : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ p := le_max_right _ _
  have h2N_le : 2 * (N : ℝ) / (S.card : ℝ) ≤ Real.exp p :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog_le_p
  have hS_ge : 2 * (N : ℝ) * Real.exp (-p) ≤ (S.card : ℝ) := by
    rw [Real.exp_neg]
    have h1 : 2 * (N : ℝ) ≤ Real.exp p * (S.card : ℝ) := by rwa [div_le_iff₀ hScard_pos] at h2N_le
    rw [mul_inv_le_iff₀ (Real.exp_pos p)]; linarith
  have hSgt : (N : ℝ) * Real.exp (-c * t ^ A) < (S.card : ℝ) := by
    have hexp_lt : Real.exp (-c * t ^ A) < Real.exp (-p) := Real.exp_lt_exp.mpr (by linarith)
    have h1 := mul_lt_mul_of_pos_left hexp_lt hN_pos
    have h2 : (N : ℝ) * Real.exp (-p) ≤ 2 * (N : ℝ) * Real.exp (-p) := by
      have := mul_pos hN_pos (Real.exp_pos (-p)); linarith
    linarith
  exact hfree (hN₀ N hN_ge_N0 S hS hSgt)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro hvn4 hvn5 hpars4 ⟨h5, h6, hhi⟩ k hk
  by_cases hk5 : k = 5
  · subst hk5
    obtain ⟨A, c, hA1, hc, hP⟩ := h5
    obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hP
    let ν : ℝ := min (1 / 2) ((A - 1) / A)
    have hν0 : 0 < ν := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hν1 : ν < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let β : ℝ := 1 - ν / 2
    have hβ0 : 0 < β := by dsimp only [β]; linarith
    have hAβ : 1 < A * β := by
      have hνA : ν ≤ (A - 1) / A := min_le_right _ _
      have hApos : 0 < A := by linarith
      have hAν : A * ν ≤ A - 1 := by
        have := mul_le_mul_of_nonneg_left hνA hApos.le
        rwa [mul_div_cancel₀ _ hApos.ne'] at this
      dsimp only [β]; linarith
    obtain ⟨T₀, hT₀2, hT₀⟩ := superpolylog_beats_rpow hA1 hc hβ0 hAβ
      (show (0 : ℝ) < 4 by norm_num) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32)) (max Q₀ 16)
    refine ⟨0, ν, 1, 1, 1, 2, T₀, le_refl 0, hν0, hν1, one_pos, one_pos, one_pos, ?_⟩
    intro N S hN2 hS hScard hfree p _ hbud
    exfalso
    dsimp only [p] at hbud
    rw [sub_zero, one_mul] at hbud
    have hp_nn : 0 ≤ (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β :=
      Real.rpow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _
    have hbud' : (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β + T₀ ≤ Real.log (Real.log (N : ℝ)) := hbud
    exact contra_5ap_spec hvn4 hpars4 hQ₀ hβ0 hT₀ (by omega) (Finset.card_pos.mp hScard) hS hfree (by linarith) (by linarith)
  · by_cases hk6 : k = 6
    · subst hk6
      obtain ⟨A, c, hA1, hc, hP⟩ := h6
      obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hP
      let ν : ℝ := min (1 / 2) ((A - 1) / A)
      have hν0 : 0 < ν := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
      have hν1 : ν < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let β : ℝ := 1 - ν / 2
      have hβ0 : 0 < β := by dsimp only [β]; linarith
      have hAβ : 1 < A * β := by
        have hνA : ν ≤ (A - 1) / A := min_le_right _ _
        have hApos : 0 < A := by linarith
        have hAν : A * ν ≤ A - 1 := by
          have := mul_le_mul_of_nonneg_left hνA hApos.le
          rwa [mul_div_cancel₀ _ hApos.ne'] at this
        dsimp only [β]; linarith
      obtain ⟨T₀, hT₀2, hT₀⟩ := superpolylog_beats_rpow hA1 hc hβ0 hAβ
        (show (0 : ℝ) < 5 by norm_num) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 64)) (max Q₀ 16)
      refine ⟨0, ν, 1, 1, 1, 2, T₀, le_refl 0, hν0, hν1, one_pos, one_pos, one_pos, ?_⟩
      intro N S hN2 hS hScard hfree p _ hbud
      exfalso
      dsimp only [p] at hbud
      rw [sub_zero, one_mul] at hbud
      have hp_nn : 0 ≤ (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β :=
        Real.rpow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _
      have hbud' : (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β + T₀ ≤ Real.log (Real.log (N : ℝ)) := hbud
      exact contra_6ap_u5 hvn5 hQ₀ hβ0 hT₀ (by omega) (Finset.card_pos.mp hScard) hS hfree (by linarith) (by linarith)
    · obtain ⟨A, c, hA1, hc, hN_ev⟩ := hhi k (by omega)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN_ev
      let ν : ℝ := min (1 / 2) ((A - 1) / A)
      have hν0 : 0 < ν := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
      have hν1 : ν < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let β : ℝ := 1 - ν / 2
      have hβ0 : 0 < β := by dsimp only [β]; linarith
      have hAβ : 1 < A * β := by
        have hνA : ν ≤ (A - 1) / A := min_le_right _ _
        have hApos : 0 < A := by linarith
        have hAν : A * ν ≤ A - 1 := by
          have := mul_le_mul_of_nonneg_left hνA hApos.le
          rwa [mul_div_cancel₀ _ hApos.ne'] at this
        dsimp only [β]; linarith
      obtain ⟨T₀, hT₀2, hT₀⟩ := superpolylog_beats_rpow hA1 hc hβ0 hAβ
        (show (0 : ℝ) < 1 by norm_num) (le_refl 0) (le_refl 0) (max N₀ 16)
      refine ⟨0, ν, 1, 1, 1, 2, T₀, le_refl 0, hν0, hν1, one_pos, one_pos, one_pos, ?_⟩
      intro N S hN2 hS hScard hfree p _ hbud
      exfalso
      dsimp only [p] at hbud
      rw [sub_zero, one_mul] at hbud
      have hp_nn : 0 ≤ (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β :=
        Real.rpow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _
      have hbud' : (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β + T₀ ≤ Real.log (Real.log (N : ℝ)) := hbud
      exact contra_hi_ap hN₀ hβ0 hT₀ (by omega) (Finset.card_pos.mp hScard) hS hfree (by linarith) (by linarith)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1
