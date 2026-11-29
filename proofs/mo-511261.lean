import OMAStatements.S_mo_511261
import Mathlib

namespace OMA.P_mo_511261

open Pointwise OMA.S_mo_511261

/-- The example set, as natural numbers. -/
def S : Finset ℕ := {0, 1, 4, 5, 6, 13, 20, 21, 22, 27, 28, 29}

/-- The example set as a set of reals. -/
noncomputable def A : Finset ℝ := S.image (Nat.cast : ℕ → ℝ)

lemma img_add (T U : Finset ℕ) :
    (T + U).image (Nat.cast : ℕ → ℝ) =
      T.image (Nat.cast : ℕ → ℝ) + U.image (Nat.cast : ℕ → ℝ) := by
  simpa using Finset.image_add (Nat.castAddMonoidHom ℝ) (s := T) (t := U)

lemma g_le (T : Finset ℕ) (G : ℕ)
    (h : ∀ n ∈ T, ∀ m ∈ T, n < m → ∃ k ∈ T, n < k ∧ k ≤ n + G) :
    g (T.image (Nat.cast : ℕ → ℝ)) ≤ G := by
  unfold g
  apply Real.sSup_le _ (by positivity)
  rintro x ⟨a, ha, b, hb, hab, hcon, rfl⟩
  simp only [Finset.mem_image] at ha hb
  obtain ⟨n, hn, rfl⟩ := ha
  obtain ⟨m, hm, rfl⟩ := hb
  have hnm : n < m := by exact_mod_cast hab
  obtain ⟨k, hk, hnk, hkG⟩ := h n hn m hm hnm
  have hmk : m ≤ k := by
    by_contra hc
    rw [not_le] at hc
    exact hcon (k : ℝ) (Finset.mem_image_of_mem _ hk)
      ⟨by exact_mod_cast hnk, by exact_mod_cast hc⟩
  have : (m : ℝ) ≤ n + G := by exact_mod_cast hmk.trans hkG
  linarith

lemma le_g (T : Finset ℕ) (n m : ℕ) (hn : n ∈ T) (hm : m ∈ T) (hnm : n < m)
    (hb : ∀ k ∈ T, ¬ (n < k ∧ k < m)) :
    ((m : ℝ) - n) ≤ g (T.image (Nat.cast : ℕ → ℝ)) := by
  unfold g
  apply le_csSup
  · refine ⟨((T.sup id : ℕ) : ℝ), ?_⟩
    rintro x ⟨a, ha, b, hb', hab, hcon, rfl⟩
    simp only [Finset.mem_image] at ha hb'
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb'
    have hj' : j ≤ T.sup id := Finset.le_sup (f := id) hj
    have h1 : (j : ℝ) ≤ ((T.sup id : ℕ) : ℝ) := by exact_mod_cast hj'
    have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  · refine ⟨n, Finset.mem_image_of_mem _ hn, m, Finset.mem_image_of_mem _ hm,
      by exact_mod_cast hnm, ?_, rfl⟩
    rintro c hc ⟨h1, h2⟩
    simp only [Finset.mem_image] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    exact hb k hk ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma S_le : ∀ n ∈ S, n ≤ 29 := by decide

lemma dA : d A = 29 := by
  unfold d A
  have h1 : sSup ((S.image (Nat.cast : ℕ → ℝ) : Finset ℝ) : Set ℝ) = 29 := by
    apply IsGreatest.csSup_eq
    constructor
    · simp [S]
    · rintro x hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      have : n ≤ 29 := S_le n hn
      exact_mod_cast this
  have h0 : sInf ((S.image (Nat.cast : ℕ → ℝ) : Finset ℝ) : Set ℝ) = 0 := by
    apply IsLeast.csInf_eq
    constructor
    · simp [S]
    · rintro x hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      exact Nat.cast_nonneg n
  rw [h1, h0]
  norm_num

set_option maxRecDepth 100000 in
lemma S3 : S + S + S = Finset.range 88 := by decide

set_option maxRecDepth 100000 in
lemma gap2 : ∀ k ∈ S + S, ¬ (35 < k ∧ k < 40) := by decide

set_option maxRecDepth 100000 in
lemma mem2 : (35 ∈ S + S) ∧ (40 ∈ S + S) := by decide

lemma gapS : ∀ n ∈ S, ∀ m ∈ S, n < m → ∃ k ∈ S, n < k ∧ k ≤ n + 7 := by decide

end OMA.P_mo_511261

set_option maxRecDepth 100000 in
open OMA.P_mo_511261 Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_511261.main := by
  refine ⟨A, ?_, ?_⟩
  · unfold A
    rw [Finset.card_image_of_injective _ Nat.cast_injective]
    decide
  · have e2 : A + A = (S + S).image (Nat.cast : ℕ → ℝ) := (img_add S S).symm
    have e3 : A + A + A = (S + S + S).image (Nat.cast : ℕ → ℝ) := by
      rw [img_add, img_add]; rfl
    have h1 : OMA.S_mo_511261.g A ≤ 7 := by
      have := g_le S 7 gapS
      unfold A
      exact_mod_cast this
    have h3 : OMA.S_mo_511261.g (A + A + A) ≤ 1 := by
      rw [e3]
      have := g_le (S + S + S) 1 (by
        intro n hn m hm hnm
        rw [S3, Finset.mem_range] at hn hm
        refine ⟨n + 1, ?_, by omega, le_refl _⟩
        rw [S3, Finset.mem_range]
        omega)
      exact_mod_cast this
    have h2 : (5 : ℝ) ≤ OMA.S_mo_511261.g (A + A) := by
      rw [e2]
      have := le_g (S + S) 35 40 mem2.1 mem2.2 (by norm_num) gap2
      norm_num at this
      exact this
    rw [dA, div_lt_iff₀ (by norm_num)]
    linarith
