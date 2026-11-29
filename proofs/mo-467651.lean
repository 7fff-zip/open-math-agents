import OMAStatements.S_mo_467651
import Mathlib

namespace OMA.P_mo_467651

open Finset OMA.S_mo_467651

/-- The sign of player `i` for the team `B`. -/
def sg (B : Finset (Fin 6)) (i : Fin 6) : ℤ := if i ∈ B then 1 else -1

/-- The 3-sets meeting `A0` in exactly two players. -/
def S2 (A0 : Finset (Fin 6)) : Finset (Finset (Fin 6)) :=
  (powersetCard 3 univ).filter (fun B => (B ∩ A0).card = 2)

theorem key_int : ∀ A0 ∈ powersetCard 3 (univ : Finset (Fin 6)), ∀ i : Fin 6,
    ∑ B ∈ S2 A0, sg B i = 3 * sg A0 i := by
  decide +kernel

/-- The excess of team `B` over the complement. -/
noncomputable def g (a : Fin 6 → ℝ) (B : Finset (Fin 6)) : ℝ := ∑ i, a i * (sg B i : ℝ)

theorem g_eq (a : Fin 6 → ℝ) (B : Finset (Fin 6)) :
    g a B = ∑ i ∈ B, a i - ∑ i ∈ Bᶜ, a i := by
  have h : ∀ i, a i * (sg B i : ℝ) = if i ∈ B then a i else - a i := by
    intro i
    unfold sg
    split_ifs <;> simp
  simp only [g, h]
  rw [Finset.sum_ite]
  have h1 : univ.filter (fun i => i ∈ B) = B := by ext; simp
  have h2 : univ.filter (fun i => ¬ i ∈ B) = Bᶜ := by ext; simp
  rw [h1, h2, Finset.sum_neg_distrib]
  ring

theorem g_sum (a : Fin 6 → ℝ) (A0 : Finset (Fin 6)) (hA0 : A0 ∈ powersetCard 3 univ) :
    ∑ B ∈ S2 A0, g a B = 3 * g a A0 := by
  simp only [g]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum]
  have := key_int A0 hA0 i
  have h' : (∑ B ∈ S2 A0, (sg B i : ℝ)) = 3 * (sg A0 i : ℝ) := by
    exact_mod_cast this
  rw [h']
  ring

theorem no19 (a : Fin 6 → ℝ) : w 6 3 a ≠ 19 := by
  intro hw
  set S := powersetCard 3 (univ : Finset (Fin 6)) with hS
  set P : Finset (Fin 6) → Prop := fun A => ∑ i ∈ Aᶜ, a i ≤ ∑ i ∈ A, a i with hP
  have hW : univ.filter (fun A : Finset (Fin 6) => A.card = 3 ∧ P A) = S.filter P := by
    ext A
    simp [hS, mem_powersetCard]
  have hc : (S.filter P).card = 19 := by
    rw [← hW]
    exact hw
  have hS20 : S.card = 20 := by
    rw [hS, card_powersetCard]
    rfl
  have hc1 : (S.filter (fun A => ¬ P A)).card = 1 := by
    have := Finset.card_filter_add_card_filter_not (s := S) P
    omega
  obtain ⟨A0, hA0⟩ := Finset.card_eq_one.1 hc1
  have hmem : A0 ∈ S.filter (fun A => ¬ P A) := by
    rw [hA0]
    exact Finset.mem_singleton_self A0
  have hA0S : A0 ∈ S := (Finset.mem_filter.1 hmem).1
  have hA0P : ¬ P A0 := (Finset.mem_filter.1 hmem).2
  have hothers : ∀ B ∈ S, B ≠ A0 → P B := by
    intro B hB hne
    by_contra hPB
    have : B ∈ S.filter (fun A => ¬ P A) := Finset.mem_filter.2 ⟨hB, hPB⟩
    rw [hA0, Finset.mem_singleton] at this
    exact hne this
  have hcard : ∀ B : Finset (Fin 6), B ∈ S ↔ B.card = 3 := by
    intro B
    simp [hS, mem_powersetCard]
  have hzero : ∀ B ∈ S2 A0, g a B = 0 := by
    intro B hB
    simp only [S2, Finset.mem_filter] at hB
    obtain ⟨hB1, hB2⟩ := hB
    have hBA : B ≠ A0 := by
      rintro rfl
      rw [Finset.inter_self, (hcard B).1 hB1] at hB2
      omega
    have hBc : Bᶜ ≠ A0 := by
      rintro rfl
      rw [Finset.inter_compl] at hB2
      simp at hB2
    have hBcS : Bᶜ ∈ S := by
      rw [hcard, Finset.card_compl, (hcard B).1 hB1]
      rfl
    have p1 := hothers B hB1 hBA
    have p2 := hothers Bᶜ hBcS hBc
    simp only [hP, compl_compl] at p1 p2
    rw [g_eq]
    linarith
  have h3 := g_sum a A0 hA0S
  rw [Finset.sum_eq_zero hzero, g_eq] at h3
  apply hA0P
  simp only [hP]
  linarith

end OMA.P_mo_467651

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467651.main) := by
  intro h
  obtain ⟨a, -, -, ha⟩ := h 6 3 19 (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide)
  exact OMA.P_mo_467651.no19 a ha
