import OMAReductions.R_arxiv_2603_17434_R1
import Mathlib

/-! The two automatic parameters are `2` and `n`. The collision problem for
all other bases separates into an odd-prime-power obstruction (by the
Chebyshev invariant) and a Diophantine intersection problem. -/
namespace OMA.R_arxiv_2603_17434_R1_H2_R1
open Polynomial.Chebyshev

def H1 : Prop := ∀ k j p e : ℕ, 3 ≤ k → 2 ≤ j → p.Prime → 2 < p →
  (S ℤ (j : ℤ)).eval (k : ℤ) ≠ (p : ℤ)^e

def H2 : Prop := ∀ a b i j : ℕ, 3 ≤ a → a < b → 2 ≤ i → 2 ≤ j →
  (S ℤ (i : ℤ)).eval (a : ℤ) = (S ℤ (j : ℤ)).eval (b : ℤ) →
  ∃ p e : ℕ, p.Prime ∧ 2 < p ∧ (S ℤ (i : ℤ)).eval (a : ℤ) = (p : ℤ)^e

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R1.H2 := by
  intro h₁ h₂ n hn
  classical
  let A := {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ, (S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ)}
  change A.ncard ≤ 3
  have hindex {k : ℕ} (hk : k ∈ A) (hkn : k ≠ n) : ∃ j : ℕ, 2 ≤ j ∧ (S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ) := by
    obtain ⟨_,j,hj⟩ := hk
    refine ⟨j, ?_, hj⟩; by_contra! hsmall
    interval_cases j <;> simp at hj <;> omega
  have huniq {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (han : a ≠ n) (hbn : b ≠ n) (h3 : 3 ≤ a) (hlt : a < b) : False := by
    obtain ⟨i,hi,hia⟩ := hindex ha han; obtain ⟨j,hj,hjb⟩ := hindex hb hbn
    obtain ⟨p,e,hp,hp',hpe⟩ := h₂ a b i j h3 hlt hi hj (hia.trans hjb.symm)
    exact h₁ a i p e h3 hi hp hp' hpe
  by_cases hex : ∃ a ∈ A, a ≠ 2 ∧ a ≠ n
  · obtain ⟨a,ha,ha₂,han⟩ := hex
    have sub : A ⊆ ({2,n,a} : Set ℕ) := by
      intro b hb; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; by_contra! h
      have hba := hb.1; have haa := ha.1
      rcases lt_or_gt_of_ne h.2.2 with hlt|hlt
      · exact huniq hb ha h.2.1 han (by omega) hlt
      · exact huniq ha hb han h.2.1 (by omega) hlt
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans (by have h := Set.ncard_insert_le n ({a}:Set ℕ); simp at h; omega))
  · have sub : A ⊆ ({2,n} : Set ℕ) := by
      intro b hb; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; by_contra! h; exact hex ⟨b,hb,h⟩
    exact (Set.ncard_le_ncard sub).trans (by have h := Set.ncard_insert_le 2 ({n}:Set ℕ); simp at h; omega)
end OMA.R_arxiv_2603_17434_R1_H2_R1
