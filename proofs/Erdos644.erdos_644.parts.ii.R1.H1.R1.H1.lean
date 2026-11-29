import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R1
import Mathlib

/-! Any three uniform edges on fewer than `3*k` vertices admit a two-point transversal. -/
open Finset

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1.H1 := by
  classical
  intro k hk E hu hsmall
  have hne (e) (he : e ∈ E) : e.Nonempty := Finset.card_pos.mp (by rw [hu e he]; exact hk)
  interval_cases h : E.card
  · have hE := Finset.card_eq_zero.mp h
    subst E; exact ⟨∅, by simp, by simp⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    obtain ⟨x,hx⟩ := hne a (by simp [ha]); subst E
    exact ⟨{x}, by simp, by simpa using hx⟩
  · obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp h
    obtain ⟨x,hx⟩ := hne a (by simp [hab]); obtain ⟨y,hy⟩ := hne b (by simp [hab]); subst E
    refine ⟨{x,y}, Finset.card_le_two, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; grind
  · obtain ⟨a,b,c,_,_,_,habc⟩ := Finset.card_eq_three.mp h
    have ha := hu a (by simp [habc]); have hb := hu b (by simp [habc]); have hc := hu c (by simp [habc])
    obtain ⟨x,hx⟩ := hne a (by simp [habc]); obtain ⟨y,hy⟩ := hne b (by simp [habc]); obtain ⟨z,hz⟩ := hne c (by simp [habc]); subst E
    by_cases d₁ : Disjoint a b
    · by_cases d₂ : Disjoint a c
      · by_cases d₃ : Disjoint b c
        · have hcard := Finset.card_le_univ ((a ∪ b) ∪ c)
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d₂,d₃⟩), Finset.card_union_of_disjoint d₁, ha,hb,hc,Fintype.card_fin] at hcard
          omega
        · obtain ⟨w,hw,hv⟩ := Finset.not_disjoint_iff.mp d₃
          refine ⟨{x,w},Finset.card_le_two,?_⟩
          simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]; grind
      · obtain ⟨w,hw,hv⟩ := Finset.not_disjoint_iff.mp d₂
        refine ⟨{y,w},Finset.card_le_two,?_⟩
        simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]; grind
    · obtain ⟨w,hw,hv⟩ := Finset.not_disjoint_iff.mp d₁
      refine ⟨{z,w},Finset.card_le_two,?_⟩
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]; grind
