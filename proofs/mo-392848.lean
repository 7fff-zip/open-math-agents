import OMAStatements.S_mo_392848
import Mathlib

namespace OMA.P392848

open OMA.S_mo_392848

theorem main : ∀ (X Z : Type) [MetricSpace X] (f : X → Z), Function.Surjective f →
    (∀ a b : Z, (∃ x : X, f x = a ∧ f x = b) ↔ a = b) ∧
    ((∃ m : MetricSpace Z, m.dist = gap f) ↔
      ∀ a b : Z, a ≠ b → ∃ u : Z → ℝ,
        (∀ x y : X, |u (f x) - u (f y)| ≤ dist x y) ∧
        u a < u b ∧ u b - u a = gap f a b) := by
  intro X Z _ f hf
  have ne (a b : Z) : (values f a b).Nonempty := by
    obtain ⟨x,rfl⟩ := hf a
    obtain ⟨y,rfl⟩ := hf b
    exact ⟨_, x, y, rfl, rfl, rfl⟩
  have bd (a b : Z) : 0 ∈ lowerBounds (values f a b) := by
    rintro _ ⟨x,y,_,_,rfl⟩
    exact dist_nonneg
  have nonneg (a b : Z) : 0 ≤ gap f a b := le_csInf (ne a b) (bd a b)
  have lift (x y : X) : gap f (f x) (f y) ≤ dist x y :=
    csInf_le ⟨0,bd _ _⟩ ⟨x,y,rfl,rfl,rfl⟩
  have diag (a : Z) : gap f a a = 0 := by
    obtain ⟨x,rfl⟩ := hf a
    exact le_antisymm ((lift x x).trans_eq (dist_self x)) (nonneg _ _)
  have symm (a b : Z) : gap f a b = gap f b a := by
    apply congrArg sInf
    ext r
    constructor <;> rintro ⟨x,y,hx,hy,rfl⟩ <;> exact ⟨y,x,hy,hx,dist_comm _ _⟩
  refine ⟨?_, ?_⟩
  · intro a b
    constructor
    · rintro ⟨x,h,k⟩; exact h.symm.trans k
    · rintro rfl; obtain ⟨x,h⟩ := hf a; exact ⟨x,h,h⟩
  constructor
  · rintro ⟨m, hm⟩ a b hab
    let _ := m
    refine ⟨fun t => dist t a, fun x y => (abs_dist_sub_le _ _ _).trans ?_, ?_, ?_⟩
    · rw [← hm] at lift; exact lift _ _
    · simpa using dist_pos.mpr hab.symm
    · simpa [dist_comm b a] using congrFun (congrFun hm a) b
  · intro test
    have bound (u : Z → ℝ) (hu : ∀ x y, |u (f x) - u (f y)| ≤ dist x y)
        (a b : Z) : u b - u a ≤ gap f a b := by
      apply le_csInf (ne a b)
      rintro _ ⟨x,y,rfl,rfl,rfl⟩
      linarith [(abs_le.mp (hu x y)).1]
    refine ⟨{ dist := gap f, dist_self := diag, dist_comm := symm,
              dist_triangle := ?_, eq_of_dist_eq_zero := ?_ }, rfl⟩
    · intro a b c
      by_cases h : a = c
      · subst c; rw [diag]; exact add_nonneg (nonneg _ _) (nonneg _ _)
      obtain ⟨u,hu,_,he⟩ := test a c h
      linarith [bound u hu a b, bound u hu b c]
    · intro a b he
      by_contra h
      obtain ⟨u,_,hlt,hu⟩ := test a b h
      linarith

end OMA.P392848

theorem OMA.solution : type_of% @OMA.S_mo_392848.main := OMA.P392848.main
