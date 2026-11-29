import OMAStatements.S_mo_200508
import Mathlib

open OMA.S_mo_200508

private lemma convex_upper {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) : Convex ℝ (upper f g) := by
  rintro z ⟨x,hx,hx'⟩ w ⟨y,hy,hy'⟩ a b ha hb hab
  refine ⟨a • x + b • y, ?_, ?_⟩
  · exact (hg.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))
  · exact (hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb))

theorem OMA.solution : type_of% @OMA.S_mo_200508.main := by
  intro n f g₁ g₂ hf hg₁ hg₂ t
  have nonempty (g : (Fin n → ℝ) → ℝ) : (upper f g).Nonempty :=
    ⟨(g 0, f 0), 0, le_rfl, le_rfl⟩
  rw [(convex_upper hf hg₁).convexHull_union (convex_upper hf hg₂) (nonempty _) (nonempty _)]
  constructor
  · rintro ⟨p,x,y,hp,hp',h₁,h₂⟩
    refine ⟨p • (g₁ x, f x) + (1-p) • (g₂ y, f y), mem_convexJoin.mpr ?_, h₁,h₂⟩
    exact ⟨_, ⟨x, le_rfl, le_rfl⟩, _, ⟨y, le_rfl, le_rfl⟩,
      p, 1-p, hp, sub_nonneg.mpr hp', by ring, rfl⟩
  · rintro ⟨z,hz,h₁,h₂⟩
    rcases mem_convexJoin.mp hz with ⟨u,⟨x,hx,hx'⟩,v,⟨y,hy,hy'⟩,a,b,ha,hb,hab,rfl⟩
    have he : 1-a = b := by linarith
    refine ⟨a,x,y,ha,by linarith,?_,?_⟩ <;> rw [he]
    · exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans h₁
    · exact (add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)).trans h₂
