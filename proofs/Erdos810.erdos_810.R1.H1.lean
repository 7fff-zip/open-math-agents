import OMAReductions.R_Erdos810_erdos_810_R1
import Mathlib

-- Step Erdos810.erdos_810.R1.H1: hypothesis H1 of reduction Erdos810.erdos_810.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R1.H1 := by
  unfold OMA.R_Erdos810_erdos_810_R1.H1
  intro m n hm hmn G color hc
  have h0 : 0 < n := lt_of_lt_of_le hm hmn
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let c' : Fin n → Fin n → Fin n := fun i j =>
    if h : i.val < m ∧ j.val < m then f (color ⟨i.val, h.1⟩ ⟨j.val, h.2⟩) else ⟨0, h0⟩
  have hc' : ∀ a b : Fin m, c' (f a) (f b) = f (color a b) := by
    intro a b
    simp [c', f, a.isLt, b.isLt]
  refine ⟨G.map f, c', ?_, ?_, ?_⟩
  · rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]
  · intro a b hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨a', b', h, rfl, rfl⟩ := hab
    rw [hc', hc', hc.1 a' b' h]
  · intro a b c d h4
    obtain ⟨⟨pab, pac, pad, pbc, pbd, pcd⟩, hab, hbc, hcd, hda⟩ := h4
    rw [SimpleGraph.map_adj] at hab hbc hcd hda
    obtain ⟨a', b', h1, rfl, rfl⟩ := hab
    obtain ⟨b'', c0, h2, hb, rfl⟩ := hbc
    obtain rfl := f.injective hb
    obtain ⟨c'', d0, h3, hc3, rfl⟩ := hcd
    obtain rfl := f.injective hc3
    obtain ⟨d'', a'', h5, hd, ha⟩ := hda
    obtain rfl := f.injective hd
    obtain rfl := f.injective ha
    rw [hc', hc', hc', hc']
    have key := hc.2 _ _ _ _
      ⟨⟨fun e => pab (congrArg f e), fun e => pac (congrArg f e), fun e => pad (congrArg f e),
        fun e => pbc (congrArg f e), fun e => pbd (congrArg f e), fun e => pcd (congrArg f e)⟩,
        h1, h2, h3, h5⟩
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := key
    exact ⟨f.injective.ne q1, f.injective.ne q2, f.injective.ne q3, f.injective.ne q4,
      f.injective.ne q5, f.injective.ne q6⟩
