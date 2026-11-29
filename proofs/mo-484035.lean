import OMAStatements.S_mo_484035
import Mathlib

open OMA.S_mo_484035

namespace Proof_mo_484035

theorem main : ∀ n : ℕ, 2 ≤ n → (winners n).Nonempty ∧ ∀ w ∈ winners n,
    w ⊆ ground n ∧ w.Nonempty ∧ (ground n \ w).Nonempty ∧
    ∀ a : Finset ℕ, a ⊆ ground n → a.Nonempty → (ground n \ a).Nonempty →
      min (variance (stats a)) (variance (stats (ground n \ a))) ≤
      min (variance (stats w)) (variance (stats (ground n \ w))) := by
  have ins {s : Finset ℕ} {x : ℕ} (h : x ∉ s) :
      stats (insert x s) = takeStep x (stats s) := by simp [stats,takeStep,h,Nat.add_comm]
  have next (n : ℕ) : ground (n+1) = insert (n+1) (ground n) := by
    ext x
    simp only [ground,Finset.mem_Icc,Finset.mem_insert]
    omega
  have inv (n : ℕ) :
      (∀ t ∈ table n, recover n t ⊆ ground n ∧ stats (recover n t) = t) ∧
      (∀ s ⊆ ground n, stats s ∈ table n) := by
    induction n with
    | zero => simp [table,recover,ground,stats]
    | succ n ih =>
      constructor
      · intro t ht
        by_cases hold : t ∈ table n
        · obtain ⟨hs,he⟩ := ih.1 t hold
          exact ⟨by simpa [recover,hold,next] using hs.trans (Finset.subset_insert (n+1) (ground n)), by simpa [recover,hold] using he⟩
        · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp ht).resolve_left hold)
          obtain ⟨hs,he⟩ := ih.1 u hu
          have hnew : n+1 ∉ recover n u := fun h => (by have := (Finset.mem_Icc.mp (hs h)).2; omega)
          have undo : minus (takeStep (n+1) u) (1,n+1,(n+1)^2) = u := by simp [minus,takeStep]
          rw [recover,if_neg hold,undo,next,ins hnew,he]
          exact ⟨Finset.insert_subset_insert _ hs,rfl⟩
      · intro s hs
        rw [next] at hs
        by_cases h : n+1 ∈ s
        · have hsub : s.erase (n+1) ⊆ ground n := by
            intro x hx
            exact (Finset.mem_insert.mp (hs (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ih.2 _ hsub,?_⟩)
          rw [← ins (Finset.notMem_erase _ _), Finset.insert_erase h]
        · apply Finset.mem_union_left
          apply ih.2
          intro x hx
          exact (Finset.mem_insert.mp (hs hx)).resolve_left (fun e => h (e ▸ hx))
  intro n hn
  have cardG : (ground n).card = n := by simp [ground]
  have comp (s : Finset ℕ) (hs : s ⊆ ground n) :
      stats (ground n \ s) = minus (stats (ground n)) (stats s) := by
    have hsum (f : ℕ → ℕ) : (∑ i ∈ ground n \ s, f i) = (∑ i ∈ ground n, f i) - ∑ i ∈ s, f i := by
      have h := Finset.sum_sdiff (f := f) hs
      omega
    simp [stats,minus,Finset.card_sdiff_of_subset hs,hsum]
  have non : (feasible n).Nonempty := by
    refine ⟨stats {1},Finset.mem_filter.mpr ⟨(inv n).2 _ ?_,?_⟩⟩
    · simp [ground]; omega
    · simp [stats]; omega
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image (feasible n) (value n) non
  constructor
  · exact ⟨_,Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hmax⟩,rfl⟩⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨huf,hbest⟩ := Finset.mem_filter.mp hu
    obtain ⟨hut,hu0,hun⟩ := Finset.mem_filter.mp huf
    obtain ⟨hs,he⟩ := (inv n).1 u hut
    have hc : (recover n u).card = u.1 := congrArg Prod.fst he
    refine ⟨hs,Finset.card_pos.mp (hc ▸ hu0),Finset.card_pos.mp ?_,?_⟩
    · rw [Finset.card_sdiff_of_subset hs,cardG,hc]; omega
    · intro a ha ha₁ ha₂
      have hcard := Finset.card_pos.mpr ha₂
      rw [Finset.card_sdiff_of_subset ha,cardG] at hcard
      have haf : stats a ∈ feasible n := Finset.mem_filter.mpr
        ⟨(inv n).2 _ ha,Finset.card_pos.mpr ha₁,show a.card < n by omega⟩
      rw [comp _ ha,comp _ hs,he]
      exact hbest (stats a) haf

end Proof_mo_484035

theorem OMA.solution : type_of% @OMA.S_mo_484035.main := Proof_mo_484035.main
