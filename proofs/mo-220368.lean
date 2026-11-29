import OMAStatements.S_mo_220368
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_220368.main := by
  intro Ω m f S T hS hT hmono hlim
  have hle n : S n ≤ T := fun ω => by rw [hlim]; exact le_iSup (S · ω) n
  refine le_antisymm (iSup_le fun n => (hS n).measurableSpace_mono hT (hle n)) fun A hA => ?_
  have hG n : (hS n).measurableSpace ≤ ⨆ n, (hS n).measurableSpace := le_iSup (hS · |>.measurableSpace) n
  have hs (k : ℕ) (x : WithTop ℕ) : (k : WithTop ℕ) < x ↔ ((k + 1 : ℕ) : WithTop ℕ) ≤ x := by
    cases x <;> simp <;> norm_cast <;> omega
  have ht k : {ω | (k : WithTop ℕ) < T ω} = ⋃ n, {ω | (k : WithTop ℕ) < S n ω} := by
    ext; simp [hlim, lt_iSup_iff]
  have hE : MeasurableSet[⨆ n, (hS n).measurableSpace] {ω | T ω = ⊤} := by
    convert MeasurableSet.iInter fun k : ℕ => (ht k ▸ MeasurableSet.iUnion fun n => hG n _ ((hS n).measurableSet_gt' k) : MeasurableSet[⨆ n, (hS n).measurableSpace] _) using 1
    ext ω; simp [WithTop.eq_top_iff_forall_gt]
  have hloc k B (hB : MeasurableSet[f k] B) :
      MeasurableSet[⨆ n, (hS n).measurableSpace] (B ∩ {ω | (k : WithTop ℕ) < T ω}) := by
    rw [ht k, inter_iUnion]
    refine MeasurableSet.iUnion fun n => hG n _ ?_
    have := (isStoppingTime_const f (k+1)).measurableSet_inter_le (hS n) B (by rw [IsStoppingTime.measurableSpace_const]; exact f.mono k.le_succ _ hB)
    convert ((isStoppingTime_const f (k+1)).min (hS n)).measurableSpace_mono (hS n) (fun ω => min_le_right _ _) _ this using 2
    ext ω; exact hs k _
  let tr : MeasurableSpace Ω := ⟨fun s => MeasurableSet[⨆ n, (hS n).measurableSpace] (s ∩ {ω | T ω = ⊤}), by simp, fun s hs => by
    convert hE.diff hs using 1; ext; simp; tauto, fun s hs => by
    rw [iUnion_inter]; exact MeasurableSet.iUnion hs⟩
  have hEg : ⨆ k, f k ≤ tr := iSup_le fun k B hB => by
    show MeasurableSet[⨆ n, (hS n).measurableSpace] (B ∩ {ω | T ω = ⊤})
    convert (hloc k B hB).inter hE using 1
    ext ω; simp +contextual
  have hp n : MeasurableSet[⨆ n, (hS n).measurableSpace] (A ∩ {ω | T ω ≤ S n ω}) :=
    hG n _ ((hT.min (hS n)).measurableSpace_mono (hS n) (fun ω => min_le_right _ _) _ (hT.measurableSet_inter_le (hS n) A hA))
  have hd : A = (⋃ n, A ∩ {ω | T ω ≤ S n ω}) ∪ (A ∩ {ω | T ω = ⊤}) := by
   ext ω
   simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
   refine ⟨fun h => ?_, by rintro (⟨n, h, _⟩ | ⟨h, _⟩) <;> exact h⟩
   by_cases h' : T ω = ⊤
   · exact Or.inr ⟨h, h'⟩
   · obtain ⟨t, htv⟩ := WithTop.ne_top_iff_exists.mp h'
     refine Or.inl ?_
     rcases t with _ | s
     · exact ⟨0, h, by rw [← htv]; simp⟩
     · obtain ⟨n, hn⟩ := mem_iUnion.1 (ht s ▸ (by rw [mem_ofPred_eq, ← htv]; exact Nat.cast_lt.2 s.lt_succ_self : ω ∈ {ω | (s : WithTop ℕ) < T ω}))
       exact ⟨n, h, by rw [← htv]; exact (hs s _).1 hn⟩
  rw [hd]
  exact (MeasurableSet.iUnion hp).union (hEg _ ((hT.measurableSet A).mp hA).1)
