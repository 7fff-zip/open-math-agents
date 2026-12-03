import OMAReductions.R_mo_440308_R1

-- Step mo-440308.R1.H2: hypothesis H2 of reduction mo-440308.R1
-- Credit: @7fff-zip
-- H2 := ∀ (X : Type) [TopologicalSpace X] [T1Space X] (f : X → ℝ), {z | IsLocalMax f z}.Finite → ∀ y, IsLocalMax f y → ∀ᶠ z in 𝓝[≠] y, f z < f y
-- In a T1 space, if a real function has only finitely many local maxima, every local maximum is strict.
-- Proof: the other local maxima form a finite, hence closed, set avoiding y, so some open U around y
-- (inside the local-max neighbourhood) misses them; a point z of U other than y with f z >= f y would
-- itself be a local maximum (f <= f y <= f z on U), a contradiction.

open Filter Set Topology

theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  intro X _ _ f hfin y hy
  have hclosed : IsClosed ({z | IsLocalMax f z} \ {y}) :=
    (hfin.subset fun _ hz => hz.1).isClosed
  have hnot : y ∉ {z | IsLocalMax f z} \ {y} := fun h => h.2 rfl
  have hV : ({z | IsLocalMax f z} \ {y})ᶜ ∈ 𝓝 y := hclosed.isOpen_compl.mem_nhds hnot
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_nhds_iff.mp (show {z | f z ≤ f y} ∈ 𝓝 y from hy)
  have hW : U ∩ ({z | IsLocalMax f z} \ {y})ᶜ ∈ 𝓝 y :=
    Filter.inter_mem (hUopen.mem_nhds hyU) hV
  filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with z hz hzy
  rcases hz with ⟨hzU, hzS⟩
  by_contra hlt
  have hge : f y ≤ f z := not_lt.mp hlt
  have hmax : IsLocalMax f z := by
    filter_upwards [hUopen.mem_nhds hzU] with w hw
    exact (hUsub hw).trans hge
  exact hzS ⟨hmax, hzy⟩
