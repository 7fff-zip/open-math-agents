import OMAStatements.S_mo_145182

-- Forward: choose a i with a i * x i outside U whenever x i is nonzero; summability puts a i * x i in U for
-- cofinitely many i, so x i = 0 cofinitely often. Converse: finite support gives summability.
open OMA.S_mo_145182 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_145182.main := fun ⟨U, hU, d⟩ _ x =>
  ⟨fun hs => by
    have : ∀ i, ∃ a, a * x i ∈ U → x i = 0 := fun i => by by_contra! h; exact (h 0).2 (d _ fun a => (h a).1)
    choose a ha using this
    have : ∀ᶠ i in cofinite, a i * x i ∈ U := (hs a).tendsto_cofinite_zero hU
    exact this.mono ha,
   fun h a => summable_of_hasFiniteSupport (h.subset fun i hi hx => hi (by simp [hx]))⟩
