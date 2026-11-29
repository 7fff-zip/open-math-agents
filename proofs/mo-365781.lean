import OMAStatements.S_mo_365781

-- Forward: a discrete t has nhdsWithin t p = pure p, and a basic open basis set inside it gives the exception witness,
-- so t is contained in exceptions t. Converse: a witness f makes basicOpen f isolate p in exceptions s.
open PrimeSpectrum Filter

theorem OMA.solution : type_of% @OMA.S_mo_365781.main := fun _ _ =>
  ⟨fun h t ht => not_not.1 fun hi => hi ((h t hi).subset fun p hp =>
    let ⟨_, ⟨⟨f, rfl⟩, hf⟩, hs⟩ := ((isTopologicalBasis_basic_opens.nhds_hasBasis.inf_principal t).1 _).1 (le_pure_iff.1 (ht.nhdsWithin p hp).le)
    ⟨hp, f, hf, fun _ hq e => not_not.1 (e ∘ (hs ⟨·, hq⟩))⟩),
   fun h _ _ => h _ (.of_nhdsWithin fun _ ⟨_, _, hf, g⟩ => le_pure_iff.2 (mem_nhdsWithin.2 ⟨_, isOpen_basicOpen, hf, fun q ⟨hq, e⟩ => not_not.1 (hq ∘ g q e.1)⟩))⟩
