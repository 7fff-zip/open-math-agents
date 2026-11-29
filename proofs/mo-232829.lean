import OMAStatements.S_mo_232829

open OMA.S_mo_232829

theorem OMA.solution : type_of% @OMA.S_mo_232829.main := by
  intro A R _ _ _ _ _ G _ hinj hzero hgen M _ _ _ H _ hgraded I n
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  induction n with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ n ih =>
    obtain ⟨xs, hlen, hreg⟩ := ih
    let Q := M ⧸ (Ideal.span {r : R | r ∈ xs}) • (⊤ : Submodule R M)
    let bad := {P : Ideal R | P ∈ associatedPrimes R Q ∧ ¬ I.toIdeal ≤ P}
    have hfin : bad.Finite := (associatedPrimes.finite R Q).subset (fun _ h => h.1)
    have havoid : ¬ (I.toIdeal : Set R) ⊆ ⋃ P ∈ bad, (P : Set R) := by
      intro h
      obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime_finite hfin (f := id) ⊥ ⊥
        (fun p hp _ _ => hp.1.isPrime)).mp h
      exact hP.2 hle
    obtain ⟨x, hx, hnot⟩ := Set.not_subset.mp havoid
    refine ⟨x :: xs, by simp [hlen], hreg, hx, ?_⟩
    intro P hP hI hxP
    exact hnot (Set.mem_iUnion₂.mpr ⟨P, ⟨hP, hI⟩, hxP⟩)
