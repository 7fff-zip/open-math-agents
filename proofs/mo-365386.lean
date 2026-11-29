import OMAStatements.S_mo_365386

namespace OMA.P_mo_365386

abbrev R := TrivSqZeroExt ℚ (ℕ → ℚ)

def K (T : Set ℕ) : Ideal R where
  carrier := {x | x.fst = 0 ∧ ∀ n ∉ T, x.snd n = 0}
  add_mem' := by
    intro a b ha hb
    refine ⟨by simp [ha.1, hb.1], fun n hn => by simp [ha.2 n hn, hb.2 n hn]⟩
  zero_mem' := ⟨rfl, fun n _ => rfl⟩
  smul_mem' := by
    intro c x hx
    refine ⟨by simp [hx.1], fun n hn => ?_⟩
    simp [TrivSqZeroExt.snd_mul, hx.1, hx.2 n hn]

lemma mem_K {T : Set ℕ} {x : R} : x ∈ K T ↔ x.fst = 0 ∧ ∀ n ∉ T, x.snd n = 0 := Iff.rfl

lemma K_mono {S T : Set ℕ} (h : S ⊆ T) : K S ≤ K T :=
  fun _ hx => ⟨hx.1, fun n hn => hx.2 n (fun h' => hn (h h'))⟩

lemma K_ne_bot (i : ℕ) : K {i} ≠ ⊥ := by
  intro h
  have hm : (TrivSqZeroExt.inr (Pi.single i 1) : R) ∈ K {i} := by
    refine ⟨rfl, fun n hn => ?_⟩
    simp only [TrivSqZeroExt.snd_inr]
    exact Pi.single_eq_of_ne hn _
  rw [h, Ideal.mem_bot] at hm
  have := congrArg (fun x : R => x.snd i) hm
  simp at this

lemma hyp : ∀ k : ℕ, ∃ J : Fin k → Ideal R, (∀ i, J i ≠ ⊥) ∧ iSupIndep J := by
  intro k
  refine ⟨fun i => K {(i : ℕ)}, fun i => K_ne_bot _, ?_⟩
  rw [iSupIndep_def]
  intro i
  have hle : (⨆ (j : Fin k) (_ : j ≠ i), K {(j : ℕ)}) ≤ K {(i : ℕ)}ᶜ := by
    refine iSup₂_le fun j hj => K_mono ?_
    intro n hn
    simp only [Set.mem_singleton_iff] at hn
    subst hn
    simpa using fun h => hj (Fin.ext h)
  refine Disjoint.mono_right hle ?_
  rw [Submodule.disjoint_def]
  intro x hx hx'
  ext n
  · exact hx.1
  · by_cases hn : n = i
    · subst hn
      exact hx'.2 _ (by simp)
    · exact hx.2 n hn

lemma unit_or_nil (x : R) : IsUnit x ∨ IsNilpotent x := by
  by_cases h : x.fst = 0
  · right
    refine ⟨2, ?_⟩
    rw [pow_two]
    ext
    · simp [h]
    · simp [TrivSqZeroExt.snd_mul, h]
  · left
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (Ne.isUnit h)

lemma unit_or_nil_quot (I : Ideal R) (y : R ⧸ I) : IsUnit y ∨ IsNilpotent y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rcases unit_or_nil x with h | h
  · exact Or.inl (h.map _)
  · exact Or.inr (h.map (Ideal.Quotient.mk I))

lemma unit_or_nil_loc (I : Ideal R) (r : R) (z : Localization.Away (Ideal.Quotient.mk I r)) :
    IsUnit z ∨ IsNilpotent z := by
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (Ideal.Quotient.mk I r)) z
  dsimp only
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  have hs : IsUnit (IsLocalization.mk' (Localization.Away (Ideal.Quotient.mk I r))
      (1 : R ⧸ I) s) := by
    have key := IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk I r))
      (1 : R ⧸ I) s
    rw [map_one] at key
    exact IsUnit.of_mul_eq_one _ key
  rcases unit_or_nil_quot I y with h | h
  · exact Or.inl ((h.map _).mul hs)
  · exact Or.inr ((Commute.all _ _).isNilpotent_mul_right
      (h.map (algebraMap (R ⧸ I) (Localization.Away (Ideal.Quotient.mk I r)))))

end OMA.P_mo_365386

open OMA.P_mo_365386 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365386.main) := by
  intro h
  obtain ⟨I, r, _, hinf⟩ := h R hyp
  apply hinf
  refine (Set.toFinite ({0, 1} : Set (Localization.Away (Ideal.Quotient.mk I r)))).subset ?_
  intro e he
  rcases unit_or_nil_loc I r e with hu | hn
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp he)
  · exact Or.inl (he.eq_zero_of_isNilpotent hn)
