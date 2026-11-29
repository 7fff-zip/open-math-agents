import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60

/-! A maximum packing of disjoint three-term progressions leaves a remainder with no three-term progression. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1

open Erdos142 Filter Real

/-- The quantitative Roth estimate for the uncovered points. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 3 →
    2 * (A.card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (2 : ℝ)

/-- Bound the total size of a packing of triples whose union avoids a longer progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ M : Finset (Finset ℕ), (∀ T ∈ M, (T : Set ℕ).IsAPOfLength 3) →
        (M : Set (Finset ℕ)).PairwiseDisjoint id →
        M.biUnion id ⊆ Finset.Icc 1 N →
        (M.biUnion id : Set ℕ).IsAPOfLengthFree k →
        2 * ((M.biUnion id).card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

lemma pack_triples (A : Finset ℕ) :
    ∃ M : Finset (Finset ℕ), (∀ T ∈ M, (T : Set ℕ).IsAPOfLength 3) ∧
      (M : Set (Finset ℕ)).PairwiseDisjoint id ∧ M.biUnion id ⊆ A ∧
      ((A \ M.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let packs := A.powerset.powerset.filter fun (M : Finset (Finset ℕ)) =>
    (∀ T ∈ M, (T : Set ℕ).IsAPOfLength 3) ∧ (M : Set (Finset ℕ)).PairwiseDisjoint id
  have he : ∅ ∈ packs := by simp [packs]
  obtain ⟨M, hM, hmax⟩ := packs.exists_max_image Finset.card ⟨∅, he⟩
  obtain ⟨hsub, htriple, hdis⟩ := Finset.mem_filter.mp hM
  have hunion : M.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_powerset.mp (Finset.mem_powerset.mp hsub hT) hxT
  refine ⟨M, htriple, hdis, hunion, ?_⟩
  intro S hS hAP
  have hfin := (A \ M.biUnion id).finite_toSet.subset hS
  let T := hfin.toFinset
  have hcoe : (T : Set ℕ) = S := hfin.coe_toFinset
  have ht : T ⊆ A \ M.biUnion id := by
    intro x hx
    exact hS (hcoe ▸ (show x ∈ (T : Set ℕ) from hx))
  have hd (U) (hU : U ∈ M) : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro x hx hxU
    exact (Finset.mem_sdiff.mp (ht hx)).2 (Finset.mem_biUnion.mpr ⟨U, hU, hxU⟩)
  have hnew : T ∉ M := by
    intro hT
    have hEmpty : T = ∅ := disjoint_self.mp (hd T hT)
    have : S = ∅ := by rw [← hcoe, hEmpty]; simp
    exact Set.not_isAPOfLength_empty (by decide : 0 < (3 : ℕ∞)) (this ▸ hAP)
  have hins : insert T M ∈ packs := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset
      (Finset.mem_powerset.mpr (ht.trans Finset.sdiff_subset)) (Finset.mem_powerset.mp hsub)), ?_, ?_⟩
    · exact (Finset.forall_mem_insert T M _).mpr ⟨hcoe ▸ hAP, htriple⟩
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hnew]
      exact ⟨hdis, hd⟩
  have hle := hmax _ hins
  rw [Finset.card_insert_of_notMem hnew] at hle
  omega

lemma extremizer {k N : ℕ} (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = r k N := by
  let sizes : Set ℕ := {n | ∃ A : Finset ℕ, ∃ _ : A ⊆ Finset.Icc 1 N,
    ∃ _ : (A : Set ℕ).IsAPOfLengthFree k, A.card = n}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, rfl⟩
    intro S hS hAP
    have hEmpty : S = ∅ := Set.subset_empty_iff.mp (by simpa using hS)
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast hk) (hEmpty ▸ hAP)).elim
  have hbounded : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro m ⟨A, hA, _, rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A, hA, hf, hcard⟩ := Nat.sSup_mem hnonempty hbounded
  exact ⟨A, hA, hf, hcard⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60.H2 := by
  intro hRoth hPack k hk hmod
  by_cases hthree : k = 3
  · subst k
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hRoth] with N hN
    obtain ⟨A, hA, hf, hcard⟩ := extremizer (N := N) (by decide : 0 < 3)
    have h := hN A hA hf
    rw [← hcard, show (1 : ℝ) + 1 = 2 by norm_num]
    linarith [Nat.cast_nonneg (α := ℝ) A.card]
  obtain ⟨ε, hpos, hsmall, hbound⟩ := hPack k (by omega) hmod
  refine ⟨ε, hpos, ?_⟩
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hRoth, hbound, hlog.eventually (eventually_ge_atTop (1 : ℝ))]
    with N hR hP hlogN
  obtain ⟨A, hA, hf, hcard⟩ := extremizer (N := N) (show 0 < k by omega)
  obtain ⟨M, hT, hd, hU, hrem⟩ := pack_triples A
  have hcovered := hP M hT hd (hU.trans hA) (fun S hS => hf S (hS.trans hU))
  have hleft := hR _ (Finset.sdiff_subset.trans hA) hrem
  have hlogpos : 0 < log (N : ℝ) := zero_lt_one.trans_le hlogN
  have hexp := rpow_le_rpow_of_exponent_le hlogN (show 1 + ε ≤ 2 by linarith)
  have hbudget : (N : ℝ) / log (N : ℝ) ^ (2 : ℝ) ≤
      (N : ℝ) / log (N : ℝ) ^ (1 + ε) :=
    div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos hlogpos _) hexp
  have htotal : ((A \ M.biUnion id).card : ℝ) + ((M.biUnion id).card : ℝ) = r k N := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hU).trans hcard
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1
