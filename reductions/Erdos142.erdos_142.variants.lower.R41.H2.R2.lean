import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41

/-!
A maximal packing by proper additive grids leaves a grid-free remainder.
Counting the grids controls the covered points exactly, since each has k²
points. Halving the logarithmic gain absorbs this k-dependent factor while
retaining an exponent independent of k.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2

open Erdos142 Filter Real
open scoped Pointwise

/-- At any fixed inverse logarithmic density, an interval subset contains a
proper additive grid: the sums of two sets of size k have distinct representations.
One route is to find a proper Hilbert cube by successive intersections with
translates, then split its generators into two groups. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∀ p : ℝ, 0 < p → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ) / log (N : ℝ) ^ p < A.card →
      ∃ B C : Finset ℕ, B.card = k ∧ C.card = k ∧
        (B + C).card = k * k ∧ B + C ⊆ A

/-- The long-progression estimate restricted to disjoint packings of proper
additive grids. The two summand sets may vary from grid to grid. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 11 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).PairwiseDisjoint id →
      (∀ G ∈ F, ∃ B C : Finset ℕ, B.card = k ∧ C.card = k ∧
        G = B + C ∧ G.card = k * k) →
      F.biUnion id ⊆ Finset.Icc 1 N →
      ((F.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree k →
      (F.card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- Greedily remove disjoint members of a finite-set pattern until the
remainder avoids the pattern. -/
lemma pack (P : Finset ℕ → Prop) (hne : ∀ G, P G → G.Nonempty) (A : Finset ℕ) :
    ∃ (F : Finset (Finset ℕ)) (R : Finset ℕ),
      (F : Set (Finset ℕ)).PairwiseDisjoint id ∧ (∀ G ∈ F, P G) ∧
      F.biUnion id ∪ R = A ∧ ∀ G, P G → ¬ G ⊆ R := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ G, P G ∧ G ⊆ A
    · obtain ⟨G, hG, hGA⟩ := h
      obtain ⟨F, R, hd, hF, hcover, hR⟩ :=
        ih (A \ G) (Finset.sdiff_ssubset hGA (hne G hG))
      have hsub : F.biUnion id ⊆ A \ G :=
        hcover ▸ Finset.subset_union_left
      have hdisj (S : Finset ℕ) (hS : S ∈ F) : Disjoint G S := by
        apply Finset.disjoint_left.mpr
        intro x hx hxs
        exact (Finset.mem_sdiff.mp (hsub (Finset.mem_biUnion.mpr ⟨S, hS, hxs⟩))).2 hx
      refine ⟨insert G F, R, ?_, ?_, ?_, hR⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hd, fun S hS _ => hdisj S hS⟩
      · simpa only [Finset.forall_mem_insert] using And.intro hG hF
      · rw [Finset.biUnion_insert, Finset.union_assoc, hcover]
        exact Finset.union_sdiff_of_subset hGA
    · exact ⟨∅, A, by simp, by simp, by simp, fun G hG hGA => h ⟨G, hG, hGA⟩⟩

lemma extremizer (k N : ℕ) (hk : 11 ≤ k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = r k N := by
  let sizes := {m : ℕ | ∃ A : Finset ℕ, ∃ _ : A ⊆ Finset.Icc 1 N,
    ∃ _ : (A : Set ℕ).IsAPOfLengthFree k, A.card = m}
  have hz : 0 ∈ sizes := by
    refine ⟨∅, by simp, ?_, rfl⟩
    intro T hT hp
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)) hp).elim
  have hb : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨A, hA, -, rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A, hA, hf, hc⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨A, hA, hf, hc⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41.H2 := by
  intro extract packed
  obtain ⟨ε, hε, hpack⟩ := packed
  have hh : 0 < ε / 2 := by linarith
  refine ⟨ε / 2, hh, ?_⟩
  intro k hk
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgrow := (tendsto_rpow_atTop hh).comp hlog
  filter_upwards [extract k hk (1 + ε) (by linarith), hpack k hk,
    hlog.eventually (eventually_gt_atTop (0 : ℝ)),
    hgrow.eventually (eventually_ge_atTop ((k : ℝ) * k + 1))] with N hx hp hl hg
  obtain ⟨A, hA, hfree, hcard⟩ := extremizer k N hk
  let P := fun G : Finset ℕ => ∃ B C : Finset ℕ, B.card = k ∧ C.card = k ∧
    G = B + C ∧ G.card = k * k
  have hne : ∀ G, P G → G.Nonempty := by
    rintro G ⟨B, C, -, -, -, hc⟩
    exact Finset.card_pos.mp (hc ▸ Nat.mul_pos (by omega) (by omega))
  obtain ⟨F, R, hd, hF, hcover, hR⟩ := pack P hne A
  have hU : F.biUnion id ⊆ A := hcover ▸ Finset.subset_union_left
  have hRA : R ⊆ A := hcover ▸ Finset.subset_union_right
  have hFc := hp F hd hF (hU.trans hA) (fun T hT => hfree T (hT.trans hU))
  have hsize (G) (hG : G ∈ F) : G.card = k * k := by
    obtain ⟨B, C, -, -, -, hc⟩ := hF G hG
    exact hc
  have hcount : (F.biUnion id).card = F.card * (k * k) := by
    rw [Finset.card_biUnion hd]
    calc
      ∑ G ∈ F, (id G).card = ∑ _G ∈ F, k * k :=
        Finset.sum_congr rfl hsize
      _ = _ := by simp
  have hUc : ((F.biUnion id).card : ℝ) ≤
      ((N : ℝ) / log (N : ℝ) ^ (1 + ε)) * ((k : ℝ) * k) := by
    rw [hcount]
    push_cast
    exact mul_le_mul_of_nonneg_right hFc (by positivity)
  have hRc : (R.card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε) := by
    by_contra! hlarge
    obtain ⟨B, C, hB, hC, hBC, hsub⟩ := hx R (hRA.trans hA) hlarge
    exact hR (B + C) ⟨B, C, hB, hC, rfl, hBC⟩ hsub
  have hc : (r k N : ℝ) ≤ ((F.biUnion id).card : ℝ) + R.card := by
    exact_mod_cast (hcard ▸ hcover ▸ Finset.card_union_le (F.biUnion id) R :
      r k N ≤ (F.biUnion id).card + R.card)
  have hlpos : 0 < log (N : ℝ) := hl
  have hg' : (k : ℝ) * k + 1 ≤ log (N : ℝ) ^ (ε / 2) := hg
  have hpow : log (N : ℝ) ^ (1 + ε) =
      log (N : ℝ) ^ (1 + ε / 2) * log (N : ℝ) ^ (ε / 2) := by
    rw [← rpow_add hlpos]
    congr 1
    ring
  have hbound : (r k N : ℝ) ≤ ((k : ℝ) * k + 1) * ((N : ℝ) / log (N : ℝ) ^ (1 + ε)) := by
    linarith only [hc, hUc, hRc]
  apply hbound.trans
  rw [hpow, ← div_div, ← mul_div_assoc]
  apply (div_le_iff₀ (rpow_pos_of_pos hlpos _)).mpr
  have hnonneg : 0 ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε / 2) := by positivity
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hg' hnonneg

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2
