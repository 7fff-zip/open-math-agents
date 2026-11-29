import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3

/-!
# Private anchor secants in the four-point line problem

Remove lines meeting an anchor and thin the point set. Each remaining point has two
anchor secants that meet the thinned set only at that point. The factor for retaining
four-point lines under thinning is 4096.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R2

open EuclideanGeometry Finset
open scoped Classical BigOperators

/-- A four-point set survives when its four vertices are kept and their
at most eight outgoing neighbours are excluded. -/
def H1 : Prop :=
  ∀ {α ι : Type} [DecidableEq α] (W : Finset α) (A : Finset ι)
    (E : ι → Finset α) (N : α → Finset α),
    (∀ i ∈ A, E i ⊆ W ∧ (E i).card = 4) →
    (∀ x ∈ W, N x ⊆ W ∧ (N x).card ≤ 2) →
    (∀ i ∈ A, ∀ x ∈ E i, Disjoint (E i) (N x)) →
    ∃ X ⊆ W, (∀ x ∈ X, Disjoint (N x) X) ∧
      A.card ≤ 4096 * (A.filter (fun i => E i ⊆ X)).card

/-- The remaining incidence estimate concerns four-point lines avoiding the anchors.
Each selected point is the only selected point on each of two distinct anchor secants. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ X B : Finset ℝ²,
    X.card ≤ n → B.card ^ 2 ≤ K * n → Disjoint X B →
    NonCollinearFor 5 ((X ∪ B : Finset ℝ²) : Set ℝ²) →
    (∀ x ∈ X, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      X.filter (fun y => y ∈ line[ℝ, a, b]) = {x} ∧
      X.filter (fun y => y ∈ line[ℝ, c, d]) = {x}) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (X : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L) →
      (A.card : ℝ) < δ * (n : ℝ) ^ 2

/-- Select the two anchor secants at each point, and collect the other points of
`V` on those secants. A four-point line through the chosen point contains none
of these other points. -/
theorem secant_neighbours (V B : Finset ℝ²)
    (hcap : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter fun p => p ∈ line[ℝ, a, b]).card ≤ 2)
    (hsec : ∀ x ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ x ∈ line[ℝ, a, b] ∧ x ∈ line[ℝ, c, d]) :
    ∃ (w : ℝ² → Finset (AffineSubspace ℝ ℝ²)) (N : ℝ² → Finset ℝ²),
      (∀ x ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ x ∈ line[ℝ, a, b] ∧ x ∈ line[ℝ, c, d] ∧
        w x = {line[ℝ, a, b], line[ℝ, c, d]}) ∧
      (∀ x, N x ⊆ V) ∧ (∀ x ∈ V, (N x).card ≤ 2) ∧
      (∀ L ∈ linesWithPointsFor 4 (V : Set ℝ²), ∀ x ∈ V, x ∈ L →
        Disjoint (V.filter fun y => y ∈ L) (N x)) ∧
      (∀ X ⊆ V, ∀ x ∈ X, Disjoint (N x) X →
        ∀ M ∈ w x, ∀ y ∈ X, y ∈ M → y = x) := by
  classical
  have localSec (x : V) := hsec x x.property
  choose a ha b hb c hc d hd hab hac had hbc hbd hcd hne hleft hright using localSec
  let w (x : ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
    if hx : x ∈ V then
      {line[ℝ, a ⟨x,hx⟩, b ⟨x,hx⟩], line[ℝ, c ⟨x,hx⟩, d ⟨x,hx⟩]}
    else ∅
  let N (x : ℝ²) := (w x).biUnion fun M => (V.filter fun y => y ∈ M).erase x
  have wcard (x : ℝ²) (hx : x ∈ V) : (w x).card = 2 := by
    simp [w, hx, hne ⟨x,hx⟩]
  have spans (x : ℝ²) (hx : x ∈ V) (M : AffineSubspace ℝ ℝ²) (hM : M ∈ w x) :
      x ∈ M ∧ ∃ s ∈ B, ∃ t ∈ B, s ≠ t ∧ M = line[ℝ, s, t] := by
    let u : V := ⟨x,hx⟩
    simp only [w, dif_pos hx, mem_insert, mem_singleton] at hM
    rcases hM with rfl | rfl
    · exact ⟨hleft u, a u, ha u, b u, hb u, hab u, rfl⟩
    · exact ⟨hright u, c u, hc u, d u, hd u, hcd u, rfl⟩
  have memN (x y : ℝ²) : y ∈ N x ↔ ∃ M ∈ w x, y ≠ x ∧ y ∈ V ∧ y ∈ M := by
    simp only [N, mem_biUnion, mem_erase, mem_filter]
  refine ⟨w, N, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    let u : V := ⟨x,hx⟩
    exact ⟨a u, ha u, b u, hb u, c u, hc u, d u, hd u, hab u, hac u, had u,
      hbc u, hbd u, hcd u, hne u, hleft u, hright u, by simp [w, hx, u]⟩
  · intro x y hy
    obtain ⟨_, _, _, hyV, _⟩ := (memN x y).mp hy
    exact hyV
  · intro x hx
    have hcount := card_biUnion_le_card_mul (w x)
      (fun M => (V.filter fun y => y ∈ M).erase x) 1 (by
        intro M hM
        obtain ⟨hxM, s, hs, t, ht, hst, rfl⟩ := spans x hx M hM
        rw [card_erase_of_mem (mem_filter.mpr ⟨hx, hxM⟩)]
        change (V.filter (fun p => p ∈ line[ℝ, s, t])).card - 1 ≤ 1
        have hbound := hcap s hs t ht hst
        omega)
    simpa [N, wcard x hx] using hcount
  · intro L hL x hx hxL
    apply disjoint_left.mpr
    intro y hyL hyN
    obtain ⟨M, hM, hyx, _, hyM⟩ := (memN x y).mp hyN
    obtain ⟨hxM, s, hs, t, ht, hst, rfl⟩ := spans x hx M hM
    have hxyL : line[ℝ, x, y] = L := by
      obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := hL
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL (mem_filter.mp hyL).2 hyx.symm
    have hxyM := affineSpan_pair_eq_of_mem_of_mem_of_ne hxM hyM hyx.symm
    have hLM : L = line[ℝ, s, t] := hxyL.symm.trans hxyM
    have hfour : (V.filter (fun y => y ∈ L)).card = 4 := by
      have hset : (↑(V.filter (fun y => y ∈ L)) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
        ext y
        simp [and_comm]
      rw [← Set.ncard_coe_finset, hset]
      exact hL.2
    have hbound := hcap s hs t ht hst
    rw [← hLM, hfour] at hbound
    omega
  · intro X hXV x _ hd M hM y hyX hyM
    by_contra hyx
    exact disjoint_left.mp hd ((memN x y).mpr ⟨M, hM, hyx, hXV hyX, hyM⟩) hyX


-- The following restriction lemmas are adapted from Erdos101.erdos_101.R3.H2.R4.
lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma line_mem_four_of_subset {S U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hUS : U ⊆ S) (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ U) :
    L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  have hfilt_eq : U.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hpU, hpL⟩ => ⟨hUS hpU, hpL⟩, fun h => ⟨hsub (Finset.mem_filter.mpr h), h.2⟩⟩
  have hcard4 : (U.filter (fun p => p ∈ L)).card = 4 := by
    rw [hfilt_eq]
    exact four_points hL
  have htwo : 1 < (U.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp htwo
  have hpU := Finset.mem_filter.mp hp
  have hqU := Finset.mem_filter.mp hq
  refine ⟨⟨p, hpU.1, q, hqU.1, hpq, line_through hL hpU.2 hqU.2 hpq⟩, ?_⟩
  have he : (L : Set ℝ²) ∩ (U : Set ℝ²) = ((U.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [he, Set.ncard_coe_finset]
  exact hcard4

lemma small_anchor_term (K : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n b : ℕ, N ≤ n → b ^ 2 ≤ K * n →
      (b : ℝ) * n ≤ (η / 2) * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((K : ℝ) / (η / 2) ^ 2)
  refine ⟨N, ?_⟩
  intro n b hn hb
  have hscale : (K : ℝ) ≤ n * (η / 2) ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos (half_pos hη))).mp (hN.trans (Nat.cast_le.mpr hn))
  have hsquare : (b : ℝ) ^ 2 ≤ ((η / 2) * n) ^ 2 := calc
    _ ≤ (K : ℝ) * n := by exact_mod_cast hb
    _ ≤ (n * (η / 2) ^ 2) * n := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg n)
    _ = _ := by ring
  have hb' := (sq_le_sq₀ (Nat.cast_nonneg b) (mul_nonneg (half_pos hη).le (Nat.cast_nonneg n))).mp hsquare
  calc
    (b : ℝ) * n ≤ (η / 2 * n) * n := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg n)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3.H3 := by
  classical
  intro hthin hgrid htouch _ K η hη
  obtain ⟨N₁, hN₁⟩ := hgrid K (η / 8192) (by positivity)
  obtain ⟨N₂, hN₂⟩ := small_anchor_term K η hη
  refine ⟨max N₁ N₂, ?_⟩
  intro V B hn hdis hnon hB hcap hsec V0 V1 V2 V3 _ _ _ _ _ _ A hden hA _ _ _ _
  have hrich (L) (hL : L ∈ A) := (hA L hL).1
  let bad := A.filter (fun L => ∃ b ∈ B, b ∈ L)
  let away := A.filter (fun L => ¬ ∃ b ∈ B, b ∈ L)
  have hpart : bad.card + away.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun L => ∃ b ∈ B, b ∈ L)
  have htouch' : (bad.card : ℝ) ≤ (B.card : ℝ) * (V.card : ℝ) := by
    exact_mod_cast htouch V B A hrich
  have hbad := htouch'.trans (hN₂ V.card B.card ((le_max_right _ _).trans hn) hB)
  obtain ⟨w, N, hw, hNsub, hNcard, havoid, hisolate⟩ := secant_neighbours V B hcap hsec
  let E (L : AffineSubspace ℝ ℝ²) := V.filter (fun x => x ∈ L)
  have hE (L) (hL : L ∈ away) : E L ⊆ V ∧ (E L).card = 4 :=
    ⟨Finset.filter_subset _ _, four_points (hrich L (Finset.mem_filter.mp hL).1)⟩
  obtain ⟨X, hXV, hXisol, hkeep⟩ := hthin V away E N hE
    (fun x hx => ⟨hNsub x, hNcard x hx⟩) (by
      intro L hL x hx
      exact havoid L (hrich L (Finset.mem_filter.mp hL).1) x
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  have hprivate (x) (hx : x ∈ X) : ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      X.filter (fun y => y ∈ line[ℝ, a, b]) = {x} ∧
      X.filter (fun y => y ∈ line[ℝ, c, d]) = {x} := by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
      hne, hx₁, hx₂, hwx⟩ := hw x (hXV hx)
    have single (M : AffineSubspace ℝ ℝ²) (hM : M ∈ w x) (hxM : x ∈ M) :
        X.filter (fun y => y ∈ M) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hy, hyM⟩ => hisolate X hXV x hx (hXisol x hx) M hM y hy hyM,
        fun h => by
          subst y
          exact ⟨hx, hxM⟩⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hne,
      single _ (by simp [hwx]) hx₁, single _ (by simp [hwx]) hx₂⟩
  let kept := away.filter (fun L => E L ⊆ X)
  have hkept (L) (hL : L ∈ kept) :
      L ∈ linesWithPointsFor 4 (X : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L := by
    obtain ⟨haway, hsub⟩ := Finset.mem_filter.mp hL
    obtain ⟨hLA, hnob⟩ := Finset.mem_filter.mp haway
    exact ⟨line_mem_four_of_subset hXV (hrich L hLA) hsub,
      fun b hb hbL => hnob ⟨b, hb, hbL⟩⟩
  have hnonX : NonCollinearFor 5 ((X ∪ B : Finset ℝ²) : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr (Finset.union_subset_union_left hXV)) hnon
  have hbound := hN₁ V.card ((le_max_left _ _).trans hn) X B (Finset.card_le_card hXV)
    hB (hdis.mono_left hXV) hnonX hprivate kept hkept
  have hcount : (away.card : ℝ) ≤ 4096 * (kept.card : ℝ) := by exact_mod_cast hkeep
  have hpart' : (bad.card : ℝ) + (away.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hpart
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R2
