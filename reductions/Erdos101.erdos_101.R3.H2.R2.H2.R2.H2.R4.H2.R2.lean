import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4
import Mathlib

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R4.H2.R2
-- Credit: @Dolcruz

/-!
# General-position linear coordinate change for Melchior-augmented intersection systems

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4.H2` by placing the finite point
configuration `T : Finset ℝ²` into strict axis-general position (no vertical or horizontal
lines spanned by `T`):

1. `H1`: Any finite point set `T : Finset ℝ²` admits a linear equivalence `e : ℝ² ≃ₗ[ℝ] ℝ²`
   such that both coordinates `(e p) 0` and `(e p) 1` are strictly injective on `T`.
2. `H2`: The Melchior-augmented intersection-system contradiction step equipped with the
   general-position premise `∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1`.

Because every hypothesis of the parent step (`NonCollinearFor 5`, `linesWithPointsFor 4`,
`linesWithPointsFor 2`, `B ⊆ T`, `T \ B`, spanned lines `line[ℝ, a, b]`, and line-intersection
closures) is invariant under linear equivalences, `main` transports `(T, B)` along `e` and
derives `False` from `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R2

open EuclideanGeometry
open scoped Classical

private lemma nonCollinearFor_image_linearEquiv {n : ℕ} {S : Set ℝ²}
    (e : ℝ² ≃ₗ[ℝ] ℝ²) (hS : NonCollinearFor n S) :
    NonCollinearFor n (e '' S) := by
  intro A hA hFin hCard hCol
  have hpre_sub : e.symm '' A ⊆ S := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hA hy
    simpa using hz
  have hpre_fin : (e.symm '' A).Finite := hFin.image _
  have hpre_card : (e.symm '' A).ncard = n := by
    rw [Set.ncard_image_of_injective _ e.symm.injective, hCard]
  have hpre_col : Collinear ℝ (e.symm '' A) := by
    obtain ⟨p0, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hCol
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨e.symm p0, e.symm v, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨r, rfl⟩ := hp q hq
    exact ⟨r, by simp [vadd_eq_add, map_add, map_smul]⟩
  exact hS (e.symm '' A) hpre_sub hpre_fin hpre_card hpre_col

private lemma map_line_eq (e : ℝ² ≃ₗ[ℝ] ℝ²) (p q : ℝ²) :
    (line[ℝ, p, q]).map e.toLinearMap.toAffineMap = line[ℝ, e p, e q] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

private lemma mem_line_map_iff (e : ℝ² ≃ₗ[ℝ] ℝ²) (p a b : ℝ²) :
    e p ∈ line[ℝ, e a, e b] ↔ p ∈ line[ℝ, a, b] := by
  rw [← map_line_eq e a b]
  constructor
  · rintro ⟨x, hx, hxe⟩
    rwa [← e.injective hxe]
  · intro hp
    exact ⟨p, hp, rfl⟩

private lemma linesWithPointsFor_map_linearEquiv {k : ℕ} {S : Set ℝ²}
    (e : ℝ² ≃ₗ[ℝ] ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) :
    L.map e.toLinearMap.toAffineMap ∈ linesWithPointsFor k (e '' S) := by
  rcases hL with ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
  refine ⟨⟨e p, ⟨p, hp, rfl⟩, e q, ⟨q, hq, rfl⟩, fun h => hpq (e.injective h), ?_⟩, ?_⟩
  · exact (map_line_eq e p q).symm
  · have hinter :
        ((↑((affineSpan ℝ {p, q}).map e.toLinearMap.toAffineMap) : Set ℝ²) ∩ e '' S) =
          e '' ((↑(affineSpan ℝ {p, q}) : Set ℝ²) ∩ S) := by
      ext y
      constructor
      · rintro ⟨⟨x, hxL, rfl⟩, ⟨z, hzS, hze⟩⟩
        have hxz : x = z := e.injective hze.symm
        subst hxz
        exact ⟨x, ⟨hxL, hzS⟩, rfl⟩
      · rintro ⟨x, ⟨hxL, hxS⟩, rfl⟩
        exact ⟨⟨x, hxL, rfl⟩, ⟨x, hxS, rfl⟩⟩
    rw [hinter, Set.ncard_image_of_injective _ e.injective]
    exact hcard

private lemma map_affineSubspace_injective (e : ℝ² ≃ₗ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toLinearMap.toAffineMap) := by
  intro L1 L2 h
  dsimp only at h
  ext x
  have hx : e x ∈ L1.map e.toLinearMap.toAffineMap ↔ e x ∈ L2.map e.toLinearMap.toAffineMap := by
    rw [h]
  constructor
  · intro hx1
    obtain ⟨y, hy2, hy⟩ := hx.mp ⟨x, hx1, rfl⟩
    rwa [← e.injective hy]
  · intro hx2
    obtain ⟨y, hy1, hy⟩ := hx.mpr ⟨x, hx2, rfl⟩
    rwa [← e.injective hy]

private lemma linesWithPointsFor_image_ncard {k : ℕ} {S : Set ℝ²} (e : ℝ² ≃ₗ[ℝ] ℝ²) :
    (linesWithPointsFor k (e '' S)).ncard = (linesWithPointsFor k S).ncard := by
  have heq : linesWithPointsFor k (e '' S) =
      (fun L : AffineSubspace ℝ ℝ² => L.map e.toLinearMap.toAffineMap) '' linesWithPointsFor k S := by
    ext M
    constructor
    · intro hM
      have hpre := linesWithPointsFor_map_linearEquiv e.symm hM
      have hS_eq : e.symm '' (e '' S) = S := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
          have : y = x := by simpa using hxy
          rwa [← this]
        · intro hx
          exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      rw [hS_eq] at hpre
      refine ⟨M.map e.symm.toLinearMap.toAffineMap, hpre, ?_⟩
      ext y
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    · rintro ⟨L, hL, rfl⟩
      exact linesWithPointsFor_map_linearEquiv e hL
  rw [heq, Set.ncard_image_of_injective _ (map_affineSubspace_injective e)]

/-- Every finite point set `T : Finset ℝ²` admits a linear equivalence `e : ℝ² ≃ₗ[ℝ] ℝ²`
making both coordinates strictly injective on `T`. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², ∃ e : ℝ² ≃ₗ[ℝ] ℝ²,
    ∀ p ∈ T, ∀ q ∈ T, p ≠ q → (e p) 0 ≠ (e q) 0 ∧ (e p) 1 ≠ (e q) 1

/-- The Melchior-augmented intersection-system step with `T` in strict axis-general position
(`∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1`). -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4.H2 := by
  intro h1 h2 s C hs
  obtain ⟨N, hCore⟩ := h2 s C hs
  refine ⟨N, ?_⟩
  intro T B hN hcap hmel hBT hB2 hcover hG hlines4 U hUcard hUlines hUcap hUinter
  obtain ⟨e, he⟩ := h1 T
  let emb : ℝ² ↪ ℝ² := ⟨e, e.injective⟩
  let T' : Finset ℝ² := T.map emb
  let B' : Finset ℝ² := B.map emb
  have hT'card : T'.card = T.card := Finset.card_map emb
  have hB'card : B'.card = B.card := Finset.card_map emb
  have hT'coe : (T' : Set ℝ²) = e '' (T : Set ℝ²) := by ext y; simp [T', emb]
  have hU'_eq : T' \ B' = (T \ B).map emb := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_map, emb, Function.Embedding.coeFn_mk, T', B']
    constructor
    · rintro ⟨⟨x, hxT, rfl⟩, hnot⟩
      refine ⟨x, ⟨hxT, fun hxB => hnot ⟨x, hxB, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxT, hxB⟩, rfl⟩
      exact ⟨⟨x, hxT, rfl⟩, fun ⟨z, hzB, hze⟩ => hxB (e.injective hze ▸ hzB)⟩
  have hU'coe : ((T' \ B' : Finset ℝ²) : Set ℝ²) = e '' ((T \ B : Finset ℝ²) : Set ℝ²) := by
    rw [hU'_eq]
    ext y
    simp [emb]
  have hcap' : NonCollinearFor 5 (T' : Set ℝ²) := by
    rw [hT'coe]
    exact nonCollinearFor_image_linearEquiv e hcap
  have hgp' : ∀ p ∈ T', ∀ q ∈ T', p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1 := by
    intro p hp q hq hpq
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_map.mp hq
    exact he p0 hp0 q0 hq0 (fun h => hpq (congrArg e h))
  have hmel' : 5 ≤ T'.card → (linesWithPointsFor 4 (T' : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (T' : Set ℝ²)).ncard := by
    intro h5
    rw [hT'coe, linesWithPointsFor_image_ncard e, linesWithPointsFor_image_ncard e]
    exact hmel (hT'card ▸ h5)
  have hBT' : B' ⊆ T' := Finset.map_subset_map.mpr hBT
  have hcover' : ∀ p ∈ T', p ∈ B' ∨ ∃ a ∈ B', ∃ b ∈ B', ∃ c ∈ B', ∃ d ∈ B',
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
    intro p hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_map.mp hp
    rcases hcover p0 hp0 with hpB | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1p, h2p⟩
    · exact Or.inl (Finset.mem_map.mpr ⟨p0, hpB, rfl⟩)
    · refine Or.inr ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, e b, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
        e c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, e d, Finset.mem_map.mpr ⟨d, hd, rfl⟩,
        fun h => hab (e.injective h), fun h => hcd (e.injective h), ?_,
        (mem_line_map_iff e p0 a b).mpr h1p, (mem_line_map_iff e p0 c d).mpr h2p⟩
      intro heq
      apply hne
      apply map_affineSubspace_injective e
      dsimp only
      rw [map_line_eq, map_line_eq]
      exact heq
  have hG' : ∀ G' ⊆ B',
      let U' := T'.filter fun p => ¬ (p ∈ G' ∨ ∃ a ∈ G', ∃ b ∈ G', ∃ c ∈ G', ∃ d ∈ G',
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L' ∈ linesWithPointsFor 4 (T' : Set ℝ²),
      3 ≤ ((T'.filter fun p => p ∈ L').filter (fun p => p ∉ U')).card →
      ∃ a ∈ G', ∃ b ∈ G', a ≠ b ∧ line[ℝ, a, b] = L') →
      T'.card ^ 2 ≤ s * U'.card ^ 2 := by
    intro G' hG'B' U' hL'
    let G : Finset ℝ² := G'.map ⟨e.symm, e.symm.injective⟩
    have hGB : G ⊆ B := by
      intro x hx
      obtain ⟨y, hyG', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hzB, hzy⟩ := Finset.mem_map.mp (hG'B' hyG')
      change e.symm y ∈ B
      have : e.symm y = z := by rw [← hzy]; exact e.symm_apply_apply z
      rwa [this]
    have hmemG' : ∀ x : ℝ², e x ∈ G' ↔ x ∈ G := by
      intro x
      constructor
      · intro hx
        exact Finset.mem_map.mpr ⟨e x, hx, e.symm_apply_apply x⟩
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
        have : e x = y := by rw [← hyx]; exact e.apply_symm_apply y
        rwa [this]
    let U : Finset ℝ² := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    have hU'_map : U' = U.map emb := by
      ext y
      simp only [U', U, T', Finset.mem_filter, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨x, hxT, rfl⟩, hnot⟩
        refine ⟨x, ⟨hxT, fun hcov => hnot ?_⟩, rfl⟩
        rcases hcov with hxG | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1p, h2p⟩
        · exact Or.inl ((hmemG' x).mpr hxG)
        · refine Or.inr ⟨e a, (hmemG' a).mpr ha, e b, (hmemG' b).mpr hb,
            e c, (hmemG' c).mpr hc, e d, (hmemG' d).mpr hd,
            fun h => hab (e.injective h), fun h => hcd (e.injective h), ?_,
            (mem_line_map_iff e x a b).mpr h1p, (mem_line_map_iff e x c d).mpr h2p⟩
          intro heq
          apply hne
          apply map_affineSubspace_injective e
          dsimp only
          rw [map_line_eq, map_line_eq]
          exact heq
      · rintro ⟨x, ⟨hxT, hnot⟩, rfl⟩
        refine ⟨⟨x, hxT, rfl⟩, fun hcov => hnot ?_⟩
        rcases hcov with hxG' | ⟨a', ha', b', hb', c', hc', d', hd', hab', hcd', hne', h1p', h2p'⟩
        · exact Or.inl ((hmemG' x).mp hxG')
        · refine Or.inr ⟨e.symm a', Finset.mem_map.mpr ⟨a', ha', rfl⟩,
            e.symm b', Finset.mem_map.mpr ⟨b', hb', rfl⟩,
            e.symm c', Finset.mem_map.mpr ⟨c', hc', rfl⟩,
            e.symm d', Finset.mem_map.mpr ⟨d', hd', rfl⟩,
            fun h => hab' (e.symm.injective h), fun h => hcd' (e.symm.injective h), ?_, ?_, ?_⟩
          · intro heq
            apply hne'
            have hmap := congrArg (fun L : AffineSubspace ℝ ℝ² => L.map e.toLinearMap.toAffineMap) heq
            simpa [map_line_eq] using hmap
          · have h1 := (mem_line_map_iff e x (e.symm a') (e.symm b')).mp
            rw [e.apply_symm_apply, e.apply_symm_apply] at h1
            exact h1 h1p'
          · have h2 := (mem_line_map_iff e x (e.symm c') (e.symm d')).mp
            rw [e.apply_symm_apply, e.apply_symm_apply] at h2
            exact h2 h2p'
    have hL : ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L := by
      intro L hL4 hcard3
      let L' : AffineSubspace ℝ ℝ² := L.map e.toLinearMap.toAffineMap
      have hL'4 : L' ∈ linesWithPointsFor 4 (T' : Set ℝ²) := by
        rw [hT'coe]
        exact linesWithPointsFor_map_linearEquiv e hL4
      have hfilt_eq :
          ((T'.filter fun p => p ∈ L').filter (fun p => p ∉ U')) =
          ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).map emb := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map, T', hU'_map, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨⟨x, hxT, rfl⟩, hxL'⟩, hxnotU'⟩
          have hxL : x ∈ L := by
            rcases hxL' with ⟨z, hzL, hze⟩
            rwa [← e.injective hze]
          exact ⟨x, ⟨⟨hxT, hxL⟩, fun hxU => hxnotU' ⟨x, hxU, rfl⟩⟩, rfl⟩
        · rintro ⟨x, ⟨⟨hxT, hxL⟩, hxnotU⟩, rfl⟩
          exact ⟨⟨⟨x, hxT, rfl⟩, ⟨x, hxL, rfl⟩⟩, fun ⟨z, hzU, hze⟩ => hxnotU (e.injective hze ▸ hzU)⟩
      have hcard3' : 3 ≤ ((T'.filter fun p => p ∈ L').filter (fun p => p ∉ U')).card := by
        rw [hfilt_eq, Finset.card_map]
        exact hcard3
      obtain ⟨a', ha', b', hb', hab', hline'⟩ := hL' L' hL'4 hcard3'
      refine ⟨e.symm a', Finset.mem_map.mpr ⟨a', ha', rfl⟩,
        e.symm b', Finset.mem_map.mpr ⟨b', hb', rfl⟩,
        fun h => hab' (e.symm.injective h), ?_⟩
      apply map_affineSubspace_injective e
      dsimp only
      rw [map_line_eq]
      simpa [L'] using hline'
    have hres := hG G hGB hL
    rw [hT'card, hU'_map, Finset.card_map]
    exact hres
  have hlines4' : T'.card ^ 2 ≤ s * (linesWithPointsFor 4 (T' : Set ℝ²)).ncard := by
    rw [hT'card, hT'coe, linesWithPointsFor_image_ncard e]
    exact hlines4
  have hUcard' : T'.card ≤ 2 * (T' \ B').card := by
    rw [hT'card, hU'_eq, Finset.card_map]
    exact hUcard
  have hUlines' : 3 * T'.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 ((T' \ B' : Finset ℝ²) : Set ℝ²)).ncard := by
    rw [hT'card, hU'coe, linesWithPointsFor_image_ncard e]
    exact hUlines
  have hUcap' : ∀ a ∈ B', ∀ b ∈ B', a ≠ b →
      ((T' \ B').filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
    intro a ha b hb hab
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb
    have hfilt : ((T' \ B').filter (fun p => p ∈ line[ℝ, e a0, e b0])) =
        ((T \ B).filter (fun p => p ∈ line[ℝ, a0, b0])).map emb := by
      ext y
      simp only [hU'_eq, Finset.mem_filter, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨x, hxU, rfl⟩, hxL⟩
        exact ⟨x, ⟨hxU, (mem_line_map_iff e x a0 b0).mp hxL⟩, rfl⟩
      · rintro ⟨x, ⟨hxU, hxL⟩, rfl⟩
        exact ⟨⟨x, hxU, rfl⟩, (mem_line_map_iff e x a0 b0).mpr hxL⟩
    change ((T' \ B').filter (fun p => p ∈ line[ℝ, e a0, e b0])).card ≤ 2
    rw [hfilt, Finset.card_map]
    exact hUcap a0 ha0 b0 hb0 (fun h => hab (congrArg e h))
  have hUinter' : ∀ p ∈ T' \ B', ∃ a ∈ B', ∃ b ∈ B', ∃ c ∈ B', ∃ d ∈ B',
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
    intro p hp
    rw [hU'_eq] at hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hne, h1p, h2p⟩ := hUinter p0 hp0
    refine ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, e b, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
      e c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, e d, Finset.mem_map.mpr ⟨d, hd, rfl⟩,
      fun h => hab (e.injective h), fun h => hac (e.injective h), fun h => had (e.injective h),
      fun h => hbc (e.injective h), fun h => hbd (e.injective h), fun h => hcd (e.injective h),
      ?_, (mem_line_map_iff e p0 a b).mpr h1p, (mem_line_map_iff e p0 c d).mpr h2p⟩
    intro heq
    apply hne
    apply map_affineSubspace_injective e
    dsimp only
    rw [map_line_eq, map_line_eq]
    exact heq
  exact hCore T' B' (hT'card ▸ hN) hcap' hgp' hmel' hBT' (by rw [hB'card, hT'card]; exact hB2)
    hcover' hG' hlines4' hUcard' hUlines' hUcap' hUinter'

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R2
