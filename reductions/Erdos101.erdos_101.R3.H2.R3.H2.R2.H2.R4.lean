import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2
import Mathlib

/-!
# General-position linear coordinate change for disjoint-witness triangles (`Erdos101.R3.H2.R3.H2.R2.H2.R4`)

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2.H2` without discarding any points or lines:
1. `H1`: Every finite point set `T : Finset ℝ²` admits a linear equivalence `e : ℝ² ≃ₗ[ℝ] ℝ²`
   such that both coordinates `(e p) 0` and `(e p) 1` are strictly injective on `T`.
2. `H2`: The exact same disjoint-witness non-clashing triangle bound restricted to point sets `T`
   in strict axis-general position (`∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1`).

Linear equivalences preserve cardinalities, `NonCollinearFor 5`, `linesWithPointsFor 2`,
`linesWithPointsFor 4`, collinearity of triples, anchor witnesses, and cross-side clashes,
so `main` transports `(T, B, W)` along `e` and transfers the triangle count back identically.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4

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

private lemma mem_line_map_iff (e : ℝ² ≃ₗ[ℝ] ℝ²) (p q r : ℝ²) :
    e r ∈ line[ℝ, e p, e q] ↔ r ∈ line[ℝ, p, q] := by
  rw [← map_line_eq e p q]
  constructor
  · rintro ⟨x, hx, hxr⟩
    have : x = r := e.injective hxr
    rwa [← this]
  · intro hr
    exact ⟨r, hr, rfl⟩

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

private lemma linesWithPointsFor_image_eq {k : ℕ} {S : Set ℝ²} (e : ℝ² ≃ₗ[ℝ] ℝ²) :
    linesWithPointsFor k (e '' S) =
      (fun L : AffineSubspace ℝ ℝ² => L.map e.toLinearMap.toAffineMap) '' linesWithPointsFor k S := by
  ext L'
  constructor
  · intro hL'
    have hpre := linesWithPointsFor_map_linearEquiv e.symm hL'
    have himg : e.symm '' (e '' S) = S := by
      ext x; simp
    rw [himg] at hpre
    refine ⟨L'.map e.symm.toLinearMap.toAffineMap, hpre, ?_⟩
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzy⟩
      have hEq : z = y := by simpa using hzy
      exact hEq ▸ hz
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, by simp⟩
  · rintro ⟨L, hL, rfl⟩
    exact linesWithPointsFor_map_linearEquiv e hL

private lemma collinear_image_iff (e : ℝ² ≃ₗ[ℝ] ℝ²) (A : Set ℝ²) :
    Collinear ℝ (e '' A) ↔ Collinear ℝ A := by
  constructor
  · intro hCol
    obtain ⟨p0, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hCol
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨e.symm p0, e.symm v, ?_⟩
    intro q hq
    obtain ⟨r, hr⟩ := hp (e q) ⟨q, hq, rfl⟩
    refine ⟨r, ?_⟩
    have h := congrArg e.symm hr
    simpa [vadd_eq_add, map_add, map_smul] using h
  · intro hCol
    obtain ⟨p0, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hCol
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨e p0, e v, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨r, rfl⟩ := hp q hq
    exact ⟨r, by simp [vadd_eq_add, map_add, map_smul]⟩

/-- Every finite point set `T : Finset ℝ²` admits a linear equivalence `e : ℝ² ≃ₗ[ℝ] ℝ²`
making both coordinates strictly injective on `T`. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², ∃ e : ℝ² ≃ₗ[ℝ] ℝ²,
    ∀ p ∈ T, ∀ q ∈ T, p ≠ q → (e p) 0 ≠ (e q) 0 ∧ (e p) 1 ≠ (e q) 1

/-- Disjoint-witness non-clashing triangle bound for point sets `T` in strict axis-general
position (`p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1`). -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let clash (s : Finset ℝ²) : Prop :=
            ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
            ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
              p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
        c * (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter (fun s => ¬ clash s)).card < T.card ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2.H2 := by
  intro h1 h2 c C hc
  obtain ⟨K, N, hCore⟩ := h2 c C hc
  refine ⟨K, N, ?_⟩
  intro T B hT hnc hBT hBcard hL2 W hW
  obtain ⟨e, he⟩ := h1 T
  let emb : ℝ² ↪ ℝ² := ⟨e, e.injective⟩
  let T' : Finset ℝ² := T.map emb
  let B' : Finset ℝ² := B.map emb
  let W' : ℝ² → Finset ℝ² := fun p' => (W (e.symm p')).map emb
  have hT'card : T'.card = T.card := Finset.card_map _
  have hB'card : B'.card = B.card := Finset.card_map _
  have hT'coe : (T' : Set ℝ²) = e '' (T : Set ℝ²) := by ext y; simp [T', emb]
  have hsdiff : T' \ B' = (T \ B).map emb := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_map, T', B', emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨x, hxT, rfl⟩, hnot⟩
      refine ⟨x, ⟨hxT, fun hxB => hnot ⟨x, hxB, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxT, hxB⟩, rfl⟩
      refine ⟨⟨x, hxT, rfl⟩, ?_⟩
      rintro ⟨z, hzB, hzx⟩
      exact hxB (e.injective hzx ▸ hzB)
  have hnc' : NonCollinearFor 5 (T' : Set ℝ²) := by
    rw [hT'coe]; exact nonCollinearFor_image_linearEquiv e hnc
  have hgp' : ∀ p' ∈ T', ∀ q' ∈ T', p' ≠ q' → p' 0 ≠ q' 0 ∧ p' 1 ≠ q' 1 := by
    intro p' hp' q' hq' hpq'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hq'
    exact he p hp q hq (fun h => hpq' (congrArg emb h))
  have hL2' : K * T'.card < (linesWithPointsFor 2 (T' : Set ℝ²)).ncard := by
    rw [hT'card, hT'coe, linesWithPointsFor_image_eq e,
      Set.ncard_image_of_injective _ (map_affineSubspace_injective e)]
    exact hL2
  have hW' : ∀ p' ∈ T' \ B', ∃ a' ∈ B', ∃ b' ∈ B', ∃ c₁' ∈ B', ∃ d' ∈ B',
      W' p' = {a', b', c₁', d'} ∧ a' ≠ b' ∧ c₁' ≠ d' ∧
      line[ℝ, a', b'] ≠ line[ℝ, c₁', d'] ∧ p' ∈ line[ℝ, a', b'] ∧ p' ∈ line[ℝ, c₁', d'] := by
    intro p' hp'
    rw [hsdiff] at hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hp'
    obtain ⟨a, ha, b, hb, c₁, hc₁, d, hd, hWp, hab, hcd, hline, hpab, hpcd⟩ := hW p hp
    refine ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
      e b, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
      e c₁, Finset.mem_map.mpr ⟨c₁, hc₁, rfl⟩,
      e d, Finset.mem_map.mpr ⟨d, hd, rfl⟩, ?_,
      fun h => hab (e.injective h), fun h => hcd (e.injective h), ?_, ?_, ?_⟩
    · simp only [W', emb, Function.Embedding.coeFn_mk, e.symm_apply_apply, hWp]
      ext z; simp [emb]
    · intro heq
      apply hline
      rw [← map_line_eq e a b, ← map_line_eq e c₁ d] at heq
      exact map_affineSubspace_injective e heq
    · exact (mem_line_map_iff e a b p).mpr hpab
    · exact (mem_line_map_iff e c₁ d p).mpr hpcd
  have hbound := hCore T' B' (by rw [hT'card]; exact hT) hnc' hgp'
    (Finset.map_subset_map.mpr hBT) (by rw [hB'card, hT'card]; exact hBcard) hL2' W' hW'
  have hdisjW : ∀ p q : ℝ², Disjoint (W' (e p)) (W' (e q)) ↔ Disjoint (W p) (W q) := by
    intro p q
    simp only [W', e.symm_apply_apply, Finset.disjoint_left, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h x hxp hxq
      exact h ⟨x, hxp, rfl⟩ ⟨x, hxq, rfl⟩
    · rintro h _ ⟨x, hxp, rfl⟩ ⟨y, hyq, hyx⟩
      exact h hxp (e.injective hyx ▸ hyq)
  have hcard_eq :
      (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
          line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
          (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
            p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter
        (fun s => ¬ (∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
          ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
            p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)))).card =
      (((T'.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
          line[ℝ, x, y] ∈ linesWithPointsFor 4 (T' : Set ℝ²) ∧
          (∀ a ∈ B', a ∉ line[ℝ, x, y]) ∧
          (∀ p ∈ T' \ B', ∀ q ∈ T' \ B', p ≠ q →
            p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W' p) (W' q)))).filter
        (fun s => ¬ (∃ v ∈ T', ∃ x ∈ T', ∃ y ∈ T', s = {v, x, y} ∧
          ∃ p ∈ T' \ B', ∃ q ∈ T' \ B', v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
            p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W' p) (W' q)))).card := by
    refine Finset.card_bij (fun s _ => s.map emb) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs1, hnoClash⟩
      rcases Finset.mem_filter.mp hs1 with ⟨hsP, hncol, hgood⟩
      rcases Finset.mem_powersetCard.mp hsP with ⟨hsT, hscard⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.map_subset_map.mpr hsT, by rw [Finset.card_map]; exact hscard⟩, ?_, ?_⟩, ?_⟩
      · have hcoe : ((s.map emb : Finset ℝ²) : Set ℝ²) = e '' (s : Set ℝ²) := by ext y; simp [emb]
        rw [hcoe, collinear_image_iff e]
        exact hncol
      · intro x' hx' y' hy' hxy'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hy'
        obtain ⟨h4, hnoB, hdisj⟩ := hgood x hx y hy (fun h => hxy' (congrArg emb h))
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [emb, Function.Embedding.coeFn_mk]
          rw [hT'coe, ← map_line_eq e x y]
          exact linesWithPointsFor_map_linearEquiv e h4
        · intro a' ha' haL
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
          exact hnoB a ha ((mem_line_map_iff e x y a).mp haL)
        · intro p' hp' q' hq' hpq' hpL hqL
          rw [hsdiff] at hp' hq'
          obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hp'
          obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hq'
          exact (hdisjW p q).mpr (hdisj p hp q hq (fun h => hpq' (congrArg emb h))
            ((mem_line_map_iff e x y p).mp hpL) ((mem_line_map_iff e x y q).mp hqL))
      · rintro ⟨v', hv', x', hx', y', hy', hsEq, p', hp', q', hq', hvp, hvq, hpq, hpL, hqL, hnd⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hy'
        rw [hsdiff] at hp' hq'
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hp'
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hq'
        apply hnoClash
        refine ⟨v, hv, x, hx, y, hy, ?_, p, hp, q, hq,
          fun h => hvp (congrArg emb h), fun h => hvq (congrArg emb h),
          fun h => hpq (congrArg emb h),
          (mem_line_map_iff e v x p).mp hpL, (mem_line_map_iff e v y q).mp hqL,
          fun hd => hnd ((hdisjW p q).mpr hd)⟩
        ext z
        dsimp only [emb, Function.Embedding.coeFn_mk] at hsEq
        have hz : e z ∈ s.map emb ↔ e z ∈ ({e v, e x, e y} : Finset ℝ²) := by rw [hsEq]
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢
        constructor
        · intro hzs
          rcases hz.mp ⟨z, hzs, rfl⟩ with h | h | h
          · exact Or.inl (e.injective h)
          · exact Or.inr (Or.inl (e.injective h))
          · exact Or.inr (Or.inr (e.injective h))
        · rintro (rfl | rfl | rfl)
          · obtain ⟨w, hw, hwe⟩ := hz.mpr (Or.inl rfl); exact e.injective hwe ▸ hw
          · obtain ⟨w, hw, hwe⟩ := hz.mpr (Or.inr (Or.inl rfl)); exact e.injective hwe ▸ hw
          · obtain ⟨w, hw, hwe⟩ := hz.mpr (Or.inr (Or.inr rfl)); exact e.injective hwe ▸ hw
    · intro s1 _ s2 _ hEq
      ext z
      have hz : e z ∈ s1.map emb ↔ e z ∈ s2.map emb := by rw [hEq]
      simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hz
      constructor
      · intro h1; obtain ⟨w, hw, hwe⟩ := hz.mp ⟨z, h1, rfl⟩; exact e.injective hwe ▸ hw
      · intro h2; obtain ⟨w, hw, hwe⟩ := hz.mpr ⟨z, h2, rfl⟩; exact e.injective hwe ▸ hw
    · intro s' hs'
      rcases Finset.mem_filter.mp hs' with ⟨hs'1, hnoClash'⟩
      rcases Finset.mem_filter.mp hs'1 with ⟨hs'P, hncol', hgood'⟩
      rcases Finset.mem_powersetCard.mp hs'P with ⟨hs'T, hs'card⟩
      let embSymm : ℝ² ↪ ℝ² := ⟨e.symm, e.symm.injective⟩
      let s : Finset ℝ² := s'.map embSymm
      have hsmap : s.map emb = s' := by
        ext y
        simp only [s, Finset.mem_map, emb, embSymm, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
      refine ⟨s, ?_, hsmap⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp (hs'T hy)
        have : e.symm y = x := by rw [← hxy]; exact e.symm_apply_apply x
        simpa [embSymm, this] using hx
      · rw [Finset.card_map]; exact hs'card
      · have hcoe : (s' : Set ℝ²) = e '' (s : Set ℝ²) := by
          rw [← hsmap]; ext y; simp [emb]
        rw [hcoe, collinear_image_iff e] at hncol'
        exact hncol'
      · intro x hx y hy hxy
        have hx' : e x ∈ s' := hsmap ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
        have hy' : e y ∈ s' := hsmap ▸ Finset.mem_map.mpr ⟨y, hy, rfl⟩
        obtain ⟨h4', hnoB', hdisj'⟩ := hgood' (e x) hx' (e y) hy' (fun h => hxy (e.injective h))
        refine ⟨?_, ?_, ?_⟩
        · have hpre := linesWithPointsFor_map_linearEquiv e.symm h4'
          have himg : e.symm '' (T' : Set ℝ²) = (T : Set ℝ²) := by rw [hT'coe]; ext z; simp
          rw [himg, map_line_eq e.symm (e x) (e y), e.symm_apply_apply, e.symm_apply_apply] at hpre
          exact hpre
        · intro a ha haL
          exact hnoB' (e a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩) ((mem_line_map_iff e x y a).mpr haL)
        · intro p hp q hq hpq hpL hqL
          have hp' : e p ∈ T' \ B' := hsdiff ▸ Finset.mem_map.mpr ⟨p, hp, rfl⟩
          have hq' : e q ∈ T' \ B' := hsdiff ▸ Finset.mem_map.mpr ⟨q, hq, rfl⟩
          exact (hdisjW p q).mp (hdisj' (e p) hp' (e q) hq' (fun h => hpq (e.injective h))
            ((mem_line_map_iff e x y p).mpr hpL) ((mem_line_map_iff e x y q).mpr hqL))
      · rintro ⟨v, hv, x, hx, y, hy, hsEq, p, hp, q, hq, hvp, hvq, hpq, hpL, hqL, hnd⟩
        apply hnoClash'
        refine ⟨e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩,
          e x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
          e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_,
          e p, hsdiff ▸ Finset.mem_map.mpr ⟨p, hp, rfl⟩,
          e q, hsdiff ▸ Finset.mem_map.mpr ⟨q, hq, rfl⟩,
          fun h => hvp (e.injective h), fun h => hvq (e.injective h),
          fun h => hpq (e.injective h),
          (mem_line_map_iff e v x p).mpr hpL, (mem_line_map_iff e v y q).mpr hqL,
          fun hd => hnd ((hdisjW p q).mp hd)⟩
        rw [← hsmap, hsEq]
        ext z; simp [emb]
  dsimp only
  rw [hcard_eq, ← hT'card]
  exact hbound

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4
