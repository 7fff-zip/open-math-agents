import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2
import Mathlib

/-!
# General-position linear coordinate change for barycentric triple cores (`Erdos101.R2.H1.R3.H2.R2.H2.R4`)

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2.H2` without discarding any lines or losing
density or minimum degree:
1. `H1`: Any finite point set `S : Finset ℝ²` admits a linear equivalence `e : ℝ² ≃ₗ[ℝ] ℝ²`
   such that both coordinates `(e p) 0` and `(e p) 1` are strictly injective on `S`.
2. `H2`: Bounded-ratio core extraction from a 3-colored high-minimum-degree barycentric triple
   system whose ambient point set `S` is in strict axis-general position (`p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1`).

Because linear equivalences preserve collinearity, 4-point lines, cardinalities, disjointness,
3-colorings, minimum degrees, and barycentric combinations `a • p + b • q = r`, `main` transports
the configuration along `e` and pulls back the extracted bounded-ratio subfamily `T` and ratio set `K`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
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

/-- Every finite point set `S : Finset ℝ²` admits a linear equivalence `e : ℝ² ≃ₗ[ℝ] ℝ²`
making both coordinates strictly injective on `S`. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∃ e : ℝ² ≃ₗ[ℝ] ℝ²,
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (e p) 0 ≠ (e q) 0 ∧ (e p) 1 ≠ (e q) 1

/-- Bounded-ratio core extraction from a 3-colored high-minimum-degree barycentric triple system
whose point set `S` has strictly injective first and second coordinates. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
    ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ T₁,
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2.H2 := by
  intro h1 h2 η₀ hη₀
  obtain ⟨k, η, hη, N, hCore⟩ := h2 η₀ hη₀
  refine ⟨k, η, hη, N, ?_⟩
  intro S hS hcap T₁ hED hcard hInj hPts hcol hdeg a b d hBary
  obtain ⟨e, he⟩ := h1 S
  let S' : Finset ℝ² := S.map ⟨e, e.injective⟩
  have hS'card : S'.card = S.card := Finset.card_map _
  have hS'coe : (S' : Set ℝ²) = e '' (S : Set ℝ²) := by
    ext y; simp [S']
  let φ : S ≃ S' :=
    { toFun := fun x => ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
        have h1 : e.symm y.1 = x := by rw [← hxy]; exact e.symm_apply_apply x
        rwa [h1]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  let Φ : (S × S × S) ≃ (S' × S' × S') := Equiv.prodCongr φ (Equiv.prodCongr φ φ)
  let T₁' : Finset (S' × S' × S') := T₁.map Φ.toEmbedding
  have hT₁'card : T₁'.card = T₁.card := Finset.card_map _
  have hcap' : NonCollinearFor 5 (S' : Set ℝ²) := by
    rw [hS'coe]
    exact nonCollinearFor_image_linearEquiv e hcap
  have hgp' : ∀ p ∈ S', ∀ q ∈ S', p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1 := by
    intro p hp q hq hpq
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_map.mp hq
    exact he p0 hp0 q0 hq0 (fun h => hpq (congrArg e h))
  have hmemT1' : ∀ u : S' × S' × S', u ∈ T₁' ↔ Φ.symm u ∈ T₁ := by
    intro u
    constructor
    · intro hu
      obtain ⟨t, ht, hteq⟩ := Finset.mem_map.mp hu
      have hteq' : Φ t = u := hteq
      have htu : Φ.symm u = t := by rw [← hteq']; exact Φ.symm_apply_apply t
      rwa [htu]
    · intro hu
      exact Finset.mem_map.mpr ⟨Φ.symm u, hu, Φ.apply_symm_apply u⟩
  have hED' : ExplicitDisjoint T₁' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x x' y z h1 h2
      exact φ.symm.injective (hED.inj₀ ((hmemT1' _).mp h1) ((hmemT1' _).mp h2))
    · intro x y y' z h1 h2
      exact φ.symm.injective (hED.inj₁ ((hmemT1' _).mp h1) ((hmemT1' _).mp h2))
    · intro x y z z' h1 h2
      exact φ.symm.injective (hED.inj₂ ((hmemT1' _).mp h1) ((hmemT1' _).mp h2))
  have hInj' : (T₁' : Set (S' × S' × S')).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) := by
    intro t1 ht1 t2 ht2 hline
    obtain ⟨u1, hu1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ht1)
    obtain ⟨u2, hu2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ht2)
    dsimp only [Equiv.coe_toEmbedding] at hline ⊢
    have hm1 : line[ℝ, ((Φ u1).1 : ℝ²), ((Φ u1).2.1 : ℝ²)] =
        (line[ℝ, (u1.1 : ℝ²), (u1.2.1 : ℝ²)]).map e.toLinearMap.toAffineMap :=
      (map_line_eq e u1.1.1 u1.2.1.1).symm
    have hm2 : line[ℝ, ((Φ u2).1 : ℝ²), ((Φ u2).2.1 : ℝ²)] =
        (line[ℝ, (u2.1 : ℝ²), (u2.2.1 : ℝ²)]).map e.toLinearMap.toAffineMap :=
      (map_line_eq e u2.1.1 u2.2.1.1).symm
    rw [hm1, hm2] at hline
    have hpre := map_affineSubspace_injective e hline
    exact congrArg Φ (hInj hu1 hu2 hpre)
  have hPts' : ∀ t ∈ T₁', t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S' : Set ℝ²) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
    dsimp only [Equiv.coe_toEmbedding]
    obtain ⟨h12, h13, h23, h4⟩ := hPts u hu
    refine ⟨fun h => h12 (φ.injective h), fun h => h13 (φ.injective h),
      fun h => h23 (φ.injective h), ?_⟩
    have hm : line[ℝ, ((Φ u).1 : ℝ²), ((Φ u).2.1 : ℝ²)] =
        (line[ℝ, (u.1 : ℝ²), (u.2.1 : ℝ²)]).map e.toLinearMap.toAffineMap :=
      (map_line_eq e u.1.1 u.2.1.1).symm
    rw [hm, hS'coe]
    exact linesWithPointsFor_map_linearEquiv e h4
  have hcol' : ∃ c : S' → Fin 3, ∀ t ∈ T₁', c t.1 = 0 ∧ c t.2.1 = 1 ∧ c t.2.2 = 2 := by
    obtain ⟨c, hc⟩ := hcol
    refine ⟨fun y => c (φ.symm y), fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
    simpa [Φ] using hc u hu
  have hdeg' : ∀ t ∈ T₁',
      (η₀ / 162) * (S'.card : ℝ) ≤ (T₁'.filter (fun f => f.1 = t.1)).card ∧
      (η₀ / 162) * (S'.card : ℝ) ≤ (T₁'.filter (fun f => f.2.1 = t.2.1)).card ∧
      (η₀ / 162) * (S'.card : ℝ) ≤ (T₁'.filter (fun f => f.2.2 = t.2.2)).card := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
    dsimp only [Equiv.coe_toEmbedding]
    obtain ⟨hd1, hd2, hd3⟩ := hdeg u hu
    have hc1 : (T₁'.filter (fun f => f.1 = (Φ u).1)).card = (T₁.filter (fun f => f.1 = u.1)).card := by
      refine Finset.card_bij (fun f _ => Φ.symm f) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfT, hfeq⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hfT
        refine Finset.mem_filter.mpr ⟨by simpa using hv, ?_⟩
        simpa [Φ] using φ.injective hfeq
      · intro f1 _ f2 _ h; exact Φ.symm.injective h
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvT, hveq⟩
        refine ⟨Φ v, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨v, hvT, rfl⟩, ?_⟩, Φ.symm_apply_apply v⟩
        simpa [Φ] using congrArg φ hveq
    have hc2 : (T₁'.filter (fun f => f.2.1 = (Φ u).2.1)).card =
        (T₁.filter (fun f => f.2.1 = u.2.1)).card := by
      refine Finset.card_bij (fun f _ => Φ.symm f) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfT, hfeq⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hfT
        refine Finset.mem_filter.mpr ⟨by simpa using hv, ?_⟩
        simpa [Φ] using φ.injective hfeq
      · intro f1 _ f2 _ h; exact Φ.symm.injective h
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvT, hveq⟩
        refine ⟨Φ v, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨v, hvT, rfl⟩, ?_⟩, Φ.symm_apply_apply v⟩
        simpa [Φ] using congrArg φ hveq
    have hc3 : (T₁'.filter (fun f => f.2.2 = (Φ u).2.2)).card =
        (T₁.filter (fun f => f.2.2 = u.2.2)).card := by
      refine Finset.card_bij (fun f _ => Φ.symm f) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfT, hfeq⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hfT
        refine Finset.mem_filter.mpr ⟨by simpa using hv, ?_⟩
        simpa [Φ] using φ.injective hfeq
      · intro f1 _ f2 _ h; exact Φ.symm.injective h
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvT, hveq⟩
        refine ⟨Φ v, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨v, hvT, rfl⟩, ?_⟩, Φ.symm_apply_apply v⟩
        simpa [Φ] using congrArg φ hveq
    rw [hS'card, hc1, hc2, hc3]
    exact ⟨hd1, hd2, hd3⟩
  let a' : S' → S' → ℝˣ := fun x y => a (φ.symm x) (φ.symm y)
  let b' : S' → S' → ℝˣ := fun x y => b (φ.symm x) (φ.symm y)
  let d' : S' → S' → ℝˣ := fun x y => d (φ.symm x) (φ.symm y)
  have hBary' : ∀ t ∈ T₁', (a' t.1 t.2.2 : ℝ) + (b' t.2.1 t.2.2 : ℝ) = 1 ∧
      (a' t.1 t.2.2 : ℝ) • (t.1 : ℝ²) + (b' t.2.1 t.2.2 : ℝ) • (t.2.1 : ℝ²) = (t.2.2 : ℝ²) ∧
      d' t.1 t.2.1 = b' t.2.1 t.2.2 / a' t.1 t.2.2 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hsum, hlin, hd_eq⟩ := hBary u hu
    refine ⟨by simpa [a', b', Φ] using hsum, ?_, by simpa [a', b', d', Φ] using hd_eq⟩
    have hmap : e ((a u.1 u.2.2 : ℝ) • (u.1 : ℝ²) + (b u.2.1 u.2.2 : ℝ) • (u.2.1 : ℝ²)) =
        e (u.2.2 : ℝ²) := congrArg e hlin
    rw [map_add, map_smul, map_smul] at hmap
    simpa [a', b', Φ, φ] using hmap
  obtain ⟨T', hT'sub, hT'card, K, hKcard, hKmem⟩ :=
    hCore S' (by rw [hS'card]; exact hS) hcap' hgp' T₁' hED'
      (by rw [hS'card, hT₁'card]; exact hcard) hInj' hPts' hcol' hdeg' a' b' d' hBary'
  let T : Finset (S × S × S) := T'.map Φ.symm.toEmbedding
  have hmemT : ∀ u : S × S × S, u ∈ T ↔ Φ u ∈ T' := by
    intro u
    constructor
    · intro hu
      obtain ⟨t, ht, hteq⟩ := Finset.mem_map.mp hu
      have hteq' : Φ.symm t = u := hteq
      have htu : Φ u = t := by rw [← hteq']; exact Φ.apply_symm_apply t
      rwa [htu]
    · intro hu
      exact Finset.mem_map.mpr ⟨Φ u, hu, Φ.symm_apply_apply u⟩
  refine ⟨T, ?_, ?_, K, hKcard, ?_⟩
  · intro u hu
    exact (hmemT1' (Φ u)).mp (hT'sub ((hmemT u).mp hu)) |> fun h => by
      rwa [Φ.symm_apply_apply] at h
  · rw [Finset.card_map, ← hS'card]
    exact hT'card
  · intro x y z ⟨w1, hw1⟩ ⟨w2, hw2⟩ ⟨w3, hw3⟩
    have h1' : ∃ w, (φ x, φ y, w) ∈ T' := ⟨φ w1, (hmemT (x, y, w1)).mp hw1⟩
    have h2' : ∃ w, (φ x, w, φ z) ∈ T' := ⟨φ w2, (hmemT (x, w2, z)).mp hw2⟩
    have h3' : ∃ w, (w, φ y, φ z) ∈ T' := ⟨φ w3, (hmemT (w3, y, z)).mp hw3⟩
    simpa [a', b', d'] using hKmem (φ x) (φ y) (φ z) h1' h2' h3'

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4
