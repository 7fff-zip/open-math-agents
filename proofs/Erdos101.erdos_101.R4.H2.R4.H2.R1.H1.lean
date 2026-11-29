import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
A selected edge supplies a triangle between its color and its two endpoints.
A triangle outside this initial list records an edge between the endpoints of
two edges of another color.
-/

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles Sum3
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1.H1 := by
  classical
  intro c hc
  let ε : ℝ := c / 9
  let δ := triangleRemovalBound ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hδ : 0 < δ := triangleRemovalBound_pos hε
  refine ⟨δ, hδ, ⌈1 / δ⌉₊ + 1, ?_⟩
  intro α ι _ S B I f g h D hsize hBS hends hfg hfh hgh hdense hdeg
  let s : ℝ := S.card
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs : 0 < s := by
    dsimp [s]
    exact_mod_cast hS.card_pos
  let fallback : ↥S := ⟨hS.choose, hS.choose_spec⟩
  let lift (a : α) : ↥S := if ha : a ∈ S then ⟨a, ha⟩ else fallback
  have lift_val {a : α} (ha : a ∈ S) : ((lift a : ↥S) : α) = a := by
    simp [lift, ha]
  let selected := I.filter (fun i => f i ∈ B)
  let enc (i : ι) : ↥S × ↥S × ↥S := (lift (f i), lift (g i), lift (h i))
  let T := selected.image enc
  have decode {p x y : ↥S} (ht : (p, x, y) ∈ T) :
      ∃ i ∈ I, f i ∈ B ∧ f i = p.val ∧ g i = x.val ∧ h i = y.val := by
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp ht
    obtain ⟨hi, hfi⟩ := Finset.mem_filter.mp hi
    refine ⟨i, hi, hfi, ?_, ?_, ?_⟩
    · simpa [enc, lift_val (hBS hfi)] using congrArg (fun v : ↥S × ↥S × ↥S => v.1.val) he
    · simpa [enc, lift_val (hends i hi).1] using congrArg (fun v : ↥S × ↥S × ↥S => v.2.1.val) he
    · simpa [enc, lift_val (hends i hi).2] using congrArg (fun v : ↥S × ↥S × ↥S => v.2.2.val) he
  letI : ExplicitDisjoint T := by
    constructor
    · intro p x y p' ha hb
      obtain ⟨i, hi, _, fi, gi, hi'⟩ := decode ha
      obtain ⟨j, hj, _, fj, gj, hj'⟩ := decode hb
      have hij := hgh hi hj (Prod.ext (gi.trans gj.symm) (hi'.trans hj'.symm))
      exact Subtype.ext (fi.symm.trans (hij ▸ fj))
    · intro p x y x' ha hb
      obtain ⟨i, hi, _, fi, gi, hi'⟩ := decode ha
      obtain ⟨j, hj, _, fj, gj, hj'⟩ := decode hb
      have hij := hfh hi hj (Prod.ext (fi.trans fj.symm) (hi'.trans hj'.symm))
      exact Subtype.ext (gi.symm.trans (hij ▸ gj))
    · intro p x y y' ha hb
      obtain ⟨i, hi, _, fi, gi, hi'⟩ := decode ha
      obtain ⟨j, hj, _, fj, gj, hj'⟩ := decode hb
      have hij := hfg hi hj (Prod.ext (fi.trans fj.symm) (gi.trans gj.symm))
      exact Subtype.ext (hi'.symm.trans (hij ▸ hj'))
  have hTcard : T.card = selected.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).1
    have hj' := (Finset.mem_filter.mp hj).1
    apply hgh hi' hj'
    refine Prod.ext ?_ ?_
    · simpa [enc, lift_val (hends i hi').1, lift_val (hends j hj').1] using
        congrArg (fun v : ↥S × ↥S × ↥S => v.2.1.val) he
    · simpa [enc, lift_val (hends i hi').2, lift_val (hends j hj').2] using
        congrArg (fun v : ↥S × ↥S × ↥S => v.2.2.val) he
  have hmass : B.card * D ≤ T.card := by
    rw [hTcard, ← Finset.sum_card_fiberwise_eq_card_filter I B f]
    simpa using Finset.sum_le_sum hdeg
  have hI : I.card ≤ S.card ^ 2 := by
    calc
      I.card ≤ (S ×ˢ S).card :=
        Finset.card_le_card_of_injOn (fun i => (g i, h i))
          (fun i hi => Finset.mem_product.mpr (hends i hi)) hgh
      _ = S.card ^ 2 := by simp [pow_two]
  have hTupper : T.card ≤ S.card ^ 2 := by
    rw [hTcard]
    exact (Finset.card_filter_le _ _).trans hI
  have hfar : (graph T).FarFromTriangleFree ε := by
    apply farFromTriangleFree
    simp only [Fintype.card_coe, Nat.cast_pow, Nat.cast_add]
    change ε * (s + s + s) ^ 2 ≤ (T.card : ℝ)
    have hm : (B.card : ℝ) * D ≤ (T.card : ℝ) := by exact_mod_cast hmass
    dsimp [ε]
    nlinarith [hdense.trans hm]
  have hlarge : δ * (s + s + s) ^ 3 ≤ ((graph T).cliqueFinset 3).card := by
    simpa only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add, ← add_assoc] using
      hfar.le_card_cliqueFinset
  let extra (p : α) := I.filter (fun i => f i ≠ p ∧
    (∃ j ∈ I, f j = p ∧ g j = g i) ∧ (∃ k ∈ I, f k = p ∧ h k = h i))
  change ∃ p ∈ B, δ * s ^ 2 ≤ (extra p).card
  by_contra! hsmall
  let fromExtra (pi : Sigma fun _ : α => ι) : Finset (↥S ⊕ ↥S ⊕ ↥S) :=
    toTriangle (lift pi.1, lift (g pi.2), lift (h pi.2))
  have hcover : (graph T).cliqueFinset 3 ⊆ T.map toTriangle ∪ (B.sigma extra).image fromExtra := by
    intro triangle ht
    obtain ⟨v, w, z, hvw, hvz, hwz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)
    obtain ⟨p, x, y, he, hpx, hpy, hxy⟩ := graph_triple hvw hvz hwz
    by_cases hpt : (p, x, y) ∈ T
    · apply Finset.mem_union_left
      exact Finset.mem_map.mpr ⟨(p, x, y), hpt, he⟩
    · obtain ⟨y', hy'⟩ := Graph.in₀₁_iff.mp hpx
      obtain ⟨x', hx'⟩ := Graph.in₀₂_iff.mp hpy
      obtain ⟨p', hp'⟩ := Graph.in₁₂_iff.mp hxy
      obtain ⟨j, hj, hjB, fj, gj, _⟩ := decode hy'
      obtain ⟨k, hk, _, fk, _, hk'⟩ := decode hx'
      obtain ⟨i, hi, _, fi, gi, hi'⟩ := decode hp'
      have hpB : p.val ∈ B := fj ▸ hjB
      have hne : f i ≠ p.val := by
        intro e
        have he' : p' = p := Subtype.ext (fi.symm.trans e)
        exact hpt (he' ▸ hp')
      have hmem : i ∈ extra p.val :=
        Finset.mem_filter.mpr ⟨hi, hne, ⟨j, hj, fj, gj.trans gi.symm⟩, ⟨k, hk, fk, hk'.trans hi'.symm⟩⟩
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨⟨p.val, i⟩, Finset.mem_sigma.mpr ⟨hpB, hmem⟩, ?_⟩
      have hex : (lift p.val, lift (g i), lift (h i)) = (p, x, y) :=
        Prod.ext (Subtype.ext (lift_val p.property)) (Prod.ext
          (Subtype.ext ((lift_val (hends i hi).1).trans gi))
          (Subtype.ext ((lift_val (hends i hi).2).trans hi')))
      change toTriangle (lift p.val, lift (g i), lift (h i)) = _
      rw [hex]
      exact he
  have hcount : ((graph T).cliqueFinset 3).card ≤ T.card + ∑ p ∈ B, (extra p).card := by
    calc
      _ ≤ (T.map toTriangle ∪ (B.sigma extra).image fromExtra).card := Finset.card_le_card hcover
      _ ≤ (T.map toTriangle).card + ((B.sigma extra).image fromExtra).card := Finset.card_union_le _ _
      _ ≤ T.card + ∑ p ∈ B, (extra p).card := by
        rw [Finset.card_map, ← Finset.card_sigma]
        gcongr
        exact Finset.card_image_le
  have hextra : (∑ p ∈ B, ((extra p).card : ℝ)) ≤ δ * s ^ 3 := by
    calc
      _ ≤ ∑ _ ∈ B, δ * s ^ 2 := Finset.sum_le_sum (fun p hp => (hsmall p hp).le)
      _ = (B.card : ℝ) * (δ * s ^ 2) := by simp
      _ ≤ s * (δ * s ^ 2) := by
        gcongr
        dsimp [s]
        exact_mod_cast Finset.card_le_card hBS
      _ = δ * s ^ 3 := by ring
  have hbound : (1 / δ : ℝ) < s := by
    have hh : (⌈1 / δ⌉₊ : ℝ) + 1 ≤ s := by
      dsimp [s]
      exact_mod_cast hsize
    linarith [Nat.le_ceil (1 / δ : ℝ)]
  have hscale : s ^ 2 < δ * s ^ 3 := by
    have hh := (div_lt_iff₀ hδ).mp hbound
    calc
      s ^ 2 = 1 * s ^ 2 := by ring
      _ < (s * δ) * s ^ 2 := mul_lt_mul_of_pos_right hh (by positivity)
      _ = δ * s ^ 3 := by ring
  have ht' : (T.card : ℝ) ≤ s ^ 2 := by
    dsimp [s]
    exact_mod_cast hTupper
  have hcount' : (((graph T).cliqueFinset 3).card : ℝ) ≤
      (T.card : ℝ) + ∑ p ∈ B, ((extra p).card : ℝ) := by exact_mod_cast hcount
  nlinarith [mul_pos hδ (pow_pos hs 3)]
