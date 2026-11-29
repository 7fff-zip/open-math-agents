import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5

/-!
A maximal packing with distinct ratios marks at most six vertices per ratio.
Deleting the triples incident to those vertices costs at most three times the
number of marked vertices times the size of the ambient point set.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- On a dense subsystem, bound the number of vertex-disjoint six-point
configurations with distinct ratios. The last three entries of a configuration
complete its three pairs to recorded triples. Repetitions within one
configuration are allowed. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ E : Finset (S × S × S), δ * (S.card : ℝ) ^ 2 ≤ E.card →
      (E : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ E, (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ U ⊆ E, ρ * (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) ∧
        let t := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
        let ratio := fun f : Fin 6 → S =>
          (1 - t (f 0) (f 4) (f 2)) *
          (t (f 0) (f 1) (f 3) / (1 - t (f 0) (f 1) (f 3))) / t (f 5) (f 1) (f 2)
        ∀ R : Finset (Fin 6 → S),
          (∀ f ∈ R, (f 0, f 1, f 3) ∈ U ∧ (f 0, f 4, f 2) ∈ U ∧ (f 5, f 1, f 2) ∈ U) →
          (R : Set (Fin 6 → S)).Pairwise (fun f g => Disjoint (Finset.univ.image f) (Finset.univ.image g)) →
          (R : Set (Fin 6 → S)).InjOn ratio → R.card ≤ k

/-- A maximal collection with disjoint supports and distinct colors gives a
vertex cover for all configurations whose colors are absent from the collection. -/
def H2 : Prop :=
  ∀ (I V : Type) (D : Finset I) (support : I → Finset V) (color : I → ℝ) (s k : ℕ),
    (∀ i ∈ D, (support i).card ≤ s) →
    (∀ R ⊆ D, (R : Set I).Pairwise (fun i j => Disjoint (support i) (support j)) →
      (R : Set I).InjOn color → R.card ≤ k) →
    ∃ B : Finset V, B.card ≤ s * k ∧ ∃ C : Finset ℝ, C.card ≤ k ∧
      ∀ i ∈ D, Disjoint (support i) B → color i ∈ C

section

private lemma filter_card_bound {I V : Type} [Fintype V] [DecidableEq V] (U : Finset I)
    (p q : I → V) (B : Finset V) (hinj : (U : Set I).InjOn (fun e => (p e, q e))) :
    (U.filter fun e => p e ∈ B).card ≤ B.card * Fintype.card V := by
  calc
    _ ≤ (B ×ˢ (Finset.univ : Finset V)).card := by
      apply Finset.card_le_card_of_injOn (fun e => (p e, q e))
      · intro e he
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2, Finset.mem_univ _⟩
      · exact hinj.mono (Finset.filter_subset _ _)
    _ = _ := by simp

private lemma deletion_bound {V : Type} [Fintype V] [DecidableEq V] (U : Finset (V × V × V))
    (hU : ExplicitDisjoint U) (B : Finset V) :
    U.card ≤ (U.filter fun e => e.1 ∉ B ∧ e.2.1 ∉ B ∧ e.2.2 ∉ B).card +
      3 * (B.card * Fintype.card V) := by
  let P := fun e : V × V × V => e.1
  let Q := fun e : V × V × V => e.2.1
  let W := fun e : V × V × V => e.2.2
  have hpq : (U : Set _).InjOn (fun e => (P e, Q e)) := by
    rintro ⟨x,y,z⟩ he ⟨x',y',z'⟩ hf h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [hU.inj₂ he hf]
  have hqp : (U : Set _).InjOn (fun e => (Q e, P e)) := by
    intro e he f hf h
    apply hpq he hf
    exact congrArg Prod.swap h
  have hwp : (U : Set _).InjOn (fun e => (W e, P e)) := by
    rintro ⟨x,y,z⟩ he ⟨x',y',z'⟩ hf h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [hU.inj₁ he hf]
  let T := U.filter fun e => P e ∉ B ∧ Q e ∉ B ∧ W e ∉ B
  let X := U.filter fun e => P e ∈ B
  let Y := U.filter fun e => Q e ∈ B
  let Z := U.filter fun e => W e ∈ B
  have hsub : U ⊆ T ∪ X ∪ Y ∪ Z := by
    intro e he
    simp only [T, X, Y, Z, Finset.mem_union, Finset.mem_filter, he, true_and]
    tauto
  have hx : X.card ≤ _ := filter_card_bound U P Q B hpq
  have hy : Y.card ≤ _ := filter_card_bound U Q P B hqp
  have hz : Z.card ≤ _ := filter_card_bound U W P B hwp
  change U.card ≤ T.card + _
  have := Finset.card_le_card hsub
  have := Finset.card_union_le (T ∪ X ∪ Y) Z
  have := Finset.card_union_le (T ∪ X) Y
  have := Finset.card_union_le T X
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R5.H2 := by
  intro packing cover δ hδ
  obtain ⟨k, ρ, hρ, N, hN⟩ := packing δ hδ
  obtain ⟨M, hM⟩ := exists_nat_ge (36 * (k : ℝ) / ρ)
  refine ⟨k, ρ / 2, by positivity, max N M, ?_⟩
  intro S hsize hfive E hED hcard hinj hord a b d hpos hw
  let t := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
  have coeff (x y z : S) (he : (x,y,z) ∈ E) :
      (b y z : ℝ) = t x y z ∧ (a x z : ℝ) = 1 - t x y z := by
    obtain ⟨hs, hv, _⟩ := hw (x,y,z) he
    have hv₀ := congrArg (fun p : ℝ² => p 0) hv
    change (a x z : ℝ) * (x : ℝ²) 0 + (b y z : ℝ) * (y : ℝ²) 0 = (z : ℝ²) 0 at hv₀
    change (a x z : ℝ) + (b y z : ℝ) = 1 at hs
    have ho := hord (x,y,z) he
    have hxy := lt_trans ho.1 ho.2.1
    have hb : (b y z : ℝ) = t x y z := by
      apply (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hxy))).mpr
      linear_combination hv₀ - (x : ℝ²) 0 * hs
    exact ⟨hb, by linarith only [hs, hb]⟩
  have hline (e : S × S × S) (he : e ∈ E) :
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    obtain ⟨hs, hv, _⟩ := hw e he
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(b e.2.1 e.2.2 : ℝ), ?_⟩
    rwa [AffineMap.lineMap_apply_module, show 1 - (b e.2.1 e.2.2 : ℝ) = (a e.1 e.2.2 : ℝ) by linarith only [hs]]
  obtain ⟨U, hUE, hdense, hpack⟩ := hN S ((le_max_left ..).trans hsize) hfive E hcard hinj
    (fun e he => ⟨(hord e he).1, (hord e he).2.1, hline e he, (hord e he).2.2⟩)
  let D := Finset.univ.filter fun f : Fin 6 → S =>
    (f 0, f 1, f 3) ∈ U ∧ (f 0, f 4, f 2) ∈ U ∧ (f 5, f 1, f 2) ∈ U
  let support := fun f : Fin 6 → S => Finset.univ.image f
  let color := fun f : Fin 6 → S => (1 - t (f 0) (f 4) (f 2)) *
    (t (f 0) (f 1) (f 3) / (1 - t (f 0) (f 1) (f 3))) / t (f 5) (f 1) (f 2)
  obtain ⟨B, hB, C, hC, hcover⟩ := cover _ _ D support color 6 k
    (fun f _ => Finset.card_image_le.trans (by simp))
    (fun R hR => hpack R (fun f hf => (Finset.mem_filter.mp (hR hf)).2))
  let T := U.filter fun e => e.1 ∉ B ∧ e.2.1 ∉ B ∧ e.2.2 ∉ B
  have edU : ExplicitDisjoint U :=
    ⟨fun _ _ _ _ he hf => hED.inj₀ (hUE he) (hUE hf), fun _ _ _ _ he hf => hED.inj₁ (hUE he) (hUE hf),
     fun _ _ _ _ he hf => hED.inj₂ (hUE he) (hUE hf)⟩
  have hloss : U.card ≤ T.card + 3 * (B.card * S.card) := by
    simpa only [T, Fintype.card_coe] using deletion_bound U edU B
  have hsize' : (M : ℝ) ≤ S.card := by exact_mod_cast (le_max_right N M).trans hsize
  have hk := (div_le_iff₀ hρ).mp (hM.trans hsize')
  have hB' : (B.card : ℝ) ≤ 6 * (k : ℝ) := by exact_mod_cast hB
  have hloss' : (U.card : ℝ) ≤ T.card + 3 * ((B.card : ℝ) * S.card) := by exact_mod_cast hloss
  refine ⟨T, (Finset.filter_subset _ _).trans hUE, ?_, C.image Real.log,
    Finset.card_image_le.trans hC, ?_⟩
  · have hbnd : 6 * (B.card : ℝ) ≤ (S.card : ℝ) * ρ := by linarith only [hk, hB']
    nlinarith only [hdense, hloss', mul_le_mul_of_nonneg_right hbnd (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  · rintro x y z ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw'⟩
    let f : Fin 6 → S := ![x,y,z,u,v,w]
    obtain ⟨huU, hxu, hyu, huu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvU, _, hvv, hzu⟩ := Finset.mem_filter.mp hv
    obtain ⟨hwU, hww, _⟩ := Finset.mem_filter.mp hw'
    have hf : f ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU, hvU, hwU⟩
    have hdis : Disjoint (support f) B := by
      apply Finset.disjoint_left.mpr
      intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      fin_cases i <;> first | exact hxu | exact hyu | exact hzu | exact huu | exact hvv | exact hww
    refine Finset.mem_image.mpr ⟨color f, hcover f hf hdis, ?_⟩
    have hd : (d x y : ℝ) = (b y u : ℝ) / (a x u : ℝ) := by
      rw [(hw (x,y,u) (hUE huU)).2.2, Units.val_div_eq_div_val]
    change Real.log ((1 - t x v z) * (t x y u / (1 - t x y u)) / t w y z) = _
    rw [← (coeff x v z (hUE hvU)).2, ← (coeff x y u (hUE huU)).2,
      ← (coeff x y u (hUE huU)).1, ← (coeff w y z (hUE hwU)).1, ← hd,
      Real.log_div (mul_ne_zero (a x z).ne_zero (d x y).ne_zero) (b y z).ne_zero,
      Real.log_mul (a x z).ne_zero (d x y).ne_zero]

end OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1
