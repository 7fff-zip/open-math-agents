import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4

/-! Localization of four-point lines and a bound on common secants of separated pairs. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1

open scoped Classical

/-- Choose an affine chart avoiding the points, then a horizontal coordinate
separating their images. Each selected projective line becomes a distinct
slope-intercept pair. -/
def H1 : Prop :=
  ∀ V W : Finset (Fin 3 → ℝ),
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
    (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    ∃ P L : Finset (ℝ × ℝ), P.card = V.card ∧ L.card = W.card ∧
      Set.InjOn Prod.fst (P : Set (ℝ × ℝ)) ∧
      (∀ m b : ℝ, (P.filter (fun p => p.2 = m * p.1 + b)).card ≤ 4) ∧
      ∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4

/-- Localization by horizontal rank. Partition into boundedly many consecutive
blocks. Lines hitting a block twice consume a distinct within-block pair,
and pigeonholing the remaining lines gives four ordered blocks. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ P L : Finset (ℝ × ℝ), N ≤ P.card →
      Set.InjOn Prod.fst (P : Set (ℝ × ℝ)) →
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      ε * (P.card : ℝ) ^ 2 < L.card →
      ∃ A : Fin 4 → Finset (ℝ × ℝ), (∀ i, A i ⊆ P) ∧
        (∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p.1 < q.1) ∧
        δ * (P.card : ℝ) ^ 2 <
          (L.filter (fun l => ∀ i, ∃ p ∈ A i, p.2 = l.1 * p.1 + l.2)).card

/-- In four horizontally separated point sets with at most four points per
line, count common slope-intercept pairs. In the dual plane these are
fourfold concurrences, one line from each of four disjoint slope ranges. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Fin 4 → Finset (ℝ × ℝ),
      (Finset.univ.biUnion A).card ≤ n →
      Set.InjOn Prod.fst (Finset.univ.biUnion A : Set (ℝ × ℝ)) →
      (∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p.1 < q.1) →
      (∀ m b : ℝ,
        ((Finset.univ.biUnion A).filter (fun p => p.2 = m * p.1 + b)).card ≤ 4) →
      let secant := fun (p q : ℝ × ℝ) =>
        let m := (q.2 - p.2) / (q.1 - p.1)
        (m, p.2 - m * p.1)
      ((Finset.image₂ secant (A 0) (A 1) ∩
        Finset.image₂ secant (A 2) (A 3)).card : ℝ) ≤ δ * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R9_H2_R4.H3 := by
  intro chart localize sparse ε hε
  obtain ⟨δ, hδ, N, extract⟩ := localize ε hε
  obtain ⟨M, bound⟩ := sparse δ hδ
  refine ⟨max N M, ?_⟩
  intro V W hn hv hi hf hw hj _
  obtain ⟨P, L, hp, hl, hx, hcap, hfour⟩ := chart V W hv hi hf hw hj
  rw [← hp, ← hl]
  rw [← hp] at hn
  by_contra! hdense
  obtain ⟨A, hsub, hord, hmany⟩ :=
    extract P L ((le_max_left _ _).trans hn) hx hfour hdense
  have hU : Finset.univ.biUnion A ⊆ P :=
    Finset.biUnion_subset.mpr fun i _ => hsub i
  let T := L.filter (fun l => ∀ i, ∃ p ∈ A i, p.2 = l.1 * p.1 + l.2)
  let secant := fun (p q : ℝ × ℝ) =>
    let m := (q.2 - p.2) / (q.1 - p.1)
    (m, p.2 - m * p.1)
  have secants (l : ℝ × ℝ) (hlT : l ∈ T) (i j : Fin 4) (hij : i < j) :
      l ∈ Finset.image₂ secant (A i) (A j) := by
    have hits := (Finset.mem_filter.mp hlT).2
    obtain ⟨p, hpA, hpL⟩ := hits i
    obtain ⟨q, hqA, hqL⟩ := hits j
    have hne := sub_ne_zero.mpr (hord i j hij p hpA q hqA).ne'
    have hm : (q.2 - p.2) / (q.1 - p.1) = l.1 := by
      apply (div_eq_iff hne).2
      rw [hpL, hqL]
      ring
    apply Finset.mem_image₂.mpr
    refine ⟨p, hpA, q, hqA, ?_⟩
    apply Prod.ext
    · exact hm
    · change p.2 - ((q.2 - p.2) / (q.1 - p.1)) * p.1 = l.2
      rw [hm, hpL]
      ring
  have inc : T ⊆ Finset.image₂ secant (A 0) (A 1) ∩ Finset.image₂ secant (A 2) (A 3) :=
    fun _ hlT => Finset.mem_inter.mpr
      ⟨secants _ hlT 0 1 (by decide), secants _ hlT 2 3 (by decide)⟩
  have hsmall := bound P.card ((le_max_right _ _).trans hn) A
    (Finset.card_le_card hU) (hx.mono hU) hord
    (fun m b => (Finset.card_le_card (Finset.filter_subset_filter _ hU)).trans (hcap m b))
  exact (not_lt_of_ge ((Nat.cast_le.mpr (Finset.card_le_card inc)).trans hsmall)) hmany

end OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1
