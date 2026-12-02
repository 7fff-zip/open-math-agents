import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2
import Mathlib

namespace OMA.McMullenH3

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio
open MeasureTheory Module

/-- The affine span of `d` points of `ℝ^d` is a proper affine subspace. -/
theorem span_ne_top {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (t : Finset (Fin n)) (ht : t.card = d) :
    affineSpan ℝ (x '' (t : Set (Fin n))) ≠ ⊤ := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : t = ∅ := Finset.card_eq_zero.mp ht
    subst this
    simp
  · intro htop
    have h1 := finrank_vectorSpan_image_finset_le ℝ x t (n := d - 1) (by omega)
    rw [Finset.coe_image, ← direction_affineSpan, htop, AffineSubspace.direction_top,
      finrank_top, Module.finrank_fin_fun] at h1
    omega

/-- Some point of `ℝ^d` avoids every affine span of `d` of the given points. -/
theorem exists_avoid {d n : ℕ} (x : Fin n → (Fin d → ℝ)) :
    ∃ y : Fin d → ℝ, ∀ t : Finset (Fin n), t.card = d →
      y ∉ affineSpan ℝ (x '' (t : Set (Fin n))) := by
  classical
  have := isAddHaarMeasure_volume_pi (Fin d)
  let T : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard d
  have hnull : volume (⋃ t ∈ (T : Set (Finset (Fin n))),
      (affineSpan ℝ (x '' (t : Set (Fin n))) : Set (Fin d → ℝ))) = 0 := by
    rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
    intro t ht
    have hc : t.card = d := (Finset.mem_powersetCard.mp ht).2
    exact Measure.addHaar_affineSubspace _ _ (span_ne_top x t hc)
  by_contra hne
  have hall : (⋃ t ∈ (T : Set (Finset (Fin n))),
      (affineSpan ℝ (x '' (t : Set (Fin n))) : Set (Fin d → ℝ))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : ∃ t : Finset (Fin n), t.card = d ∧ z ∈ affineSpan ℝ (x '' (t : Set (Fin n))) := by
      by_contra h
      apply hne
      refine ⟨z, fun t ht hmem => h ⟨t, ht, hmem⟩⟩
    obtain ⟨t, ht, hmem⟩ := hz
    simp only [Set.mem_iUnion]
    refine ⟨t, ?_, hmem⟩
    simp [T, Finset.mem_powersetCard, ht]
  rw [hall, Measure.measure_univ_eq_zero] at hnull
  exact (NeZero.ne (volume : Measure (Fin d → ℝ))) hnull

/-- The cardinality of `s` splits into the points of `Fin n` and possibly the last point. -/
theorem card_split {n : ℕ} (s : Finset (Fin (n + 1))) :
    s.card = (Finset.univ.filter (fun j : Fin n => j.castSucc ∈ s)).card +
      (if Fin.last n ∈ s then 1 else 0) := by
  classical
  have h1 : s.card = (Finset.univ.filter (fun i : Fin (n + 1) => i ∈ s)).card := by
    congr 1; ext i; simp
  rw [h1, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

end OMA.McMullenH3

theorem OMA.solution :
    OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H3 := by
  intro d n hn x hx
  classical
  obtain ⟨y, hy⟩ := OMA.McMullenH3.exists_avoid x
  set x' : Fin (n + 1) → (Fin d → ℝ) := Fin.snoc (α := fun _ => Fin d → ℝ) x y with hx'
  have hcs : ∀ j : Fin n, x' j.castSucc = x j := fun j => by simp [hx']
  have hlast : x' (Fin.last n) = y := by simp [hx']
  refine ⟨x', ?_, hcs⟩
  intro s hs
  set t : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.castSucc ∈ s) with ht
  have hsplit := OMA.McMullenH3.card_split s
  rw [← ht, hs] at hsplit
  by_cases hl : Fin.last n ∈ s
  · rw [if_pos hl] at hsplit
    have htc : t.card = d := by omega
    obtain ⟨u, htu, -, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t)
      (show t.card ≤ d + 1 by omega) (show d + 1 ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn)
    have hne : ∀ z : {z : s // z ≠ ⟨Fin.last n, hl⟩}, (z.1.1 : Fin (n + 1)) ≠ Fin.last n :=
      fun z h => z.2 (Subtype.ext h)
    let f : {z : s // z ≠ ⟨Fin.last n, hl⟩} → u :=
      fun z => ⟨Fin.castPred z.1.1 (hne z), htu (by simp [ht, Fin.castSucc_castPred])⟩
    have hf : Function.Injective f := by
      intro a b hab
      have h1 : Fin.castPred a.1.1 (hne a) = Fin.castPred b.1.1 (hne b) := congrArg Subtype.val hab
      rw [Fin.castPred_inj] at h1
      exact Subtype.ext (Subtype.ext h1)
    have ha : AffineIndependent ℝ fun z : {z : s // z ≠ ⟨Fin.last n, hl⟩} => x' z.1.1 := by
      have h0 := (hx u hu).comp_embedding ⟨f, hf⟩
      convert h0 using 1
      funext z
      show x' z.1.1 = x (Fin.castPred z.1.1 (hne z))
      rw [← hcs, Fin.castSucc_castPred]
    have himg : (fun i : s => x' i) '' {z | z ≠ ⟨Fin.last n, hl⟩} = x '' (t : Set (Fin n)) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' : (z : Fin (n + 1)) ≠ Fin.last n := fun h => hz (Subtype.ext h)
        refine ⟨Fin.castPred z hz', by simp [ht, Fin.castSucc_castPred], ?_⟩
        rw [← hcs, Fin.castSucc_castPred]
      · rintro ⟨j, hj, rfl⟩
        have hjs : j.castSucc ∈ s := by simpa [ht] using hj
        refine ⟨⟨j.castSucc, hjs⟩, ?_, hcs j⟩
        intro h
        exact Fin.castSucc_ne_last j (congrArg Subtype.val h)
    refine AffineIndependent.affineIndependent_of_notMem_span (i := ⟨Fin.last n, hl⟩) ha ?_
    rw [himg]
    show x' (Fin.last n) ∉ _
    rw [hlast]
    exact hy t htc
  · rw [if_neg hl] at hsplit
    have htc : t.card = d + 1 := by omega
    have h0 := hx t htc
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ (by simpa using htc)] at h0
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ (by simpa using hs)]
    have hset : Set.range (fun i : s => x' i) = Set.range (fun i : t => x i) := by
      ext w
      simp only [Set.mem_range]
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        have hi' : i ≠ Fin.last n := fun h => hl (h ▸ hi)
        refine ⟨⟨Fin.castPred i hi', by simp [ht, Fin.castSucc_castPred, hi]⟩, ?_⟩
        show x (Fin.castPred i hi') = x' i
        rw [← hcs, Fin.castSucc_castPred]
      · rintro ⟨⟨j, hj⟩, rfl⟩
        exact ⟨⟨j.castSucc, by simpa [ht] using hj⟩, hcs j⟩
    rw [hset]
    exact h0
