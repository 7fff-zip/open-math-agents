import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H1`

Maximize `|A(X)| - (|T| / (2 m)) |X|` over `X ⊆ T`, where `A(X)` is the set of lines of `A` whose
`T`-points all lie in `X`. A maximizer has minimum degree at least `|T| / (2 m)`. It keeps at
least `|A| - |T|^2 / (2 m) ≥ |T|^2 / (2 m)` lines, each a four-point line of `X`. A point's
degree is at most `|X|`, since each of its lines is `line[p, q]` for some other `q ∈ X`. This
gives `|T| ≤ 2 m |X|`.
-/

namespace OMAProofR3H2R2H2R3H2R3H1

open EuclideanGeometry
open scoped Classical

lemma line_through {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma exists_two {X : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : ((L : Set ℝ²) ∩ X).ncard = 4) :
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ p ∈ L ∧ q ∈ L := by
  have hfin : ((L : Set ℝ²) ∩ X).Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega)
  exact ⟨a, ha.2, b, hb.2, hab, ha.1, hb.1⟩

theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2.H1 := by
  intro m hm T A hA hTA
  let Aof : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun X => A.filter (fun L => ∀ p ∈ T, p ∈ L → p ∈ X)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set c : ℝ := (T.card : ℝ) / (2 * m) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : (2 * m : ℝ) * c = T.card := by rw [hc]; field_simp
  let g : Finset ℝ² → ℝ := fun X => ((Aof X).card : ℝ) - c * X.card
  obtain ⟨X, hXmem, hmax⟩ := T.powerset.exists_max_image g ⟨T, Finset.mem_powerset_self T⟩
  have hXT : X ⊆ T := Finset.mem_powerset.mp hXmem
  have hlines : ∀ L ∈ Aof X, L ∈ linesWithPointsFor 4 (X : Set ℝ²) := by
    intro L hL
    obtain ⟨hLA, hcov⟩ := Finset.mem_filter.mp hL
    have hLT := hA L hLA
    have heq : (L : Set ℝ²) ∩ (X : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe]
      constructor
      · rintro ⟨hxL, hxX⟩; exact ⟨hxL, hXT hxX⟩
      · rintro ⟨hxL, hxT⟩; exact ⟨hxL, hcov x hxT hxL⟩
    have h4 : ((L : Set ℝ²) ∩ (X : Set ℝ²)).ncard = 4 := by rw [heq]; exact hLT.2
    obtain ⟨p, hpX, q, hqX, hpq, hpL, hqL⟩ := exists_two h4
    exact ⟨⟨p, hpX, q, hqX, hpq, line_through hLT hpL hqL hpq⟩, h4⟩
  have hdeg : ∀ p ∈ X, c ≤ (((Aof X).filter (fun L => p ∈ L)).card : ℝ) := by
    intro p hp
    have hpT : p ∈ T := hXT hp
    have herase : Aof (X.erase p) = (Aof X).filter (fun L => p ∉ L) := by
      ext L
      simp only [Aof, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hA0, h⟩
        exact ⟨⟨hA0, fun q hq hqL => (h q hq hqL).2⟩, fun hpL => (h p hpT hpL).1 rfl⟩
      · rintro ⟨⟨hA0, h⟩, hpL⟩
        exact ⟨hA0, fun q hq hqL => ⟨fun hqp => hpL (hqp ▸ hqL), h q hq hqL⟩⟩
    have hsp : ((Aof X).filter (fun L => p ∈ L)).card +
        ((Aof X).filter (fun L => ¬ p ∈ L)).card = (Aof X).card :=
      Finset.card_filter_add_card_filter_not _
    have hmem : X.erase p ∈ T.powerset :=
      Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hXT)
    have h1 : g (X.erase p) ≤ g X := hmax _ hmem
    simp only [g, herase] at h1
    have hcardE : ((X.erase p).card : ℝ) + 1 = X.card := by
      exact_mod_cast Finset.card_erase_add_one hp
    have hspR : (((Aof X).filter (fun L => p ∈ L)).card : ℝ) +
        (((Aof X).filter (fun L => ¬ p ∈ L)).card : ℝ) = (Aof X).card := by
      exact_mod_cast hsp
    nlinarith
  have hsize : (T.card : ℝ) ^ 2 ≤ (2 * m : ℝ) * (Aof X).card := by
    have hAT : Aof T = A := by
      apply Finset.filter_true_of_mem
      intro L _ p hp _; exact hp
    have h1 : g T ≤ g X := hmax T (Finset.mem_powerset_self T)
    simp only [g, hAT] at h1
    have hXc : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    have hTA' : ((T.card ^ 2 : ℕ) : ℝ) ≤ ((m * A.card : ℕ) : ℝ) := by exact_mod_cast hTA
    push_cast at hTA'
    have hTnn : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    have k1 : (2 * m : ℝ) * (A.card - c * T.card) ≤ (2 * m : ℝ) * (Aof X).card := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hc0 hXc]
    have k2 : (2 * m : ℝ) * (c * T.card) = (T.card : ℝ) * T.card := by
      rw [← mul_assoc, hc2]
    nlinarith
  refine ⟨X, Aof X, hXT, Finset.filter_subset _ _, ?_, ?_, hlines, ?_⟩
  · -- |T| ≤ 2 m |X|
    rcases X.eq_empty_or_nonempty with hX | ⟨p, hp⟩
    · have hA0 : (Aof X).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro L hL
        have hl := hlines L hL
        obtain ⟨⟨q, hq, _⟩, _⟩ := hl
        rw [hX] at hq; simp at hq
      rw [hA0] at hsize
      have : (T.card : ℝ) ^ 2 ≤ 0 := by simpa using hsize
      have hT0 : (T.card : ℝ) = 0 := by nlinarith [sq_nonneg (T.card : ℝ)]
      have : T.card = 0 := by exact_mod_cast hT0
      omega
    · have hsub : (Aof X).filter (fun L => p ∈ L) ⊆ X.image (fun q => line[ℝ, p, q]) := by
        intro L hL
        obtain ⟨hLX, hpL⟩ := Finset.mem_filter.mp hL
        have hl := hlines L hLX
        obtain ⟨a, haX, b, hbX, hab, haL, hbL⟩ := exists_two hl.2
        by_cases hpa : p = a
        · subst hpa
          exact Finset.mem_image.mpr ⟨b, hbX, line_through hl haL hbL hab⟩
        · exact Finset.mem_image.mpr ⟨a, haX, line_through hl hpL haL hpa⟩
      have hdl : ((Aof X).filter (fun L => p ∈ L)).card ≤ X.card :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      have hdR : (((Aof X).filter (fun L => p ∈ L)).card : ℝ) ≤ X.card := by exact_mod_cast hdl
      have h := hdeg p hp
      have : (T.card : ℝ) ≤ (2 * m : ℝ) * X.card := by
        rw [← hc2]; exact mul_le_mul_of_nonneg_left (h.trans hdR) (by positivity)
      exact_mod_cast this
  · exact_mod_cast hsize
  · intro p hp
    have : (T.card : ℝ) ≤ (2 * m : ℝ) * (((Aof X).filter (fun L => p ∈ L)).card : ℝ) := by
      rw [← hc2]; exact mul_le_mul_of_nonneg_left (hdeg p hp) (by positivity)
    exact_mod_cast this

end OMAProofR3H2R2H2R3H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2.H1 := OMAProofR3H2R2H2R3H2R3H1.main
