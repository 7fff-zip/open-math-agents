import OMAReductions.R_Erdos101_erdos_101_R37
import Mathlib

-- Step Erdos101.erdos_101.R37.H1: hypothesis H1 of reduction Erdos101.erdos_101.R37
-- Credit: @Hankyone
-- Extraction of the extremal core by a potential argument. Write t(X) for the number of
-- four-point lines of X and put alpha = Theta - 2 delta. Among the subsets X of S take S'
-- maximising Phi(X) = t(X) - alpha |X|^2.
--  * Phi(S) is at least delta |S|^2, because t(S) is at least (Theta - delta) |S|^2.
--  * If S' had fewer than M points then Phi(S') would be at most |S'|^2, less than M^2, less than
--    delta |S|^2. So S' has at least M points, the upper density bound applies to it, and
--    Phi(S') is at most 3 delta |S'|^2. Hence |S|^2 is at most 3 |S'|^2.
--  * Maximality against a subset C of S' is the robust density statement.
--  * Maximality against S' minus a point p, together with the fact that a four-point line of S'
--    missing p is still a four-point line after p is removed, gives the minimum degree.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101Core

lemma lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

/-- A four-point line of `S` that misses `p` is a four-point line of `S` without `p`. -/
lemma mem_lines_erase {S : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 ((S.erase p : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, he⟩, hcard⟩ := hL
  have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
  have hmem : ∀ x : ℝ², x ∈ (S : Set ℝ²) → x ∈ L →
      x ∈ ((S.erase p : Finset ℝ²) : Set ℝ²) := by
    intro x hx hxL
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨fun h => hp (h ▸ hxL), Finset.mem_coe.mp hx⟩)
  refine ⟨⟨a, hmem a ha haL, b, hmem b hb hbL, hab, he⟩, ?_⟩
  have hinter : (L : Set ℝ²) ∩ ((S.erase p : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext x
    constructor
    · rintro ⟨hx, hxS⟩
      exact ⟨hx, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hxS))⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨hx, hmem x hxS hx⟩
  rw [hinter]
  exact hcard

/-- Removing a point destroys at most the four-point lines through it. -/
lemma lines_le_erase_add (S : Finset ℝ²) (p : ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((S.erase p : Finset ℝ²) : Set ℝ²)).ncard +
        ((lines_finite S).toFinset.filter (fun L => p ∈ L)).card := by
  rw [Set.ncard_eq_toFinset_card _ (lines_finite S),
    Set.ncard_eq_toFinset_card _ (lines_finite (S.erase p))]
  have hsub : (lines_finite S).toFinset ⊆
      (lines_finite (S.erase p)).toFinset ∪
        (lines_finite S).toFinset.filter (fun L => p ∈ L) := by
    intro L hL
    by_cases hp : p ∈ L
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hp⟩)
    · exact Finset.mem_union_left _ ((lines_finite (S.erase p)).mem_toFinset.mpr
        (mem_lines_erase ((lines_finite S).mem_toFinset.mp hL) hp))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end OMA.E101Core

open OMA.E101Core in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37.H1 := by
  intro Θ δ dp hΘ M hup S hnc hbig hdense
  obtain ⟨S', hS'mem, hmax⟩ := Finset.exists_max_image S.powerset
    (fun X : Finset ℝ² => ((linesWithPointsFor 4 (X : Set ℝ²)).ncard : ℝ) -
      (Θ - 2 * δ) * (X.card : ℝ) ^ 2) ⟨S, Finset.mem_powerset.mpr subset_rfl⟩
  have hsub : S' ⊆ S := Finset.mem_powerset.mp hS'mem
  have hmaxS := hmax S (Finset.mem_powerset.mpr subset_rfl)
  have hΦ : δ * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) -
      (Θ - 2 * δ) * (S'.card : ℝ) ^ 2 := by
    linarith
  have hM : M ≤ S'.card := by
    by_contra hlt
    push Not at hlt
    have h1 : ((linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) ≤ (S'.card : ℝ) ^ 2 := by
      exact_mod_cast OMA.R_Erdos101_erdos_101_R37.lines_le_sq S'
    have h2 : (S'.card : ℝ) ^ 2 < (M : ℝ) ^ 2 := by
      have h : (S'.card : ℝ) < (M : ℝ) := by exact_mod_cast hlt
      exact pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by norm_num)
    have h3 : 0 ≤ (Θ - 2 * δ) * (S'.card : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hnc' : NonCollinearFor 5 (S' : Set ℝ²) := hnc.subset (by exact_mod_cast hsub)
  have hupS' := hup S' hM hnc'
  refine ⟨S', hsub, ?_, ?_, ?_⟩
  · have h1 : δ * (S.card : ℝ) ^ 2 ≤ δ * (3 * (S'.card : ℝ) ^ 2) := by linarith
    have h2 := le_of_mul_le_mul_left h1 dp
    exact_mod_cast h2
  · intro p hp
    refine ⟨(lines_finite S').toFinset.filter (fun L => p ∈ L), ?_, ?_⟩
    · have hC := hmax (S'.erase p)
        (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub))
      have hpos : 1 ≤ S'.card := Finset.card_pos.mpr ⟨p, hp⟩
      have hcard : ((S'.erase p).card : ℝ) = (S'.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hp, Nat.cast_sub hpos, Nat.cast_one]
      rw [hcard] at hC
      have hdel : ((linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) ≤
          ((linesWithPointsFor 4 ((S'.erase p : Finset ℝ²) : Set ℝ²)).ncard : ℝ) +
            (((lines_finite S').toFinset.filter (fun L => p ∈ L)).card : ℝ) := by
        exact_mod_cast lines_le_erase_add S' p
      nlinarith
    · intro L hL
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hL
      exact ⟨h2, (lines_finite S').mem_toFinset.mp h1⟩
  · intro C hC
    have h := hmax C (Finset.mem_powerset.mpr (hC.trans hsub))
    linarith

