import OMAReductions.R_Erdos101_erdos_101_R10_H2_R2

/-!
# Algebraic curve capture for a rainbow four-point line configuration

The stereographic chart preserves the part sizes, line incidences, and point degrees.
The inverse incidence hypothesis supplies a bounded-degree curve carrying a quadratic
number of the selected lines. Restricting the point set to this curve preserves all four
points of every captured line, so the bounded-degree theorem forces a five-point line.
-/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1

open scoped Classical
open MvPolynomial
open OMA.R_Erdos101_erdos_101_R10_H2_R2 (stereo_chart_inj)

/-- An inverse incidence statement for regular rainbow configurations. A bounded-degree
curve must contain all four points of a positive proportion of the chosen lines. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (P : Finset (Fin 2 → ℝ)) (A : Fin 4 → Finset (Fin 2 → ℝ))
      (L : Finset (Fin 3 → ℝ)),
      let onLine := fun (l : Fin 3 → ℝ) (p : Fin 2 → ℝ) =>
        l 0 * p 0 + l 1 * p 1 + l 2 = 0
      let canonical := fun l : Fin 3 → ℝ =>
        l 0 ^ 2 + l 1 ^ 2 = 1 ∧ (0 < l 0 ∨ (l 0 = 0 ∧ 0 < l 1))
      N ≤ P.card →
      P = Finset.univ.biUnion A →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i, η * (P.card : ℝ) ≤ (A i).card) →
      (∀ l, canonical l → (P.filter (onLine l)).card ≤ 4) →
      (∀ l ∈ L, canonical l ∧ ∀ i, ((A i).filter (onLine l)).card = 1) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤ (L.filter fun l => onLine l p).card) →
      η * (P.card : ℝ) ^ 2 ≤ L.card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        δ * (P.card : ℝ) ^ 2 ≤
          (L.filter fun l => ∀ p ∈ P, onLine l p → eval p F = 0).card

/-- The bounded-degree four-in-a-line theorem of Elekes and Szabó
(On Triple Lines and Cubic Curves, Theorem 4.3), in its quadratic-density form.
The parameter m is an upper bound for the number of points. -/
def H2 : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ,
    ∀ (m : ℕ) (Q : Finset (Fin 2 → ℝ)) (L : Finset (Fin 3 → ℝ))
      (F : MvPolynomial (Fin 2) ℝ),
      let onLine := fun (l : Fin 3 → ℝ) (p : Fin 2 → ℝ) =>
        l 0 * p 0 + l 1 * p 1 + l 2 = 0
      let canonical := fun l : Fin 3 → ℝ =>
        l 0 ^ 2 + l 1 ^ 2 = 1 ∧ (0 < l 0 ∨ (l 0 = 0 ∧ 0 < l 1))
      N ≤ m → Q.card ≤ m → F ≠ 0 → F.totalDegree ≤ d →
      (∀ p ∈ Q, eval p F = 0) →
      (∀ l ∈ L, canonical l ∧ (Q.filter (onLine l)).card = 4) →
      δ * (m : ℝ) ^ 2 ≤ L.card →
      ∃ l, canonical l ∧ 5 ≤ (Q.filter (onLine l)).card

private lemma chart_incidence {u l : Fin 3 → ℝ} (hu : u 2 < 1) :
    l 0 * (u 0 / (1 - u 2)) + l 1 * (u 1 / (1 - u 2)) + l 2 = 0 ↔
      l 0 * u 0 + l 1 * u 1 + l 2 * (1 - u 2) = 0 := by
  have hd : 1 - u 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu)
  constructor
  · intro h
    field_simp [hd] at h
    linarith
  · intro h
    field_simp [hd]
    linarith

private lemma card_four_of_rainbow {α : Type*} [DecidableEq α]
    (A : Fin 4 → Finset α) (P : Finset α) (onLine : α → Prop)
    [DecidablePred onLine]
    (hcover : P = Finset.univ.biUnion A)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hrainbow : ∀ i, ((A i).filter onLine).card = 1) :
    (P.filter onLine).card = 4 := by
  have heq : P.filter onLine = Finset.univ.biUnion (fun i => (A i).filter onLine) := by
    ext p
    simp [hcover, and_comm]
  rw [heq, Finset.card_biUnion]
  · simp [hrainbow]
  · intro i _ j _ hij
    exact (hdisj i j hij).mono (Finset.filter_subset ..) (Finset.filter_subset ..)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R2.H2 := by
  intro hExtract hCurve η hη
  obtain ⟨d, δ, hδ, N₁, hExtract⟩ := hExtract η hη
  obtain ⟨N₂, hCurve⟩ := hCurve d δ hδ
  refine ⟨max N₁ N₂, ?_⟩
  intro U0 U1 U2 U3 C W hN hd01 hd02 hd03 hd12 hd13 hd23 hSphere hFive
    _ hU0 hU1 hU2 hU3 hC hDegree _
  by_contra! hDense
  let stereo : (Fin 3 → ℝ) → (Fin 2 → ℝ) :=
    fun u => ![u 0 / (1 - u 2), u 1 / (1 - u 2)]
  let P := W.image stereo
  let U : Fin 4 → Finset (Fin 3 → ℝ) := ![U0, U1, U2, U3]
  let A := fun i => (U i).image stereo
  let onLine := fun (l : Fin 3 → ℝ) (p : Fin 2 → ℝ) =>
    l 0 * p 0 + l 1 * p 1 + l 2 = 0
  let onSphere := fun (l u : Fin 3 → ℝ) =>
    l 0 * u 0 + l 1 * u 1 + l 2 * (1 - u 2) = 0
  let canonical := fun l : Fin 3 → ℝ =>
    l 0 ^ 2 + l 1 ^ 2 = 1 ∧ (0 < l 0 ∨ (l 0 = 0 ∧ 0 < l 1))
  have hUcover : W = Finset.univ.biUnion U := by
    ext u
    simp [W, Finset.mem_biUnion, Fin.exists_fin_succ, U]
  have hUsub (i : Fin 4) : U i ⊆ W := by
    intro u hu
    rw [hUcover]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩
  have hStereo : Set.InjOn stereo (W : Set (Fin 3 → ℝ)) :=
    fun _ hu _ hv heq => stereo_chart_inj (hSphere _ hu) (hSphere _ hv) heq
  have hPcard : P.card = W.card := Finset.card_image_of_injOn hStereo
  have hInc (l u : Fin 3 → ℝ) (hu : u ∈ W) :
      onLine l (stereo u) ↔ onSphere l u := chart_incidence (hSphere u hu).2
  have hFilter (V : Finset (Fin 3 → ℝ)) (hVW : V ⊆ W) (l : Fin 3 → ℝ) :
      ((V.image stereo).filter (onLine l)).card = (V.filter (onSphere l)).card := by
    have heq : (V.image stereo).filter (onLine l) = (V.filter (onSphere l)).image stereo := by
      ext p
      constructor
      · intro hp
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨hu, (hInc l u (hVW hu)).mp (Finset.mem_filter.mp hp).2⟩, rfl⟩
      · intro hp
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨huV, hul⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem stereo huV, (hInc l u (hVW huV)).mpr hul⟩
    rw [heq, Finset.card_image_of_injOn]
    exact hStereo.mono (fun _ hu => hVW (Finset.mem_filter.mp hu).1)
  have hAcover : P = Finset.univ.biUnion A := by
    ext p
    simp only [P, Finset.mem_image, hUcover, Finset.mem_biUnion, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨u, ⟨i, hi⟩, rfl⟩
      exact ⟨i, u, hi, rfl⟩
    · rintro ⟨i, u, hi, rfl⟩
      exact ⟨u, ⟨i, hi⟩, rfl⟩
  have hUdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | contradiction
    | exact hd01
    | exact hd02
    | exact hd03
    | exact hd12
    | exact hd13
    | exact hd23
    | exact hd01.symm
    | exact hd02.symm
    | exact hd03.symm
    | exact hd12.symm
    | exact hd13.symm
    | exact hd23.symm
  have hAdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hq
    have huv := hStereo (hUsub j hv) (hUsub i hu) heq
    subst v
    exact Finset.disjoint_left.mp (hUdisj i j hij) hu hv
  have hAsize (i : Fin 4) : η * (P.card : ℝ) ≤ (A i).card := by
    change η * (P.card : ℝ) ≤ ((U i).image stereo).card
    rw [hPcard, Finset.card_image_of_injOn (hStereo.mono (hUsub i))]
    fin_cases i <;> assumption
  have hPfive (l : Fin 3 → ℝ) (hl : canonical l) : (P.filter (onLine l)).card ≤ 4 := by
    rw [hFilter W (Finset.Subset.refl W) l]
    exact hFive l hl
  have hArainbow (l : Fin 3 → ℝ) (hl : l ∈ C) :
      canonical l ∧ ∀ i, ((A i).filter (onLine l)).card = 1 := by
    obtain ⟨hcanon, h0, h1, h2, h3⟩ := hC l hl
    refine ⟨hcanon, fun i => ?_⟩
    change (((U i).image stereo).filter (onLine l)).card = 1
    rw [hFilter (U i) (hUsub i) l]
    fin_cases i <;> assumption
  have hPdegree (p : Fin 2 → ℝ) (hp : p ∈ P) :
      η * (P.card : ℝ) ≤ (C.filter fun l => onLine l p).card := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    have heq : (C.filter fun l => onLine l (stereo u)) = C.filter (fun l => onSphere l u) := by
      ext l
      simp only [Finset.mem_filter, hInc l u hu]
    rw [hPcard, heq]
    exact hDegree u hu
  have hN₁ : N₁ ≤ P.card := by rw [hPcard]; exact (le_max_left ..).trans hN
  have hN₂ : N₂ ≤ P.card := by rw [hPcard]; exact (le_max_right ..).trans hN
  obtain ⟨F, hF, hFd, hCapture⟩ := hExtract P A C hN₁ hAcover hAdisj hAsize hPfive
    hArainbow hPdegree (by rwa [hPcard])
  let Q := P.filter (fun p => eval p F = 0)
  let L := C.filter (fun l => ∀ p ∈ P, onLine l p → eval p F = 0)
  have hL (l : Fin 3 → ℝ) (hl : l ∈ L) :
      canonical l ∧ (Q.filter (onLine l)).card = 4 := by
    obtain ⟨hlC, hlF⟩ := Finset.mem_filter.mp hl
    obtain ⟨hlCanon, hlRainbow⟩ := hArainbow l hlC
    have heq : Q.filter (onLine l) = P.filter (onLine l) := by
      ext p
      simp only [Q, Finset.mem_filter]
      exact ⟨fun ⟨⟨hp, _⟩, hpl⟩ => ⟨hp, hpl⟩, fun ⟨hp, hpl⟩ => ⟨⟨hp, hlF p hp hpl⟩, hpl⟩⟩
    rw [heq, card_four_of_rainbow A P (onLine l) hAcover hAdisj hlRainbow]
    exact ⟨hlCanon, rfl⟩
  have hQP : Q ⊆ P := Finset.filter_subset ..
  obtain ⟨l, hl, hFiveQ⟩ := hCurve P.card Q L F hN₂ (Finset.card_le_card hQP) hF hFd
    (fun p hp => (Finset.mem_filter.mp hp).2) hL hCapture
  have hle := Finset.card_le_card (Finset.filter_subset_filter (onLine l) hQP)
  exact (by decide : ¬ 5 ≤ 4) (hFiveQ.trans (hle.trans (hPfive l hl)))

end OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1
