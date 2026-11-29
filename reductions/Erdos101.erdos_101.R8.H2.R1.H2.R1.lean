import OMAReductions.R_Erdos101_erdos_101_R8_H2_R1
import Mathlib.Tactic

-- Reduction Erdos101.erdos_101.R8.H2.R1.H2.R1 of step Erdos101.erdos_101.R8.H2.R1.H2
-- Credit: @JustinFleenor

/-!
# Euclidean Unit-Circle Inversion to 1-Regular Four-Partite Rainbow Straight-Line Orchard Cores

Reduces `OMA.R_Erdos101_erdos_101_R8_H2_R1.H2` (subquadratic sparsity for four-partite rainbow
minimum-degree four-point circles through the origin) via exact unit-circle inversion
`ι(q) = (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q` on `ℝ² \ {0}` to a strictly 1-regular four-partite rainbow
straight-line configuration `u 0 * p 0 + u 1 * p 1 = 1` in `ℝ²` (the Solymosi / Green–Tao four-point
orchard regime with no five-point non-origin line).

Unconditionally proved below:
1. `inv_sq_sum`, `inv_involution`, and `inv_injOn`: `ι(q) = (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q` is an exact
   involution (`ι (ι q) = q`) on `ℝ² \ {0}`, hence bijective onto `Pstar = Sstar.image ι` and
   preserving pairwise disjointness and cardinalities of the four parts `P i = (W i).image ι`.
2. `inv_circle_iff_line` and `inv_filter_card_eq`: `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1`
   holds if and only if `u 0 * (ι q) 0 + u 1 * (ι q) 1 = 1`, giving an exact incidence isomorphism
   that preserves every circle/line cardinality (`≤ 4` globally, `= 4` on `U'`) and every point's
   incidence degree.

This splits `R8.H2.R1.H2` into:
- `H1`: exact 1-per-part rainbow regularity (`((P i).filter onLine).card = 1`) and partition
  saturation (`Pstar.filter onLine = ⋃ i, (P i).filter onLine`) for every 4-point rainbow line.
- `H2`: unique straight-line determination from two distinct points (`u = v`) and parallel-class
  cardinality cap (`4 * |parallel(u0)| ≤ |Pstar|`) in the inverted plane.
- `H3`: subquadratic bound `|U'| < δ * |Pstar| ^ 2` for 1-regular four-partite rainbow straight-line
  cores with linear minimum degree and no five-collinear non-origin line.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators

/-- Exact 1-per-part rainbow regularity and partition saturation for 4-point rainbow straight lines. -/
def H1 : Prop :=
  ∀ (Pstar : Finset ℝ²) (P : Fin 4 → Finset ℝ²) (u : ℝ²),
    (∀ i, P i ⊆ Pstar) →
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    (Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card = 4 →
    (∀ i : Fin 4, ∃ p ∈ P i, u 0 * p 0 + u 1 * p 1 = 1) →
    (∀ i : Fin 4, ((P i).filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card = 1) ∧
      Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1) =
        Finset.univ.biUnion
          (fun i : Fin 4 => (P i).filter (fun p => u 0 * p 0 + u 1 * p 1 = 1))

/-- Unique two-point non-origin line determination and parallel-pencil disjointness cap `4 * |Par| ≤ |Pstar|`. -/
def H2 : Prop :=
  ∀ (Pstar U' : Finset ℝ²), (0 : ℝ²) ∉ Pstar →
    (∀ u : ℝ², u ≠ 0 →
      (Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card ≤ 4) →
    (∀ u ∈ U', u ≠ 0 ∧
      (Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card = 4) →
    (∀ p1 p2 u v : ℝ², p1 ≠ p2 →
      u 0 * p1 0 + u 1 * p1 1 = 1 → u 0 * p2 0 + u 1 * p2 1 = 1 →
      v 0 * p1 0 + v 1 * p1 1 = 1 → v 0 * p2 0 + v 1 * p2 1 = 1 → u = v) ∧
    (∀ u0 ∈ U',
      4 * (U'.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0)).card ≤ Pstar.card)

/-- Subquadratic sparsity for 1-regular four-partite rainbow straight-line cores `u 0 * p 0 + u 1 * p 1 = 1`
in `ℝ²` with linear part sizes, linear minimum degree, parallel cap, and no five-point non-origin line. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ Pstar : Finset ℝ²,
    N ≤ Pstar.card → (0 : ℝ²) ∉ Pstar →
    (∀ u : ℝ², u ≠ 0 →
      (Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card ≤ 4) →
    ∀ P : Fin 4 → Finset ℝ²,
      (∀ i, P i ⊆ Pstar) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i : Fin 4, δ * (Pstar.card : ℝ) ≤ ((P i).card : ℝ)) →
      ∀ U' : Finset ℝ²,
        (∀ u ∈ U', u ≠ 0 ∧
          (Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card = 4 ∧
          (∀ i : Fin 4, ((P i).filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card = 1) ∧
          Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1) =
            Finset.univ.biUnion
              (fun i : Fin 4 => (P i).filter (fun p => u 0 * p 0 + u 1 * p 1 = 1))) →
        (∀ p1 p2 u v : ℝ², p1 ≠ p2 →
          u 0 * p1 0 + u 1 * p1 1 = 1 → u 0 * p2 0 + u 1 * p2 1 = 1 →
          v 0 * p1 0 + v 1 * p1 1 = 1 → v 0 * p2 0 + v 1 * p2 1 = 1 → u = v) →
        (∀ u0 ∈ U',
          4 * (U'.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0)).card ≤ Pstar.card) →
        (∀ i : Fin 4, ∀ p ∈ P i,
          δ * (Pstar.card : ℝ) ≤
            ((U'.filter (fun u => u 0 * p 0 + u 1 * p 1 = 1)).card : ℝ)) →
        (U'.card : ℝ) < δ * (Pstar.card : ℝ) ^ 2

lemma sq_sum_pos_of_ne_zero {q : ℝ²} (hq : q ≠ 0) : 0 < q 0 ^ 2 + q 1 ^ 2 := by
  have hne : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hq
    ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

lemma invMap_ne_zero {q : ℝ²} (hq : q ≠ 0) : (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q ≠ 0 :=
  smul_ne_zero (inv_ne_zero (sq_sum_pos_of_ne_zero hq).ne') hq

lemma inv_sq_sum {q : ℝ²} (hq : q ≠ 0) :
    ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 0 ^ 2 + ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 1 ^ 2 =
      (q 0 ^ 2 + q 1 ^ 2)⁻¹ := by
  have hpos := (sq_sum_pos_of_ne_zero hq).ne'
  have h0 : ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 0 = (q 0 ^ 2 + q 1 ^ 2)⁻¹ * q 0 := by simp
  have h1 : ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 1 = (q 0 ^ 2 + q 1 ^ 2)⁻¹ * q 1 := by simp
  rw [h0, h1]
  field_simp [hpos]

lemma inv_involution {q : ℝ²} (hq : q ≠ 0) :
    let p := (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q
    (p 0 ^ 2 + p 1 ^ 2)⁻¹ • p = q := by
  dsimp only
  have hpos := (sq_sum_pos_of_ne_zero hq).ne'
  rw [inv_sq_sum hq, inv_inv, smul_smul, mul_inv_cancel₀ hpos, one_smul]

lemma inv_injOn {S : Finset ℝ²} (h0 : (0 : ℝ²) ∉ S) :
    Set.InjOn (fun q : ℝ² => (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) (S : Set ℝ²) := by
  intro q1 hq1 q2 hq2 heq
  have hne1 : q1 ≠ 0 := fun h => h0 (h ▸ hq1)
  have hne2 : q2 ≠ 0 := fun h => h0 (h ▸ hq2)
  have hcongr := congrArg (fun p : ℝ² => (p 0 ^ 2 + p 1 ^ 2)⁻¹ • p) heq
  dsimp only at hcongr
  rwa [inv_involution hne1, inv_involution hne2] at hcongr

lemma inv_circle_iff_line {q u : ℝ²} (hq : q ≠ 0) :
    (q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) ↔
      u 0 * ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 0 + u 1 * ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 1 = 1 := by
  have hpos := (sq_sum_pos_of_ne_zero hq).ne'
  have h0 : ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 0 = (q 0 ^ 2 + q 1 ^ 2)⁻¹ * q 0 := by simp
  have h1 : ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • q) 1 = (q 0 ^ 2 + q 1 ^ 2)⁻¹ * q 1 := by simp
  rw [h0, h1]
  have hfactor : u 0 * ((q 0 ^ 2 + q 1 ^ 2)⁻¹ * q 0) + u 1 * ((q 0 ^ 2 + q 1 ^ 2)⁻¹ * q 1) =
      (u 0 * q 0 + u 1 * q 1) * (q 0 ^ 2 + q 1 ^ 2)⁻¹ := by ring
  rw [hfactor]
  constructor
  · intro heq
    rw [← heq, mul_inv_cancel₀ hpos]
  · intro heq
    have hmul := congrArg (· * (q 0 ^ 2 + q 1 ^ 2)) heq
    dsimp only at hmul
    rw [mul_assoc, inv_mul_cancel₀ hpos, mul_one, one_mul] at hmul
    exact hmul.symm

/-- Inversion preserves exact incidence cardinalities between origin-circles and non-origin lines. -/
theorem inv_filter_card_eq {A : Finset ℝ²} (h0 : (0 : ℝ²) ∉ A) (u : ℝ²) :
    ((A.image (fun q : ℝ² => (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q)).filter
      (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card =
    (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
  let ι : ℝ² → ℝ² := fun q => (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q
  have himg : (A.image ι).filter (fun p => u 0 * p 0 + u 1 * p 1 = 1) =
      (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).image ι := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hqA, rfl⟩, hline⟩
      have hqne : q ≠ 0 := fun h => h0 (h ▸ hqA)
      exact ⟨q, ⟨hqA, (inv_circle_iff_line hqne).mpr hline⟩, rfl⟩
    · rintro ⟨q, ⟨hqA, hcirc⟩, rfl⟩
      have hqne : q ≠ 0 := fun h => h0 (h ▸ hqA)
      exact ⟨⟨q, hqA, rfl⟩, (inv_circle_iff_line hqne).mp hcirc⟩
  rw [himg]
  exact Finset.card_image_of_injOn
    ((inv_injOn h0).mono (by intro q hq; exact (Finset.mem_filter.mp hq).1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R8_H2_R1.H2 := by
  intro h1 h2 h3 δ hδ
  obtain ⟨N, hsparse⟩ := h3 δ hδ
  refine ⟨N, fun Sstar hN h0not hfive W hWS hWdisj hWlb U' hU' hdeg => ?_⟩
  let ι : ℝ² → ℝ² := fun q => (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q
  let Pstar : Finset ℝ² := Sstar.image ι
  let P : Fin 4 → Finset ℝ² := fun i => (W i).image ι
  have hPstar_card : Pstar.card = Sstar.card := Finset.card_image_of_injOn (inv_injOn h0not)
  have hN_P : N ≤ Pstar.card := hPstar_card.symm ▸ hN
  have h0not_P : (0 : ℝ²) ∉ Pstar := by
    intro h0P
    obtain ⟨q, hqS, hq0⟩ := Finset.mem_image.mp h0P
    exact invMap_ne_zero (fun h => h0not (h ▸ hqS)) hq0
  have hfive_P : ∀ u : ℝ², u ≠ 0 →
      (Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card ≤ 4 := by
    intro u hu
    rw [inv_filter_card_eq h0not u]
    exact hfive u hu
  have hPS : ∀ i, P i ⊆ Pstar := fun i => Finset.image_subset_image (hWS i)
  have hPdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨q2, hq2, heq⟩ := Finset.mem_image.mp hp2
    have hq_eq : q1 = q2 := inv_injOn h0not (hWS i hq1) (hWS j hq2) heq.symm
    exact Finset.disjoint_left.mp (hWdisj i j hij) hq1 (hq_eq ▸ hq2)
  have hPlb : ∀ i : Fin 4, δ * (Pstar.card : ℝ) ≤ ((P i).card : ℝ) := by
    intro i
    have h0Wi : (0 : ℝ²) ∉ W i := fun h => h0not (hWS i h)
    have hPi_card : (P i).card = (W i).card := Finset.card_image_of_injOn (inv_injOn h0Wi)
    rw [hPstar_card, hPi_card]
    exact hWlb i
  have hU'_base : ∀ u ∈ U', u ≠ 0 ∧
      (Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card = 4 := by
    intro u hu
    refine ⟨(hU' u hu).1, ?_⟩
    rw [inv_filter_card_eq h0not u]
    exact (hU' u hu).2.1
  have hU'_full : ∀ u ∈ U', u ≠ 0 ∧
      (Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card = 4 ∧
      (∀ i : Fin 4, ((P i).filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card = 1) ∧
      Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1) =
        Finset.univ.biUnion
          (fun i : Fin 4 => (P i).filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)) := by
    intro u hu
    obtain ⟨hu0, hcard4⟩ := hU'_base u hu
    have hrain_P : ∀ i : Fin 4, ∃ p ∈ P i, u 0 * p 0 + u 1 * p 1 = 1 := by
      intro i
      obtain ⟨q, hqWi, hqcirc⟩ := (hU' u hu).2.2 i
      have hqne : q ≠ 0 := fun h => h0not (h ▸ hWS i hqWi)
      exact ⟨ι q, Finset.mem_image_of_mem ι hqWi, (inv_circle_iff_line hqne).mp hqcirc⟩
    obtain ⟨h1per, hsat⟩ := h1 Pstar P u hPS hPdisj hcard4 hrain_P
    exact ⟨hu0, hcard4, h1per, hsat⟩
  obtain ⟨huniq, hpar⟩ := h2 Pstar U' h0not_P hfive_P hU'_base
  have hdeg_P : ∀ i : Fin 4, ∀ p ∈ P i,
      δ * (Pstar.card : ℝ) ≤
        ((U'.filter (fun u => u 0 * p 0 + u 1 * p 1 = 1)).card : ℝ) := by
    intro i p hp
    obtain ⟨q, hqWi, rfl⟩ := Finset.mem_image.mp hp
    have hqne : q ≠ 0 := fun h => h0not (h ▸ hWS i hqWi)
    have hfilt_eq : U'.filter (fun u => u 0 * (ι q) 0 + u 1 * (ι q) 1 = 1) =
        U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
      ext u
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => (inv_circle_iff_line hqne).symm
    rw [hPstar_card, hfilt_eq]
    exact hdeg i q hqWi
  have hlt := hsparse Pstar hN_P h0not_P hfive_P P hPS hPdisj hPlb U' hU'_full huniq hpar hdeg_P
  rwa [hPstar_card] at hlt

end OMA.R_Erdos101_erdos_101_R8_H2_R1_H2_R1
