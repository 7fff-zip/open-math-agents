import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R1

/-! Separate four-point Cremona hyperbola incidences into four ordered strips. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Ordered extraction for a linear block system. Sort the vertices by a generic
projection of their reciprocal coordinates and cut the list into equal-sized bins.
A colliding pair costs at most one block. After discarding collisions, pigeonhole
the four occupied bins and the position of a marked vertex. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ T U : Finset ℝ², N ≤ T.card → U ⊆ T → η * T.card ≤ U.card →
    ∀ B : ℝ × ℝ → Finset ℝ²,
      (∀ e, B e ⊆ T) →
      (∀ e f p q, p ∈ B e → q ∈ B e → p ∈ B f → q ∈ B f → p = q ∨ e = f) →
      (∀ p ∈ U, ∃ E : Finset (ℝ × ℝ), η * T.card ≤ E.card ∧
        ∀ e ∈ E, p ∈ B e ∧ (B e).card = 4) →
      ∃ (s : ℝ) (P : Fin 4 → Finset ℝ²) (m : Fin 4) (L : Finset (ℝ × ℝ)),
        (∀ i, P i ⊆ T) ∧ P m ⊆ U ∧
        (∀ i j, i < j → ∀ p ∈ P i, ∀ q ∈ P j,
          (p 0)⁻¹ + s * (p 1)⁻¹ < (q 0)⁻¹ + s * (q 1)⁻¹) ∧
        δ * (T.card : ℝ)^2 ≤ L.card ∧
        ∀ e ∈ L, ∀ i, ∃ p ∈ P i, p ∈ B e

/-- Four-strip transversal problem. A quadratic number of distinct hyperbolas
meet all four strips. Capture points in any designated strip. Only the union of
the four supplied sets enters the five-point exclusion. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (s : ℝ) (P : Fin 4 → Finset ℝ²) (L : Finset (ℝ × ℝ)),
      let S := Finset.univ.biUnion P
      N ≤ n → S.card ≤ n →
      (∀ p ∈ S, p 0 ≠ 0 ∧ p 1 ≠ 0) →
      (∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        (S.filter (fun q => q 0 * q 1 = a * q 1 + b * q 0)).card ≤ 4) →
      (∀ i j, i < j → ∀ p ∈ P i, ∀ q ∈ P j,
        (p 0)⁻¹ + s * (p 1)⁻¹ < (q 0)⁻¹ + s * (q 1)⁻¹) →
      δ * (n : ℝ)^2 ≤ L.card →
      (∀ e ∈ L, e.1 ≠ 0 ∧ e.2 ≠ 0 ∧
        ∀ i, ∃ p ∈ P i, p 0 * p 1 = e.1 * p 1 + e.2 * p 0) →
      ∀ m : Fin 4, ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
        c * n ≤ ((P m).filter (fun q => eval (fun i => q i) G = 0)).card

lemma reciprocal_eq {p : ℝ²} {a b : ℝ} (hx : p 0 ≠ 0) (hy : p 1 ≠ 0)
    (h : p 0 * p 1 = a * p 1 + b * p 0) :
    a * (p 0)⁻¹ + b * (p 1)⁻¹ = 1 := by
  field_simp [hx, hy]
  linarith

lemma unique_block {a b c d x y z w : ℝ}
    (h : a*x + b*y = 1) (k : a*z + b*w = 1)
    (u : c*x + d*y = 1) (v : c*z + d*w = 1) :
    (x = z ∧ y = w) ∨ (a = c ∧ b = d) := by
  by_cases ht : x*w - y*z = 0
  · left
    constructor
    · linear_combination z*h - x*k + b*ht
    · linear_combination w*h - y*k - a*ht
  · right
    constructor
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (_ : (a-c)*(x*w-y*z) = 0)).resolve_right ht
      linear_combination w*(h-u) - y*(k-v)
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (_ : (b-d)*(x*w-y*z) = 0)).resolve_right ht
      linear_combination x*(k-v) - z*(h-u)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1.H2 := by
  intro hextract hstrip η hη
  obtain ⟨δ, hδ, N₁, h₁⟩ := hextract η hη
  obtain ⟨d, c, hc, N₂, h₂⟩ := hstrip δ hδ
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro T U hN hUT hU hoff hcap hstars
  let B (e : ℝ × ℝ) := T.filter (fun p =>
    e.1 ≠ 0 ∧ e.2 ≠ 0 ∧ p 0 * p 1 = e.1 * p 1 + e.2 * p 0)
  have hsub (e) : B e ⊆ T := Finset.filter_subset _ _
  have hlin (e f : ℝ × ℝ) (p q : ℝ²) (hp : p ∈ B e) (hq : q ∈ B e)
      (hpf : p ∈ B f) (hqf : q ∈ B f) : p = q ∨ e = f := by
    obtain ⟨px, py⟩ := hoff p (hsub e hp)
    obtain ⟨qx, qy⟩ := hoff q (hsub e hq)
    rcases unique_block
      (reciprocal_eq px py (Finset.mem_filter.mp hp).2.2.2)
      (reciprocal_eq qx qy (Finset.mem_filter.mp hq).2.2.2)
      (reciprocal_eq px py (Finset.mem_filter.mp hpf).2.2.2)
      (reciprocal_eq qx qy (Finset.mem_filter.mp hqf).2.2.2) with h | h
    · left
      ext i
      fin_cases i
      · exact inv_injective h.1
      · exact inv_injective h.2
    · exact Or.inr (Prod.ext h.1 h.2)
  obtain ⟨s, P, m, L, hPT, hm, hsep, hmany, hmeet⟩ :=
    h₁ T U ((le_max_left _ _).trans hN) hUT hU B hsub hlin (by
      intro p hp
      obtain ⟨E, hE, he⟩ := hstars p hp
      refine ⟨E, hE, ?_⟩
      intro e heE
      obtain ⟨ha, hb, hi, hfour⟩ := he e heE
      refine ⟨Finset.mem_filter.mpr ⟨hUT hp, ha, hb, hi⟩, ?_⟩
      simpa [B, ha, hb] using le_antisymm (hcap _ _ ha hb) hfour)
  have hST : Finset.univ.biUnion P ⊆ T := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact hPT i hi
  obtain ⟨G, hG, hdeg, hcount⟩ := h₂ T.card s P L ((le_max_right _ _).trans hN)
    (Finset.card_le_card hST) (fun p hp => hoff p (hST hp))
    (fun a b ha hb => (Finset.card_le_card (Finset.filter_subset_filter _ hST)).trans
      (hcap a b ha hb)) hsep hmany (by
        intro e he
        obtain ⟨p, _, hp⟩ := hmeet e he m
        obtain ⟨ha, hb, _⟩ := (Finset.mem_filter.mp hp).2
        refine ⟨ha, hb, ?_⟩
        intro i
        obtain ⟨q, hq, hqe⟩ := hmeet e he i
        exact ⟨q, hq, (Finset.mem_filter.mp hqe).2.2.2⟩) m
  refine ⟨G, hG, hdeg, hcount.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter
    (fun q : ℝ² => eval (fun i => q i) G = 0) hm)

end OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R2
