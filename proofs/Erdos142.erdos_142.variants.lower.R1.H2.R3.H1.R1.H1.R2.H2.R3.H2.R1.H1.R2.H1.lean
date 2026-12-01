import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R2
import Mathlib
-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R1.H1.R2
-- Credit: @7fff-zip
-- H1 := ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →     (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →     A.card ^ 4 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card *       (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ∧     ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧       (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧       ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →         a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p))

namespace L12Energy

open Finset

/-- Additive energy as a sum of squared representation counts. -/
lemma energy_eq_sum_sq (A : Finset ℕ) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      ∑ s ∈ (A ×ˢ A).image (fun p => p.1 + p.2),
        (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card) ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2)
    (t := (A ×ˢ A).image (fun p => p.1 + p.2))]
  · refine sum_congr rfl fun s _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext q
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩
      exact ⟨⟨⟨h1, h2⟩, h6⟩, ⟨h3, h4⟩, h5.symm.trans h6⟩
    · rintro ⟨⟨⟨h1, h2⟩, h6⟩, ⟨h3, h4⟩, h7⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h6.trans h7.symm⟩, h6⟩
  · intro q hq
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq
    simp only [coe_image, coe_product, Set.mem_image, Set.mem_prod, mem_coe]
    exact ⟨q.1, ⟨hq.1.1.1, hq.1.1.2⟩, rfl⟩

/-- Cauchy-Schwarz: `|A|^4 ≤ |A + A| * E(A)`. -/
lemma card_pow_four_le (A : Finset ℕ) :
    A.card ^ 4 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  rw [energy_eq_sum_sq]
  have h : (A ×ˢ A).card = ∑ s ∈ (A ×ˢ A).image (fun p => p.1 + p.2),
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card :=
    card_eq_sum_card_image _ _
  have h4 : A.card ^ 4 = ((A ×ˢ A).card) ^ 2 := by
    rw [card_product]; ring
  rw [h4, h]
  exact sq_sum_le_card_mul_sum_sq

/-- Four integers with `x0 + x2 = 2 x1`, `x1 + x3 = 2 x2`, `x0 ≠ x1` in `A` give a 4-AP. -/
lemma ap_of_eqs {A : Finset ℕ} {x0 x1 x2 x3 : ℕ} (h0 : x0 ∈ A) (h1 : x1 ∈ A)
    (h2 : x2 ∈ A) (h3 : x3 ∈ A) (e1 : x0 + x2 = x1 + x1) (e2 : x1 + x3 = x2 + x2)
    (hne : x0 ≠ x1) : ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨x0, x1 - x0, by omega, fun i => ?_⟩
    fin_cases i
    · simpa using h0
    · have : x0 + (x1 - x0) = x1 := by omega
      simpa [this] using h1
    · have : x0 + 2 * (x1 - x0) = x2 := by omega
      simpa [this] using h2
    · have : x0 + 3 * (x1 - x0) = x3 := by omega
      simpa [this] using h3
  · refine ⟨x3, x0 - x1, by omega, fun i => ?_⟩
    fin_cases i
    · simpa using h3
    · have : x3 + (x0 - x1) = x2 := by omega
      simpa [this] using h2
    · have : x3 + 2 * (x0 - x1) = x1 := by omega
      simpa [this] using h1
    · have : x3 + 3 * (x0 - x1) = x0 := by omega
      simpa [this] using h0

/-- Casting into `ZMod p` is injective on naturals below `p`. -/
lemma cast_inj_of_lt {p x y : ℕ} (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- The Bertrand embedding: for `A ⊆ [0, N)` and a prime `p > 2N`, the image of `A` in
`ZMod p` has the same size and no nontrivial 4-AP when `A` has none. -/
lemma embed (N p : ℕ) (hp : 2 * N < p) (A : Finset ℕ) (hA : A ⊆ range N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) :
    (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
  have hlt : ∀ x ∈ A, x < N := fun x hx => mem_range.mp (hA hx)
  refine ⟨card_image_of_injOn ?_, ?_⟩
  · intro x hx y hy hxy
    exact cast_inj_of_lt (p := p) (by have := hlt x hx; omega) (by have := hlt y hy; omega) hxy
  · rintro ⟨a, d, hd, hmem⟩
    obtain ⟨x0, hx0, e0⟩ := mem_image.mp (hmem 0 (by norm_num))
    obtain ⟨x1, hx1, e1⟩ := mem_image.mp (hmem 1 (by norm_num))
    obtain ⟨x2, hx2, e2⟩ := mem_image.mp (hmem 2 (by norm_num))
    obtain ⟨x3, hx3, e3⟩ := mem_image.mp (hmem 3 (by norm_num))
    push_cast at e0 e1 e2 e3
    have l0 := hlt x0 hx0
    have l1 := hlt x1 hx1
    have l2 := hlt x2 hx2
    have l3 := hlt x3 hx3
    have q1 : x0 + x2 = x1 + x1 := by
      apply cast_inj_of_lt (p := p) (by omega) (by omega)
      push_cast
      rw [e0, e1, e2]
      ring
    have q2 : x1 + x3 = x2 + x2 := by
      apply cast_inj_of_lt (p := p) (by omega) (by omega)
      push_cast
      rw [e1, e2, e3]
      ring
    have hne : x0 ≠ x1 := by
      intro h
      apply hd
      have : (x0 : ZMod p) = (x1 : ZMod p) := by rw [h]
      rw [e0, e1] at this
      linear_combination -this
    exact hfree (ap_of_eqs hx0 hx1 hx2 hx3 q1 q2 hne)

end L12Energy

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R2.H1 := by
  intro N hN A hA hfree
  refine ⟨L12Energy.card_pow_four_le A, ?_⟩
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  exact ⟨p, hp, hlt, by omega, L12Energy.embed N p hlt A hA hfree⟩
