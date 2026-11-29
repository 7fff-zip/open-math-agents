import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16_H2_R1
import Mathlib

/-!
# Balog-Szemeredi-Gowers plus Plunnecke-Ruzsa with explicit constants (step `H3`)

If `A` is a finite nonempty subset of an abelian group with additive energy at least `c |A|^3`, then some
`A' ⊆ A` has `|A'| ≥ c |A| / 8` and `|A' - A'| ≤ 2^24 c^(-10) |A'|` (the proof gives `2^23`).

Proof. `r(x)` = number of representations of `x` as a difference of two elements of `A`; a difference is
popular when `r(x) ≥ c n / 2` (`n = |A|`). At least `c n^2 / 2` ordered pairs have a popular difference
(`pop_edges`). Dependent random choice on the relation `R a b :⇔ a - b popular` (`graph_lemma`): some
in-neighbourhood `A''` has at most `|A''|^2 / 8` pairs with fewer than `θ n` common out-neighbours
(`θ = (c/2)^2 / 16`), and `A'` is the set of points of `A''` that are bad with at most `|A''| / 4` others.
Then `|A'| ≥ |A''| / 2 ≥ c n / 8`, and any `a₁, a₂ ∈ A'` have at least `|A''| / 2` common good partners `x`.
Each such `x`, with common neighbours `b` of `(a₁, x)` and `b'` of `(a₂, x)`, writes
`a₁ - a₂ = (a₁ - b) - (x - b) + (x - b') - (a₂ - b')` as an alternating sum of four popular differences,
injectively (`quad_count`). There are at most `(2n/c)^4` quadruples of popular differences (`card_pop_le`),
and different differences use different quadruples, which bounds `|A' - A'|` (`final_arith`).

Last step (`bsg4`): Mathlib's Plunnecke-Ruzsa inequality with `m = n = 2` and `A = B = A'` turns
`|A' - A'| ≤ K |A'|`, `K = 2^24 c^(-10)`, into `|2A' - 2A'| ≤ K^4 |A'| = 2^96 c^(-40) |A'|`.
-/

namespace E142BSGPR

open Finset

section Graph

variable {α : Type*}

/-- in-neighbourhood of `v` inside `A` -/
def nb (A : Finset α) (R : α → α → Prop) [DecidableRel R] (v : α) : Finset α :=
  A.filter (fun a => R a v)

/-- common out-neighbourhood of `a` and `x` inside `A` -/
def cn (A : Finset α) (R : α → α → Prop) [DecidableRel R] (a x : α) : Finset α :=
  A.filter (fun b => R a b ∧ R x b)

lemma mem_cn {A : Finset α} {R : α → α → Prop} [DecidableRel R] {a x b : α} :
    b ∈ cn A R a x ↔ b ∈ A ∧ R a b ∧ R x b := by
  unfold cn
  exact Finset.mem_filter

lemma mem_nb {A : Finset α} {R : α → α → Prop} [DecidableRel R] {v a : α} :
    a ∈ nb A R v ↔ a ∈ A ∧ R a v := by
  unfold nb
  exact Finset.mem_filter

lemma sum_card_filter_comm {β γ : Type*} (s : Finset β) (t : Finset γ) (P : β → γ → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ v ∈ s, (t.filter (fun q => P v q)).card = ∑ q ∈ t, (s.filter (fun v => P v q)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

lemma sum_card_nb (A : Finset α) (R : α → α → Prop) [DecidableRel R] :
    ∑ v ∈ A, (nb A R v).card = ((A ×ˢ A).filter (fun q => R q.1 q.2)).card := by
  unfold nb
  simp_rw [Finset.card_filter]
  rw [Finset.sum_product]
  exact Finset.sum_comm

lemma sum_bad_le (A : Finset α) (R : α → α → Prop) [DecidableRel R] (θ : ℝ) (hθ : 0 ≤ θ) :
    ∑ v ∈ A, (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < θ)).card : ℝ) ≤ θ * (A.card : ℝ) ^ 2 := by
  have key : ∀ v, ((nb A R v ×ˢ nb A R v).filter (fun q => ((cn A R q.1 q.2).card : ℝ) < θ))
      = (A ×ˢ A).filter (fun q => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ) := by
    intro v
    unfold nb
    rw [← Finset.filter_product, Finset.filter_filter]
  have hswap : ∑ v ∈ A, ((A ×ˢ A).filter
        (fun q => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)).card
      = ∑ q ∈ A ×ˢ A, (A.filter
        (fun v => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)).card :=
    sum_card_filter_comm A (A ×ˢ A)
      (fun v q => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)
  simp_rw [key]
  rw [← Nat.cast_sum, hswap, Nat.cast_sum]
  calc ∑ q ∈ A ×ˢ A, ((A.filter
          (fun v => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)).card : ℝ)
      ≤ ∑ _q ∈ A ×ˢ A, θ := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        by_cases hB : ((cn A R q.1 q.2).card : ℝ) < θ
        · have h : A.filter (fun v => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)
              = cn A R q.1 q.2 :=
            Finset.filter_congr (fun v _ => ⟨fun h => h.1, fun h => ⟨h, hB⟩⟩)
          rw [h]
          exact hB.le
        · have h : A.filter (fun v => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)
              = ∅ :=
            Finset.filter_eq_empty_iff.mpr (fun v _ h => hB h.2)
          rw [h, Finset.card_empty, Nat.cast_zero]
          exact hθ
    _ = θ * (A.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
        push_cast
        ring

lemma graph_lemma (A : Finset α) (R : α → α → Prop) [DecidableRel R]
    (δ : ℝ) (hδ : 0 < δ) (hA : A.Nonempty)
    (hedges : δ * (A.card : ℝ) ^ 2 ≤ (((A ×ˢ A).filter (fun q => R q.1 q.2)).card : ℝ)) :
    ∃ A'' : Finset α, A'' ⊆ A ∧ ∃ A' : Finset α, A' ⊆ A'' ∧
      δ / 4 * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ∀ a₁ ∈ A', ∀ a₂ ∈ A',
        (A''.card : ℝ) / 2 ≤ ((A''.filter (fun x =>
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₁ x).card : ℝ) ∧
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₂ x).card : ℝ))).card : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hθ : 0 ≤ δ ^ 2 / 16 * (A.card : ℝ) := by positivity
  -- degree sum and Cauchy-Schwarz
  have h1 : ∑ v ∈ A, ((nb A R v).card : ℝ) = (((A ×ˢ A).filter (fun q => R q.1 q.2)).card : ℝ) := by
    rw [← sum_card_nb A R, Nat.cast_sum]
  have hcs : (∑ v ∈ A, ((nb A R v).card : ℝ)) ^ 2
      ≤ (A.card : ℝ) * ∑ v ∈ A, ((nb A R v).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : δ ^ 2 * (A.card : ℝ) ^ 3 ≤ ∑ v ∈ A, ((nb A R v).card : ℝ) ^ 2 := by
    have h' : (A.card : ℝ) * (δ ^ 2 * (A.card : ℝ) ^ 3)
        ≤ (A.card : ℝ) * ∑ v ∈ A, ((nb A R v).card : ℝ) ^ 2 := by
      calc (A.card : ℝ) * (δ ^ 2 * (A.card : ℝ) ^ 3) = (δ * (A.card : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (∑ v ∈ A, ((nb A R v).card : ℝ)) ^ 2 := by
            rw [h1]
            exact pow_le_pow_left₀ (by positivity) hedges 2
        _ ≤ _ := hcs
    exact le_of_mul_le_mul_left h' hnpos
  have h3 := sum_bad_le A R (δ ^ 2 / 16 * (A.card : ℝ)) hθ
  -- choose the vertex v
  have h4 : ∑ _v ∈ A, (δ ^ 2 * (A.card : ℝ) ^ 2 / 2) ≤
      ∑ v ∈ A, (((nb A R v).card : ℝ) ^ 2 - 8 * (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    nlinarith [h2, h3]
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le hA h4
  -- notation for the chosen neighbourhood
  have hm0 : (0 : ℝ) ≤ ((nb A R v).card : ℝ) := Nat.cast_nonneg _
  have hbad0 : (0 : ℝ) ≤ (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) :=
    Nat.cast_nonneg _
  have hm_lb : δ / 2 * (A.card : ℝ) ≤ ((nb A R v).card : ℝ) := by
    by_contra h
    rw [not_le] at h
    have h5 : ((nb A R v).card : ℝ) ^ 2 < (δ / 2 * (A.card : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ h hm0 (by norm_num)
    nlinarith [sq_nonneg (δ * (A.card : ℝ))]
  have hmpos : (0 : ℝ) < ((nb A R v).card : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  have hbad_le : (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
      ≤ ((nb A R v).card : ℝ) ^ 2 / 8 := by
    nlinarith [sq_nonneg (δ * (A.card : ℝ))]
  -- bad counts sum to the number of bad pairs
  have hsum : ∑ a ∈ nb A R v, (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
      = (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp_rw [Finset.card_filter]
    exact (Finset.sum_product' (nb A R v) (nb A R v)
      (fun a x => if ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ) then 1 else 0)).symm
  -- the refined set
  refine ⟨nb A R v, Finset.filter_subset _ _,
    (nb A R v).filter (fun a => (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4), Finset.filter_subset _ _, ?_, ?_⟩
  · -- size of A'
    have hsplit := Finset.card_filter_add_card_filter_not (s := nb A R v)
      (fun a => (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)
    have hsplit' : (((nb A R v).filter (fun a => (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ)
        + (((nb A R v).filter (fun a => ¬ (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ) = ((nb A R v).card : ℝ) := by
      exact_mod_cast hsplit
    have hK : (((nb A R v).filter (fun a => ¬ (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ) * (((nb A R v).card : ℝ) / 4)
        ≤ ((nb A R v).card : ℝ) ^ 2 / 8 := by
      calc (((nb A R v).filter (fun a => ¬ (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
            ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ) * (((nb A R v).card : ℝ) / 4)
          = ∑ _a ∈ (nb A R v).filter (fun a => ¬ (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
            ≤ ((nb A R v).card : ℝ) / 4), (((nb A R v).card : ℝ) / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ (nb A R v).filter (fun a => ¬ (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
            ≤ ((nb A R v).card : ℝ) / 4), (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            exact (not_le.mp (Finset.mem_filter.mp ha).2).le
        _ ≤ ∑ a ∈ nb A R v, (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun a _ _ => Nat.cast_nonneg _)
        _ ≤ ((nb A R v).card : ℝ) ^ 2 / 8 := by
            rw [hsum]
            exact hbad_le
    have hK' : (((nb A R v).filter (fun a => ¬ (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ) ≤ ((nb A R v).card : ℝ) / 2 := by
      by_contra h
      rw [not_le] at h
      nlinarith
    linarith
  · -- common middle points
    intro a₁ ha₁ a₂ ha₂
    have hb₁ := (Finset.mem_filter.mp ha₁).2
    have hb₂ := (Finset.mem_filter.mp ha₂).2
    have hcover : nb A R v ⊆
        ((nb A R v).filter (fun x =>
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₁ x).card : ℝ) ∧
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₂ x).card : ℝ)))
        ∪ ((nb A R v).filter
            (fun x => ((cn A R a₁ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ)))
        ∪ ((nb A R v).filter
            (fun x => ((cn A R a₂ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))) := by
      intro x hx
      by_cases h₁ : ((cn A R a₁ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h₁⟩))
      · by_cases h₂ : ((cn A R a₂ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h₂⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx, not_lt.mp h₁, not_lt.mp h₂⟩))
    have hcard := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcard' : ((nb A R v).card : ℝ) ≤
        (((nb A R v).filter (fun x =>
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₁ x).card : ℝ) ∧
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₂ x).card : ℝ))).card : ℝ)
        + (((nb A R v).filter
            (fun x => ((cn A R a₁ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        + (((nb A R v).filter
            (fun x => ((cn A R a₂ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) := by
      exact_mod_cast hcard
    linarith

end Graph

section Additive

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- number of representations of `x` as a difference of two elements of `A` -/
def rep (A : Finset G) (x : G) : ℕ := ((A ×ˢ A).filter (fun q => q.1 - q.2 = x)).card

lemma rep_le_card (A : Finset G) (x : G) : rep A x ≤ A.card := by
  unfold rep
  refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
    exact Finset.mem_coe.mpr hq.1.1
  · intro q hq q' hq' h
    rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
    have h1 : q.1 = q'.1 := h
    have h2 : q.1 - q.2 = q'.1 - q'.2 := hq.2.trans hq'.2.symm
    rw [h1] at h2
    exact Prod.ext h1 (sub_right_injective h2)

lemma energy_le_sum_rep (A : Finset G) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card
      ≤ ∑ u ∈ A ×ˢ A, rep A (u.1 - u.2) := by
  have hmaps : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2) : Finset ((G × G) × (G × G))) :
        Set ((G × G) × (G × G))).MapsTo
      (fun q : (G × G) × (G × G) => (q.1.1, q.2.1)) (A ×ˢ A : Finset (G × G)) := by
    intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_product] at hq
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hq.1.1.1, hq.1.2.1⟩)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum (fun u _ => ?_)
  unfold rep
  refine Finset.card_le_card_of_injOn (fun q : (G × G) × (G × G) => (q.2.2, q.1.2)) ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_product, Finset.mem_product] at hq
    obtain ⟨⟨⟨⟨_, hb⟩, ⟨_, hd⟩⟩, hsum⟩, hu⟩ := hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hd, hb⟩, ?_⟩
    rw [← hu]
    show q.2.2 - q.1.2 = q.1.1 - q.2.1
    rw [sub_eq_sub_iff_add_eq_add, add_comm q.2.2 q.2.1]
    exact hsum.symm
  · intro q hq q' hq' h
    rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
    have hu : (q.1.1, q.2.1) = (q'.1.1, q'.2.1) := hq.2.trans hq'.2.symm
    have h1 := (Prod.mk.injEq _ _ _ _).mp hu
    have h2 := (Prod.mk.injEq _ _ _ _).mp h
    exact Prod.ext (Prod.ext h1.1 h2.2) (Prod.ext h1.2 h2.1)

lemma pop_edges (A : Finset G) (c : ℝ) (hc : 0 < c) (hA : A.Nonempty)
    (hE : c * (A.card : ℝ) ^ 3 ≤ ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    c / 2 * (A.card : ℝ) ^ 2 ≤ (((A ×ˢ A).filter
      (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ) := by
  have hn : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have h1 : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
      ≤ ∑ u ∈ A ×ˢ A, (rep A (u.1 - u.2) : ℝ) := by
    exact_mod_cast energy_le_sum_rep A
  have h2 : ∑ u ∈ A ×ˢ A, (rep A (u.1 - u.2) : ℝ)
      ≤ (A.card : ℝ) * (((A ×ˢ A).filter
          (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ)
        + (A.card : ℝ) ^ 2 * (c * (A.card : ℝ) / 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (A ×ˢ A)
      (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))]
    apply add_le_add
    · calc ∑ u ∈ (A ×ˢ A).filter (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)),
            (rep A (u.1 - u.2) : ℝ)
          ≤ ∑ _u ∈ (A ×ˢ A).filter (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)),
            (A.card : ℝ) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            exact_mod_cast rep_le_card A _
        _ = (A.card : ℝ) * (((A ×ˢ A).filter
            (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · have hc0 : 0 ≤ c * (A.card : ℝ) / 2 := by positivity
      calc ∑ u ∈ (A ×ˢ A).filter (fun u => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)),
              (rep A (u.1 - u.2) : ℝ)
            ≤ ∑ _u ∈ (A ×ˢ A).filter
                (fun u => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)),
              (c * (A.card : ℝ) / 2) := by
              refine Finset.sum_le_sum (fun u hu => ?_)
              exact (not_le.mp (Finset.mem_filter.mp hu).2).le
          _ = (((A ×ˢ A).filter
                (fun u => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ)
              * (c * (A.card : ℝ) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A.card : ℝ) ^ 2 * (c * (A.card : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ hc0
              have h3 := Finset.card_le_card (Finset.filter_subset
                (fun u : G × G => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)) (A ×ˢ A))
              rw [Finset.card_product] at h3
              have h4 : (((A ×ˢ A).filter
                  (fun u => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ)
                  ≤ ((A.card * A.card : ℕ) : ℝ) := by exact_mod_cast h3
              rw [Nat.cast_mul] at h4
              nlinarith
  have h3 : (A.card : ℝ) * (c / 2 * (A.card : ℝ) ^ 2)
      ≤ (A.card : ℝ) * (((A ×ˢ A).filter
          (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_left h3 hn

lemma card_pop_le (A : Finset G) (c : ℝ) :
    ((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
        (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))).card : ℝ) * (c * (A.card : ℝ) / 2)
      ≤ (A.card : ℝ) ^ 2 := by
  have h1 : ∑ x ∈ (A ×ˢ A).image (fun u => u.1 - u.2), rep A x = (A ×ˢ A).card := by
    unfold rep
    exact (Finset.card_eq_sum_card_image (fun u : G × G => u.1 - u.2) (A ×ˢ A)).symm
  have h2 : ∑ x ∈ (A ×ˢ A).image (fun u => u.1 - u.2), (rep A x : ℝ) = (A.card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, h1, Finset.card_product]
    push_cast
    ring
  calc ((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))).card : ℝ) * (c * (A.card : ℝ) / 2)
      = ∑ _x ∈ ((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)), (c * (A.card : ℝ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ ((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)), (rep A x : ℝ) :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ (A ×ˢ A).image (fun u => u.1 - u.2), (rep A x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => Nat.cast_nonneg _)
    _ = (A.card : ℝ) ^ 2 := h2

lemma quad_count (A P : Finset G) (R : G → G → Prop) [DecidableRel R]
    (hR : ∀ a ∈ A, ∀ b ∈ A, R a b → a - b ∈ P)
    (S : Finset G) (hS : S ⊆ A) (a₁ a₂ : G) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (θ : ℝ) (hθ : 0 ≤ θ)
    (hgood : ∀ x ∈ S, θ ≤ ((cn A R a₁ x).card : ℝ) ∧ θ ≤ ((cn A R a₂ x).card : ℝ)) :
    (S.card : ℝ) * θ ^ 2 ≤
      (((P ×ˢ P ×ˢ P ×ˢ P).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = a₁ - a₂)).card : ℝ) := by
  have hmaps : ((S.sigma (fun x => cn A R a₁ x ×ˢ cn A R a₂ x) : Finset (Σ _ : G, G × G)) :
      Set (Σ _ : G, G × G)).MapsTo
      (fun w : (Σ _ : G, G × G) => (a₁ - w.2.1, w.1 - w.2.1, w.1 - w.2.2, a₂ - w.2.2))
      ((P ×ˢ P ×ˢ P ×ˢ P).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = a₁ - a₂) : Finset (G × G × G × G)) := by
    rintro ⟨x, b, b'⟩ hw
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, mem_cn, mem_cn] at hw
    obtain ⟨hx, ⟨hb, hR1, hR2⟩, ⟨hb', hR3, hR4⟩⟩ := hw
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_product]
      exact ⟨hR a₁ ha₁ b hb hR1, hR x (hS hx) b hb hR2, hR x (hS hx) b' hb' hR4,
        hR a₂ ha₂ b' hb' hR3⟩
    · show a₁ - b - (x - b) + (x - b') - (a₂ - b') = a₁ - a₂
      abel
  have hinj : Set.InjOn
      (fun w : (Σ _ : G, G × G) => (a₁ - w.2.1, w.1 - w.2.1, w.1 - w.2.2, a₂ - w.2.2))
      ((S.sigma (fun x => cn A R a₁ x ×ˢ cn A R a₂ x) : Finset (Σ _ : G, G × G)) :
        Set (Σ _ : G, G × G)) := by
    rintro ⟨x, b, b'⟩ _ ⟨y, e, e'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, _, h4⟩ := h
    have hb : b = e := sub_right_injective h1
    have hb' : b' = e' := sub_right_injective h4
    subst hb hb'
    have hx : x = y := sub_left_injective h2
    subst hx
    rfl
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_sigma] at hcard
  have hcard' : ∑ x ∈ S, (((cn A R a₁ x ×ˢ cn A R a₂ x).card : ℕ) : ℝ) ≤
      (((P ×ˢ P ×ˢ P ×ˢ P).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = a₁ - a₂)).card : ℝ) := by
    exact_mod_cast hcard
  refine le_trans ?_ hcard'
  calc (S.card : ℝ) * θ ^ 2 = ∑ _x ∈ S, θ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, (((cn A R a₁ x ×ˢ cn A R a₂ x).card : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        rw [Finset.card_product, Nat.cast_mul, sq]
        exact mul_le_mul (hgood x hx).1 (hgood x hx).2 hθ (Nat.cast_nonneg _)

lemma final_arith (n c m m' Dc Pc : ℝ) (hn : 0 < n) (hc : 0 < c) (hm' : c / 8 * n ≤ m')
    (hmm : m' ≤ m) (hD : 0 ≤ Dc) (hP : 0 ≤ Pc)
    (ha : Dc * (m / 2 * ((c / 2) ^ 2 / 16 * n) ^ 2) ≤ Pc ^ 4)
    (hb : Pc * (c * n / 2) ≤ n ^ 2) :
    Dc ≤ (2 : ℝ) ^ 24 / c ^ 10 * m' := by
  have hm'pos : 0 < m' := lt_of_lt_of_le (by positivity) hm'
  have hPc : Pc * c ≤ 2 * n := by
    have h : (Pc * c) * n ≤ (2 * n) * n := by nlinarith
    exact le_of_mul_le_mul_right h hn
  have hPc4 : Pc ^ 4 * c ^ 4 ≤ 16 * n ^ 4 := by
    have h0 : 0 ≤ Pc * c := by positivity
    calc Pc ^ 4 * c ^ 4 = (Pc * c) ^ 4 := by ring
      _ ≤ (2 * n) ^ 4 := pow_le_pow_left₀ h0 hPc 4
      _ = 16 * n ^ 4 := by ring
  have h1 : Dc * m * c ^ 8 * n ^ 2 ≤ 131072 * n ^ 4 := by
    have h : Dc * (m / 2 * ((c / 2) ^ 2 / 16 * n) ^ 2) * c ^ 4 ≤ Pc ^ 4 * c ^ 4 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have e : Dc * (m / 2 * ((c / 2) ^ 2 / 16 * n) ^ 2) * c ^ 4
        = Dc * m * c ^ 8 * n ^ 2 / 8192 := by ring
    rw [e] at h
    linarith
  have h2 : Dc * m * c ^ 8 ≤ 131072 * n ^ 2 := by
    have h : (Dc * m * c ^ 8) * n ^ 2 ≤ (131072 * n ^ 2) * n ^ 2 := by
      calc (Dc * m * c ^ 8) * n ^ 2 ≤ 131072 * n ^ 4 := h1
        _ = (131072 * n ^ 2) * n ^ 2 := by ring
    exact le_of_mul_le_mul_right h (by positivity)
  have h3 : c ^ 2 * n ^ 2 ≤ 64 * m' ^ 2 := by
    have h : c * n ≤ 8 * m' := by linarith
    have h0 : 0 ≤ c * n := by positivity
    calc c ^ 2 * n ^ 2 = (c * n) ^ 2 := by ring
      _ ≤ (8 * m') ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 64 * m' ^ 2 := by ring
  have h4 : Dc * m' * c ^ 10 ≤ 8388608 * m' ^ 2 := by
    have h5 : Dc * m' * c ^ 10 ≤ Dc * m * c ^ 10 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmm hD) (by positivity)
    have h7 : (Dc * m * c ^ 8) * c ^ 2 ≤ (131072 * n ^ 2) * c ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    calc Dc * m' * c ^ 10 ≤ Dc * m * c ^ 10 := h5
      _ = (Dc * m * c ^ 8) * c ^ 2 := by ring
      _ ≤ (131072 * n ^ 2) * c ^ 2 := h7
      _ = 131072 * (c ^ 2 * n ^ 2) := by ring
      _ ≤ 131072 * (64 * m' ^ 2) := by linarith
      _ = 8388608 * m' ^ 2 := by ring
  have h8 : Dc * c ^ 10 ≤ 8388608 * m' := by
    have h : (Dc * c ^ 10) * m' ≤ (8388608 * m') * m' := by
      calc (Dc * c ^ 10) * m' = Dc * m' * c ^ 10 := by ring
        _ ≤ 8388608 * m' ^ 2 := h4
        _ = (8388608 * m') * m' := by ring
    exact le_of_mul_le_mul_right h hm'pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h9 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
  rw [h9]
  linarith

theorem bsg (A : Finset G) (c : ℝ) (hA : A.Nonempty) (hc : 0 < c)
    (hE : c * (A.card : ℝ) ^ 3 ≤ ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧ (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 24 / c ^ 10) * (A'.card : ℝ) := by
  have hn : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hedges := pop_edges A c hc hA hE
  obtain ⟨A'', hA''A, A', hA'A'', hA'card, hgood⟩ :=
    graph_lemma A (fun a b => c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ)) (c / 2)
      (by positivity) hA hedges
  have hA'A : A' ⊆ A := hA'A''.trans hA''A
  have hA'card' : c / 8 * (A.card : ℝ) ≤ (A'.card : ℝ) := by linarith
  refine ⟨A', hA'A, hA'card', ?_⟩
  have hθ : (0 : ℝ) ≤ (c / 2) ^ 2 / 16 * (A.card : ℝ) := by positivity
  -- popular differences
  have hR : ∀ a ∈ A, ∀ b ∈ A, c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ) →
      a - b ∈ ((A ×ˢ A).image (fun u => u.1 - u.2)).filter
        (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)) := by
    intro a ha b hb h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, h⟩
  -- every difference of A' has many representations by quadruples of popular differences
  have hfib : ∀ d ∈ (A' ×ˢ A').image (fun q : G × G => q.1 - q.2),
      (A''.card : ℝ) / 2 * ((c / 2) ^ 2 / 16 * (A.card : ℝ)) ^ 2 ≤
      ((((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)))).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = d)).card : ℝ) := by
    intro d hd
    obtain ⟨⟨a₁, a₂⟩, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    have hq := quad_count A _ (fun a b => c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ)) hR
      (A''.filter (fun x =>
          (c / 2) ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A
            (fun a b => c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ)) a₁ x).card : ℝ) ∧
          (c / 2) ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A
            (fun a b => c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ)) a₂ x).card : ℝ)))
      ((Finset.filter_subset _ _).trans hA''A) a₁ a₂ (hA'A ha₁) (hA'A ha₂) _ hθ
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have hS := hgood a₁ ha₁ a₂ ha₂
    refine le_trans ?_ hq
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  -- sum over the differences
  have hsum := Finset.sum_le_sum hfib
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum,
    Finset.sum_card_fiberwise_eq_card_filter] at hsum
  have hle := Finset.card_le_card (Finset.filter_subset
    (fun q : G × G × G × G => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 ∈
      (A' ×ˢ A').image (fun q : G × G => q.1 - q.2))
    ((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)))))
  rw [Finset.card_product, Finset.card_product, Finset.card_product] at hle
  have hle' : ((((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)))).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 ∈
          (A' ×ˢ A').image (fun q : G × G => q.1 - q.2))).card : ℝ)
      ≤ ((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))).card : ℝ) ^ 4 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hle
    push_cast at h
    calc _ ≤ _ := h
      _ = _ := by ring
  exact final_arith (A.card : ℝ) c (A''.card : ℝ) (A'.card : ℝ) _ _ hn hc hA'card'
    (by exact_mod_cast Finset.card_le_card hA'A'') (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (le_trans hsum hle') (card_pop_le A c)

open scoped Pointwise in
/-- Balog-Szemeredi-Gowers followed by Plunnecke-Ruzsa (`m = n = 2`, Mathlib's
`Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub`): the fourfold set `2A' - 2A'` is small. -/
theorem bsg4 (A : Finset G) (c : ℝ) (hA : A.Nonempty) (hc : 0 < c)
    (hE : c * (A.card : ℝ) ^ 3 ≤ ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧ (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
        (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 96 / c ^ 40) * (A'.card : ℝ) := by
  obtain ⟨A', hsub, hcard, hdiff⟩ := bsg A c hA hc hE
  refine ⟨A', hsub, hcard, ?_⟩
  have hn : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hA'pos : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hcard
  have hA'ne : A'.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hA'pos
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA'ne A' 2 2
  have hpr2 : (((((2 • A' - 2 • A').card : ℕ) : ℚ≥0)) : ℝ) ≤
      ((((((A' - A').card : ℕ) : ℚ≥0) / ((A'.card : ℕ) : ℚ≥0)) ^ (2 + 2) *
        ((A'.card : ℕ) : ℚ≥0) : ℚ≥0) : ℝ) := NNRat.cast_le.mpr hpr
  push_cast at hpr2
  rw [Finset.image_add_product, Finset.image_sub_product, ← two_nsmul A']
  rw [Finset.image_sub_product] at hdiff
  have hK : ((A' - A').card : ℝ) / (A'.card : ℝ) ≤ 2 ^ 24 / c ^ 10 := by
    rw [div_le_iff₀ hA'pos]
    exact hdiff
  have hK0 : (0 : ℝ) ≤ ((A' - A').card : ℝ) / (A'.card : ℝ) := by positivity
  calc (((2 • A' - 2 • A').card : ℕ) : ℝ)
      ≤ (((A' - A').card : ℝ) / (A'.card : ℝ)) ^ (2 + 2) * (A'.card : ℝ) := hpr2
    _ ≤ (2 ^ 24 / c ^ 10) ^ (2 + 2) * (A'.card : ℝ) := by gcongr
    _ = ((2 : ℝ) ^ 96 / c ^ 40) * (A'.card : ℝ) := by
        rw [div_pow, ← pow_mul, ← pow_mul]

end Additive

end E142BSGPR

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16_H2_R1.H3 := by
  refine ⟨1 / 8, (2 : ℝ) ^ 96, 40, by positivity, by positivity, ?_⟩
  intro p _ A η hη hE
  by_cases hAne : A.Nonempty
  · -- First show energy is at most |A|^3, hence η ≤ 1
    have hE_le : ((((A ×ˢ (A ×ˢ (A ×ˢ A))).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card : ℕ) : ℝ) ≤ (A.card : ℝ) ^ 3 := by
      have hcard_le : ((A ×ˢ (A ×ˢ (A ×ˢ A))).filter
          (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card ≤
          (A ×ˢ (A ×ˢ A)).card := by
        refine Finset.card_le_card_of_injOn (fun q => (q.1, q.2.1, q.2.2.1)) ?_ ?_
        · intro q hq
          have hmem := (Finset.mem_filter.mp hq).1
          rcases Finset.mem_product.mp hmem with ⟨h1, h234⟩
          rcases Finset.mem_product.mp h234 with ⟨h2, h34⟩
          rcases Finset.mem_product.mp h34 with ⟨h3, _⟩
          exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          have he₁ : q₁.1 + q₁.2.1 = q₁.2.2.1 + q₁.2.2.2 := (Finset.mem_filter.mp hq₁).2
          have he₂ : q₂.1 + q₂.2.1 = q₂.2.2.1 + q₂.2.2.2 := (Finset.mem_filter.mp hq₂).2
          rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩
          rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          simp only at he₁ he₂
          have h4 : d₁ = d₂ := add_left_cancel (he₁.symm.trans he₂)
          subst h4
          rfl
      have hprod : (A ×ˢ (A ×ˢ A)).card = A.card ^ 3 := by
        simp [Finset.card_product, pow_three]
      rw [hprod] at hcard_le
      exact_mod_cast hcard_le
    have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
    have hη_le1 : η ≤ 1 := by
      have h1 : η * (A.card : ℝ) ^ 3 ≤ 1 * (A.card : ℝ) ^ 3 := by linarith
      exact le_of_mul_le_mul_right h1 (by positivity)
    -- Reassociate quadruple filter to match E142BSGPR.bsg4
    have hcard_eq :
        ((A ×ˢ (A ×ˢ (A ×ˢ A))).filter
          (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card =
        (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
      refine Finset.card_bij (fun q _ => ((q.1, q.2.1), (q.2.2.1, q.2.2.2))) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hmem, he⟩
        rcases Finset.mem_product.mp hmem with ⟨h1, h234⟩
        rcases Finset.mem_product.mp h234 with ⟨h2, h34⟩
        rcases Finset.mem_product.mp h34 with ⟨h3, h4⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩,
            Finset.mem_product.mpr ⟨h3, h4⟩⟩, he⟩
      · intro q₁ _ q₂ _ heq
        rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩
        rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        rfl
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hmem, he⟩
        rcases Finset.mem_product.mp hmem with ⟨h12, h34⟩
        rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩
        rcases Finset.mem_product.mp h34 with ⟨h3, h4⟩
        refine ⟨(r.1.1, r.1.2, r.2.1, r.2.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2,
            Finset.mem_product.mpr ⟨h3, h4⟩⟩⟩, he⟩
    have hE' : η * (A.card : ℝ) ^ 3 ≤
        ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
      rw [← hcard_eq]
      exact hE
    obtain ⟨A', hsub, hcard, h4⟩ := E142BSGPR.bsg4 A η hAne hη hE'
    have hA'pos : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hcard
    have hA'ne : A'.Nonempty := by
      rw [← Finset.card_pos]
      exact_mod_cast hA'pos
    obtain ⟨a₀, ha₀⟩ := hA'ne
    have hsum_le : (((A' ×ˢ A').image (fun q => q.1 + q.2)).card : ℝ) ≤
        ((((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
          (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) := by
      have hnat : ((A' ×ˢ A').image (fun q => q.1 + q.2)).card ≤
          (((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
            (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card := by
        refine Finset.card_le_card_of_injOn (fun x => x - (a₀ + a₀)) ?_ ?_
        · intro x hx
          have ha0sum : a₀ + a₀ ∈ (A' ×ˢ A').image (fun q => q.1 + q.2) :=
            Finset.mem_image.mpr ⟨(a₀, a₀), Finset.mem_product.mpr ⟨ha₀, ha₀⟩, rfl⟩
          exact Finset.mem_image.mpr ⟨(x, a₀ + a₀), Finset.mem_product.mpr ⟨hx, ha0sum⟩, rfl⟩
        · intro x _ y _ heq
          exact sub_left_inj.mp heq
      exact_mod_cast hnat
    refine ⟨A', hsub, ?_, ?_⟩
    · have hpow : η ^ 40 ≤ η := by
        calc η ^ 40 = η ^ 39 * η := by ring
          _ ≤ 1 * η := mul_le_mul_of_nonneg_right (pow_le_one₀ hη.le hη_le1) hη.le
          _ = η := one_mul η
      calc (1 / 8 : ℝ) * η ^ 40 * (A.card : ℝ)
          ≤ (1 / 8 : ℝ) * η * (A.card : ℝ) := by gcongr
        _ = (η / 8) * (A.card : ℝ) := by ring
        _ ≤ (A'.card : ℝ) := hcard
    · calc (((A' ×ˢ A').image (fun q => q.1 + q.2)).card : ℝ)
          ≤ ((((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
              (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) := hsum_le
        _ ≤ ((2 : ℝ) ^ 96 / η ^ 40) * (A'.card : ℝ) := h4
        _ = (2 : ℝ) ^ 96 * (η⁻¹) ^ 40 * (A'.card : ℝ) := by
            rw [inv_pow, div_eq_mul_inv]
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩ <;> simp
