import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31
import Mathlib

/-!
# Rectification of the small-doubling graph into a box of `ℤ × ℤ`

The leaf `Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R3.H3.R31.H2` supplies a dense set of
shifts `H ⊆ ZMod q` on which the graph `Γ_H = {(h, ξ h) : h ∈ H}` of the derivative spectrum has
small doubling and a bounded Freiman kernel, and asks for a 4-AP. The next stage of Gowers'
argument is Freiman's theorem (or polynomial Freiman-Ruzsa) for `Γ_H`, whose standard first step
is the transfer to a torsion-free group: a piece of `Γ_H` of small diameter is Freiman isomorphic
to a set of integer points. We split that transfer off.

* `H1` (provable): rectification. For every `ξ` and `H ⊆ ZMod p` there are offsets `(u, v)` and
  `H' ⊆ H` with `|H| ≤ 16 |H'|` such that `h - u` and `ξ h - v` have representatives below `p / 4`
  for every `h ∈ H'`, and the integer lift
  `A' = {((h - u).val, (ξ h - v).val) : h ∈ H'} ⊆ ℤ × ℤ` satisfies `|A' - A'| ≤ |Γ_H - Γ_H|`.
  Proof: `#{w : 4 w.val < p} ≥ p / 4`, a double count of the pairs `((u, v), h)` over
  `(ZMod p) ^ 2 × H` and a pigeonhole give `H'`; reduction mod `p` maps `A' - A'` into
  `Γ_H - Γ_H` (the offsets cancel) and is injective on `A' - A'`, because the coordinates of a
  difference of two elements of `A' - A'` have absolute value `< p / 2`. Since all coordinates lie
  in `[0, p / 4)`, sums of four of them stay below `p`, so the lift is a Freiman 4-isomorphism
  of `Γ_{H'}` onto `A'`.
* `H2` (open core): the leaf with the outputs `H, u, v` placed in a box: `H` lies in the
  translate by `(u, v)` of the `q / 4 × q / 4` box, and the doubling premise is measured on
  the integer lift of the graph in `ℤ × ℤ` instead of on `Γ_H` in `(ZMod q) ^ 2`. The spectral,
  size and kernel premises are those of the leaf. It is no stronger than the leaf, with the
  same `c₂` and `K₂`. Reduction mod `q` maps `A - A` onto `Γ_H - Γ_H`, so
  `|Γ_H - Γ_H| ≤ |A - A|` and the leaf's premise holds. Given `H1` it is equivalent to the leaf,
  up to the factor `16` in the constant. What remains open is Freiman / PFR for the
  small-doubling integer graph, local linearity of `ξ`, the quadratic phase and the
  density increment.

`main` feeds `H2` with `c₂ / 16` and applies `H1` to the leaf's `H`. All coefficient bookkeeping
is linear in `c₂`. The kernel premise passes to `H' ⊆ H` by monotonicity.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31_H2_R31

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Rectification: a `1 / 16` portion of the graph of `ξ` on `H` lies in a translate of the
`p / 4 × p / 4` box, and its integer lift has no more differences than the graph mod `p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ξ : ZMod p → ZMod p) (H : Finset (ZMod p)),
    ∃ (H' : Finset (ZMod p)) (u v : ZMod p), H' ⊆ H ∧
      (H.card : ℝ) ≤ 16 * (H'.card : ℝ) ∧
      (∀ h ∈ H', 4 * (h - u).val < p ∧ 4 * (ξ h - v).val < p) ∧
      (((H'.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ))) ×ˢ
          H'.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ)))).image
          (fun z => z.1 - z.2)).card : ℝ) ≤
        (((H.image (fun h => (h, ξ h)) ×ˢ H.image (fun h => (h, ξ h))).image
          (fun z => z.1 - z.2)).card : ℝ)

/-- Super-polylogarithmic 4-AP existence from a dense set of shifts in a box on which the integer
lift of the graph of the derivative spectrum has small doubling and the Freiman kernel is
bounded. -/
def H2 : Prop :=
  ∀ (c₂ : ℝ) (K₂ : ℕ), 0 < c₂ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ (ξ : ZMod q → ZMod q) (H : Finset (ZMod q)) (u v : ZMod q),
          (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₂ * α ^ K₂ * (q : ℝ) ≤ (H.card : ℝ) ∧
          (∀ h ∈ H, 4 * (h - u).val < q ∧ 4 * (ξ h - v).val < q) ∧
          c₂ * α ^ K₂ * (((H.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ))) ×ˢ
              H.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ)))).image
              (fun z => z.1 - z.2)).card : ℝ) ≤ (H.card : ℝ) ∧
          c₂ * α ^ K₂ * (((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
              (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
              (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2)).card : ℝ) ≤ 1) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

/-- The Freiman kernel of a subset is contained in the Freiman kernel of the set. -/
lemma kernel_mono {q : ℕ} (ξ : ZMod q → ZMod q) {H' H : Finset (ZMod q)} (hsub : H' ⊆ H) :
    ((((H' ×ˢ H') ×ˢ (H' ×ˢ H')).filter
        (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
        (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2)).card ≤
      ((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
        (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
        (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2)).card :=
  Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset_filter _
    (Finset.product_subset_product (Finset.product_subset_product hsub hsub)
      (Finset.product_subset_product hsub hsub))))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31.H2 := by
  intro hrect hcore c₂ K₂ hc₂
  obtain ⟨A, c, hA, hc, hev⟩ := hcore (c₂ / 16) K₂ (by positivity)
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev] with q hq
  intro hfact E α f hdense hprem
  obtain ⟨ξ, H, hspec, hsize, hdbl, hker⟩ := hprem
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcα : 0 ≤ c₂ * α ^ K₂ := mul_nonneg hc₂.le (pow_nonneg hα0 _)
  obtain ⟨H', u, v, hsub, h16, hbox, hint⟩ := hrect q ξ H
  refine hq E hdense ⟨ξ, H', u, v, hspec, ?_, hbox, ?_, ?_⟩
  · have key : c₂ / 16 * α ^ K₂ * (q : ℝ) ≤ (H'.card : ℝ) := by
      have e : c₂ / 16 * α ^ K₂ * (q : ℝ) = (c₂ * α ^ K₂ * (q : ℝ)) / 16 := by ring
      rw [e]
      linarith
    exact key
  · set D' : ℝ := (((H'.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ))) ×ˢ
        H'.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ)))).image
        (fun z => z.1 - z.2)).card : ℝ) with hD'
    set D : ℝ := (((H.image (fun h => (h, ξ h)) ×ˢ H.image (fun h => (h, ξ h))).image
        (fun z => z.1 - z.2)).card : ℝ) with hD
    have key : c₂ / 16 * α ^ K₂ * D' ≤ (H'.card : ℝ) := by
      have h1 : c₂ * α ^ K₂ * D' ≤ c₂ * α ^ K₂ * D := mul_le_mul_of_nonneg_left hint hcα
      have e : c₂ / 16 * α ^ K₂ * D' = (c₂ * α ^ K₂ * D') / 16 := by ring
      rw [e]
      linarith
    exact key
  · set Y' : ℝ := (((((H' ×ˢ H') ×ˢ (H' ×ˢ H')).filter
        (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
        (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2)).card : ℝ) with hY'
    set Y : ℝ := (((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
        (fun z => z.1.1 + z.1.2 - z.2.1 - z.2.2 = 0)).image
        (fun z => ξ z.1.1 + ξ z.1.2 - ξ z.2.1 - ξ z.2.2)).card : ℝ) with hY
    have hYY : Y' ≤ Y := by
      rw [hY', hY]
      exact_mod_cast kernel_mono ξ hsub
    have hY'nn : 0 ≤ Y' := Nat.cast_nonneg _
    have key : c₂ / 16 * α ^ K₂ * Y' ≤ 1 := by
      have h1 : c₂ * α ^ K₂ * Y' ≤ c₂ * α ^ K₂ * Y := mul_le_mul_of_nonneg_left hYY hcα
      have h2 : 0 ≤ c₂ * α ^ K₂ * Y' := mul_nonneg hcα hY'nn
      have e : c₂ / 16 * α ^ K₂ * Y' = (c₂ * α ^ K₂ * Y') / 16 := by ring
      rw [e]
      linarith
    exact key

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31_H2_R31
