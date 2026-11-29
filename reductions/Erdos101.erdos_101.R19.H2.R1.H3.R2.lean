import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1

/-! A triangle-removal reduction for four-point affine graphs. -/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2

open Finset
open scoped Classical

/-- Triangle removal applied to the shadow of a linear four-uniform hypergraph.
Each block supplies an edge-disjoint triangle. A block contains only four unordered triangles,
so triangles contained in blocks contribute only a quadratic error. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (P L : Finset (ℝ × ℝ)) (B : ℝ × ℝ → Finset (ℝ × ℝ)),
    N ≤ P.card → ε * (P.card : ℝ) ^ 2 ≤ L.card →
    (∀ f ∈ L, B f ⊆ P ∧ (B f).card = 4) →
    (∀ f ∈ L, ∀ g ∈ L, f ≠ g → ((B f) ∩ (B g)).card ≤ 1) →
    let edge (a b : ℝ × ℝ) := ∃ f ∈ L, a ∈ B f ∧ b ∈ B f
    δ * (P.card : ℝ) ^ 3 ≤ (((P ×ˢ (P ×ˢ P)).filter fun t =>
      edge t.1 t.2.1 ∧ edge t.2.1 t.2.2 ∧ edge t.2.2 t.1 ∧
      ¬ ∃ f ∈ L, t.1 ∈ B f ∧ t.2.1 ∈ B f ∧ t.2.2 ∈ B f).card : ℝ)

/-- Count noncollinear triangles directly in point coordinates. Each side
must pass the four-point, full-fiber and seed-secant tests. -/
def H2 : Prop :=
  let onG (f p : ℝ × ℝ) := p.2 = f.1 * p.1 + f.2
  let hits (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := P.filter (onG f)
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ P W : Finset (ℝ × ℝ),
    let col (x : ℝ) := (P.filter fun q => q.1 = x).card
    let row (y : ℝ) := (P.filter fun q => q.2 = y).card
    let seed (p : ℝ × ℝ) := ∃ g h : ℝ × ℝ,
      (hits P g).card = 4 ∧ (hits P h).card = 4 ∧ g ≠ h ∧ onG g p ∧ onG h p ∧
      2 ≤ (hits (W.erase p) g).card ∧ 2 ≤ (hits (W.erase p) h).card
    let side (a b : ℝ × ℝ) := ∃ f : ℝ × ℝ, onG f a ∧ onG f b ∧
      (hits P f).card = 4 ∧ 2 ≤ ((hits P f).filter fun q => col q.1 = 3 ∧ row q.2 = 3).card ∧
      ∀ q ∈ hits P f, seed q
    N ≤ P.card → ((∀ x, col x ≤ 3) ∧ (∀ y, row y ≤ 3) ∧ ∀ f, (hits P f).card ≤ 4) →
    W ⊆ P → W.card ^ 3 ≤ P.card ^ 2 →
    (((P ×ˢ (P ×ˢ P)).filter fun t => side t.1 t.2.1 ∧ side t.2.1 t.2.2 ∧
      side t.2.2 t.1 ∧ ¬ ∃ f : ℝ × ℝ, onG f t.1 ∧ onG f t.2.1 ∧ onG f t.2.2).card : ℝ)
      < δ * (P.card : ℝ) ^ 3

lemma unique_graph (f g a b : ℝ × ℝ) (hab : a ≠ b)
    (fa : a.2 = f.1 * a.1 + f.2) (fb : b.2 = f.1 * b.1 + f.2)
    (ga : a.2 = g.1 * a.1 + g.2) (gb : b.2 = g.1 * b.1 + g.2) : f = g := by
  have hx : a.1 ≠ b.1 := by
    intro h
    exact hab (Prod.ext h (by rw [fa, fb, h]))
  have hz : (f.1 - g.1) * (a.1 - b.1) = 0 := by linarith
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hx))
  exact Prod.ext hs (by rw [hs] at fa; linarith)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R1.H3 := by
  intro removal sparse ε hε
  obtain ⟨δ, hδ, A, hA⟩ := removal ε hε
  obtain ⟨D, hD⟩ := sparse δ hδ
  refine ⟨max A D, ?_⟩
  intro P W G
  dsimp only
  intro hn cap hw size good recover
  by_contra! dense
  let B (f : ℝ × ℝ) := P.filter fun q => q.2 = f.1 * q.1 + f.2
  have linear (f g : ℝ × ℝ) (hne : f ≠ g) : ((B f) ∩ (B g)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hab
    obtain ⟨af, ag⟩ := mem_inter.mp ha
    obtain ⟨bf, bg⟩ := mem_inter.mp hb
    exact hne (unique_graph f g a b hab (mem_filter.mp af).2 (mem_filter.mp bf).2
      (mem_filter.mp ag).2 (mem_filter.mp bg).2)
  have lower := hA P G B ((le_max_left ..).trans hn) dense
    (fun f hf => ⟨filter_subset .., (good f hf).1⟩) (fun f _ g _ => linear f g)
  have upper := hD P W ((le_max_right ..).trans hn) cap hw size
  apply (not_lt_of_ge lower)
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) upper
  intro t ht
  obtain ⟨hp, ⟨f, hf, af, bf⟩, ⟨g, hg, bg, cg⟩, ⟨h, hh, ch, ah⟩, outside⟩ := mem_filter.mp ht
  apply mem_filter.mpr
  refine ⟨hp, ⟨f, (mem_filter.mp af).2, (mem_filter.mp bf).2, (good f hf).1,
    (good f hf).2, recover f hf⟩, ⟨g, (mem_filter.mp bg).2, (mem_filter.mp cg).2,
    (good g hg).1, (good g hg).2, recover g hg⟩, ⟨h, (mem_filter.mp ch).2,
    (mem_filter.mp ah).2, (good h hh).1, (good h hh).2, recover h hh⟩, ?_⟩
  rintro ⟨l, al, bl, cl⟩
  have hab : t.1 ≠ t.2.1 := by
    intro e
    exact outside ⟨g, hg, e ▸ bg, bg, cg⟩
  have eq := unique_graph f l t.1 t.2.1 hab (mem_filter.mp af).2 (mem_filter.mp bf).2 al bl
  subst l
  exact outside ⟨f, hf, af, bf, mem_filter.mpr ⟨(mem_filter.mp cg).1, cl⟩⟩

end OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2
