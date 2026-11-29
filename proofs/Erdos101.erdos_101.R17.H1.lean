import OMAReductions.R_Erdos101_erdos_101_R17
import Mathlib
namespace OMAProof68612H1
open EuclideanGeometry
open scoped Classical
lemma lsymm (a b : ℝ²) : line[ℝ, a, b] = line[ℝ, b, a] := by rw [Set.pair_comm]

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩

/-- A fibre bound: points of `S` on a four-point line. -/
lemma fib4 {α : Type*} {S : Finset ℝ²} (s : Finset α) (g : α → ℝ²)
    (L : AffineSubspace ℝ ℝ²)
    (hg : ∀ x ∈ s, g x ∈ S ∧ g x ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hinj : Set.InjOn g s) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · rw [← l4_four (hg x hx).2.2]
    exact Finset.card_le_card_of_injOn g
      (fun y hy => Finset.mem_filter.mpr ⟨(hg y hy).1, (hg y hy).2.1⟩) hinj

lemma badp {X : Type*} {S : Finset ℝ²} (b : ℝ²) (N : Finset ℝ²) (s : Finset X)
    (proj : X → ℝ² × ℝ² × ℝ²) (gi gj : X → ℝ²)
    (hN : ∀ a ∈ N, a ∈ S ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hs : ∀ x ∈ s, gi x ∈ N ∧ gj x ∈ S ∧ gj x ∈ line[ℝ, gi x, b])
    (himg : ∀ x ∈ s, proj x ∈ N ×ˢ N ×ˢ N)
    (hgi : ∀ x ∈ s, ∀ y ∈ s, proj x = proj y → gi x = gi y)
    (hdet : ∀ x ∈ s, ∀ y ∈ s, proj x = proj y → gj x = gj y → x = y) :
    s.card ≤ 4 * N.card ^ 3 := by
  classical
  refine (Finset.card_le_mul_card_image (f := proj) s 4 ?_).trans ?_
  · intro t _
    rcases (s.filter (fun x => proj x = t)).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · simp [h]
    · obtain ⟨hx0s, hx0t⟩ := Finset.mem_filter.mp hx0
      apply fib4 _ gj (line[ℝ, gi x0, b])
      · intro x hx
        obtain ⟨hxs, hxt⟩ := Finset.mem_filter.mp hx
        have e := hgi x hxs x0 hx0s (hxt.trans hx0t.symm)
        refine ⟨(hs x hxs).2.1, ?_, (hN _ (hs x0 hx0s).1).2⟩
        rw [← e]
        exact (hs x hxs).2.2
      · intro x hx y hy hxy
        exact hdet x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  · apply Nat.mul_le_mul_left
    calc (s.image proj).card ≤ (N ×ˢ N ×ˢ N).card := Finset.card_le_card (fun t ht => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
          exact himg x hx)
      _ = N.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring

theorem main : OMA.R_Erdos101_erdos_101_R17.H1 := by
  intro δ hδ
  refine ⟨δ ^ 4 / 2, by positivity, ⌈48 / δ ^ 4⌉₊ + 1, ?_⟩
  intro S hN hL
  set n := S.card with hn
  set L4 := linesWithPointsFor 4 (S : Set ℝ²) with hL4
  set Nb : ℝ² → Finset ℝ² := fun b => S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ L4) with hNbd
  set deg : ℝ² → ℕ := fun b => (Nb b).card with hdeg
  have hNb : ∀ b, ∀ a ∈ Nb b, a ∈ S ∧ line[ℝ, a, b] ∈ L4 := fun b a ha =>
    ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩
  set N4 : ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) := fun b => Nb b ×ˢ Nb b ×ˢ Nb b ×ˢ Nb b with hN4
  set Good : ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) := fun b => (N4 b).filter (fun t =>
    line[ℝ, t.1, b] ≠ line[ℝ, t.2.1, b] ∧ line[ℝ, t.1, b] ≠ line[ℝ, t.2.2.1, b] ∧
    line[ℝ, t.1, b] ≠ line[ℝ, t.2.2.2, b] ∧ line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2.1, b] ∧
    line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2.2, b] ∧ line[ℝ, t.2.2.1, b] ≠ line[ℝ, t.2.2.2, b]) with hGood
  -- many adjacent pairs
  have hA : δ * (n : ℝ) ^ 2 ≤ ∑ b ∈ S, (deg b : ℝ) := by
    have h1 : L4 ⊆ ↑(((S ×ˢ S).filter (fun ab : ℝ² × ℝ² =>
        ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4)).image (fun ab => line[ℝ, ab.1, ab.2])) := by
      intro L hLm
      obtain ⟨p, hp, q, hq, hpq, he⟩ := l4_det hLm
      rw [Finset.coe_image]
      exact ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq, he ▸ hLm⟩), he⟩
    have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h2
    have h3 := Finset.card_image_le (s := (S ×ˢ S).filter (fun ab : ℝ² × ℝ² =>
        ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4)) (f := fun ab => line[ℝ, ab.1, ab.2])
    have h4 : ((S ×ˢ S).filter (fun ab : ℝ² × ℝ² =>
        ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4)).card = ∑ b ∈ S, deg b := by
      rw [Finset.card_filter, Finset.sum_product_right]
      simp only [hdeg, hNbd, Finset.card_filter]
    have h5 : (L4.ncard : ℝ) ≤ ∑ b ∈ S, (deg b : ℝ) := by
      rw [← Nat.cast_sum, ← h4]
      exact_mod_cast h2.trans h3
    linarith
  -- per-centre count of good 4-stars
  have hG : ∀ b ∈ S, deg b ^ 4 ≤ (Good b).card + 24 * deg b ^ 3 := by
    intro b _
    have hc : (N4 b).card = deg b ^ 4 := by
      rw [hN4]
      simp only [Finset.card_product]
      ring
    have hsplit := Finset.card_filter_add_card_filter_not (s := N4 b) (fun t : ℝ² × ℝ² × ℝ² × ℝ² =>
      line[ℝ, t.1, b] ≠ line[ℝ, t.2.1, b] ∧ line[ℝ, t.1, b] ≠ line[ℝ, t.2.2.1, b] ∧
      line[ℝ, t.1, b] ≠ line[ℝ, t.2.2.2, b] ∧ line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2.1, b] ∧
      line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2.2, b] ∧ line[ℝ, t.2.2.1, b] ≠ line[ℝ, t.2.2.2, b])
    have hF12 : ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.1, b])).card ≤ 4 * deg b ^ 3 := by
      apply badp b (Nb b) _ (fun t : ℝ² × ℝ² × ℝ² × ℝ² => (t.1, t.2.2.1, t.2.2.2))
        (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.1) (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.2.1) (hNb b)
      · intro t ht
        obtain ⟨htN, heq⟩ := Finset.mem_filter.mp ht
        simp only [hN4, Finset.mem_product] at htN
        refine ⟨htN.1, (Finset.mem_filter.mp htN.2.1).1, ?_⟩
        show t.2.1 ∈ line[ℝ, t.1, b]
        rw [heq]
        exact left_mem_affineSpan_pair ℝ _ _
      · intro t ht
        have htN := (Finset.mem_filter.mp ht).1
        simp only [hN4, Finset.mem_product] at htN
        exact Finset.mem_product.mpr ⟨htN.1, Finset.mem_product.mpr ⟨htN.2.2.1, htN.2.2.2⟩⟩
      · intro x _ y _ h
        exact congrArg (fun p : ℝ² × ℝ² × ℝ² => p.1) h
      · rintro ⟨x1, x2, x3, x4⟩ - ⟨y1, y2, y3, y4⟩ - h1 h2
        simp only [Prod.mk.injEq] at h1 h2 ⊢
        tauto
    have hF13 : ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.1, b])).card ≤ 4 * deg b ^ 3 := by
      apply badp b (Nb b) _ (fun t : ℝ² × ℝ² × ℝ² × ℝ² => (t.1, t.2.1, t.2.2.2))
        (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.1) (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.2.2.1) (hNb b)
      · intro t ht
        obtain ⟨htN, heq⟩ := Finset.mem_filter.mp ht
        simp only [hN4, Finset.mem_product] at htN
        refine ⟨htN.1, (Finset.mem_filter.mp htN.2.2.1).1, ?_⟩
        show t.2.2.1 ∈ line[ℝ, t.1, b]
        rw [heq]
        exact left_mem_affineSpan_pair ℝ _ _
      · intro t ht
        have htN := (Finset.mem_filter.mp ht).1
        simp only [hN4, Finset.mem_product] at htN
        exact Finset.mem_product.mpr ⟨htN.1, Finset.mem_product.mpr ⟨htN.2.1, htN.2.2.2⟩⟩
      · intro x _ y _ h
        exact congrArg (fun p : ℝ² × ℝ² × ℝ² => p.1) h
      · rintro ⟨x1, x2, x3, x4⟩ - ⟨y1, y2, y3, y4⟩ - h1 h2
        simp only [Prod.mk.injEq] at h1 h2 ⊢
        tauto
    have hF14 : ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.2, b])).card ≤ 4 * deg b ^ 3 := by
      apply badp b (Nb b) _ (fun t : ℝ² × ℝ² × ℝ² × ℝ² => (t.1, t.2.1, t.2.2.1))
        (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.1) (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.2.2.2) (hNb b)
      · intro t ht
        obtain ⟨htN, heq⟩ := Finset.mem_filter.mp ht
        simp only [hN4, Finset.mem_product] at htN
        refine ⟨htN.1, (Finset.mem_filter.mp htN.2.2.2).1, ?_⟩
        show t.2.2.2 ∈ line[ℝ, t.1, b]
        rw [heq]
        exact left_mem_affineSpan_pair ℝ _ _
      · intro t ht
        have htN := (Finset.mem_filter.mp ht).1
        simp only [hN4, Finset.mem_product] at htN
        exact Finset.mem_product.mpr ⟨htN.1, Finset.mem_product.mpr ⟨htN.2.1, htN.2.2.1⟩⟩
      · intro x _ y _ h
        exact congrArg (fun p : ℝ² × ℝ² × ℝ² => p.1) h
      · rintro ⟨x1, x2, x3, x4⟩ - ⟨y1, y2, y3, y4⟩ - h1 h2
        simp only [Prod.mk.injEq] at h1 h2 ⊢
        tauto
    have hF23 : ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.1, b] = line[ℝ, t.2.2.1, b])).card ≤ 4 * deg b ^ 3 := by
      apply badp b (Nb b) _ (fun t : ℝ² × ℝ² × ℝ² × ℝ² => (t.1, t.2.1, t.2.2.2))
        (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.2.1) (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.2.2.1) (hNb b)
      · intro t ht
        obtain ⟨htN, heq⟩ := Finset.mem_filter.mp ht
        simp only [hN4, Finset.mem_product] at htN
        refine ⟨htN.2.1, (Finset.mem_filter.mp htN.2.2.1).1, ?_⟩
        show t.2.2.1 ∈ line[ℝ, t.2.1, b]
        rw [heq]
        exact left_mem_affineSpan_pair ℝ _ _
      · intro t ht
        have htN := (Finset.mem_filter.mp ht).1
        simp only [hN4, Finset.mem_product] at htN
        exact Finset.mem_product.mpr ⟨htN.1, Finset.mem_product.mpr ⟨htN.2.1, htN.2.2.2⟩⟩
      · intro x _ y _ h
        exact congrArg (fun p : ℝ² × ℝ² × ℝ² => p.2.1) h
      · rintro ⟨x1, x2, x3, x4⟩ - ⟨y1, y2, y3, y4⟩ - h1 h2
        simp only [Prod.mk.injEq] at h1 h2 ⊢
        tauto
    have hF24 : ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.1, b] = line[ℝ, t.2.2.2, b])).card ≤ 4 * deg b ^ 3 := by
      apply badp b (Nb b) _ (fun t : ℝ² × ℝ² × ℝ² × ℝ² => (t.1, t.2.1, t.2.2.1))
        (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.2.1) (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.2.2.2) (hNb b)
      · intro t ht
        obtain ⟨htN, heq⟩ := Finset.mem_filter.mp ht
        simp only [hN4, Finset.mem_product] at htN
        refine ⟨htN.2.1, (Finset.mem_filter.mp htN.2.2.2).1, ?_⟩
        show t.2.2.2 ∈ line[ℝ, t.2.1, b]
        rw [heq]
        exact left_mem_affineSpan_pair ℝ _ _
      · intro t ht
        have htN := (Finset.mem_filter.mp ht).1
        simp only [hN4, Finset.mem_product] at htN
        exact Finset.mem_product.mpr ⟨htN.1, Finset.mem_product.mpr ⟨htN.2.1, htN.2.2.1⟩⟩
      · intro x _ y _ h
        exact congrArg (fun p : ℝ² × ℝ² × ℝ² => p.2.1) h
      · rintro ⟨x1, x2, x3, x4⟩ - ⟨y1, y2, y3, y4⟩ - h1 h2
        simp only [Prod.mk.injEq] at h1 h2 ⊢
        tauto
    have hF34 : ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.2.1, b] = line[ℝ, t.2.2.2, b])).card ≤ 4 * deg b ^ 3 := by
      apply badp b (Nb b) _ (fun t : ℝ² × ℝ² × ℝ² × ℝ² => (t.1, t.2.1, t.2.2.1))
        (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.2.2.1) (fun t : ℝ² × ℝ² × ℝ² × ℝ² => t.2.2.2) (hNb b)
      · intro t ht
        obtain ⟨htN, heq⟩ := Finset.mem_filter.mp ht
        simp only [hN4, Finset.mem_product] at htN
        refine ⟨htN.2.2.1, (Finset.mem_filter.mp htN.2.2.2).1, ?_⟩
        show t.2.2.2 ∈ line[ℝ, t.2.2.1, b]
        rw [heq]
        exact left_mem_affineSpan_pair ℝ _ _
      · intro t ht
        have htN := (Finset.mem_filter.mp ht).1
        simp only [hN4, Finset.mem_product] at htN
        exact Finset.mem_product.mpr ⟨htN.1, Finset.mem_product.mpr ⟨htN.2.1, htN.2.2.1⟩⟩
      · intro x _ y _ h
        exact congrArg (fun p : ℝ² × ℝ² × ℝ² => p.2.2) h
      · rintro ⟨x1, x2, x3, x4⟩ - ⟨y1, y2, y3, y4⟩ - h1 h2
        simp only [Prod.mk.injEq] at h1 h2 ⊢
        tauto
    have hsub : (N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => ¬ (
        line[ℝ, t.1, b] ≠ line[ℝ, t.2.1, b] ∧ line[ℝ, t.1, b] ≠ line[ℝ, t.2.2.1, b] ∧
        line[ℝ, t.1, b] ≠ line[ℝ, t.2.2.2, b] ∧ line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2.1, b] ∧
        line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2.2, b] ∧ line[ℝ, t.2.2.1, b] ≠ line[ℝ, t.2.2.2, b])) ⊆
        ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.1, b])) ∪
        ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.1, b])) ∪
        ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.2, b])) ∪
        ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.1, b] = line[ℝ, t.2.2.1, b])) ∪
        ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.1, b] = line[ℝ, t.2.2.2, b])) ∪
        ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.2.1, b] = line[ℝ, t.2.2.2, b])) := by
      intro t ht
      obtain ⟨htN, hn⟩ := Finset.mem_filter.mp ht
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hu := Finset.card_le_card hsub
    have u1 := Finset.card_union_le (((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.1, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.1, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.2, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.1, b] = line[ℝ, t.2.2.1, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.1, b] = line[ℝ, t.2.2.2, b]))) ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.2.1, b] = line[ℝ, t.2.2.2, b]))
    have u2 := Finset.card_union_le (((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.1, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.1, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.2, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.1, b] = line[ℝ, t.2.2.1, b]))) ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.1, b] = line[ℝ, t.2.2.2, b]))
    have u3 := Finset.card_union_le (((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.1, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.1, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.2, b]))) ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.2.1, b] = line[ℝ, t.2.2.1, b]))
    have u4 := Finset.card_union_le (((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.1, b])) ∪ ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.1, b]))) ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.2, b]))
    have u5 := Finset.card_union_le ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.1, b])) ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² => line[ℝ, t.1, b] = line[ℝ, t.2.2.1, b]))
    have hg : (Good b).card = ((N4 b).filter (fun t : ℝ² × ℝ² × ℝ² × ℝ² =>
      line[ℝ, t.1, b] ≠ line[ℝ, t.2.1, b] ∧ line[ℝ, t.1, b] ≠ line[ℝ, t.2.2.1, b] ∧
      line[ℝ, t.1, b] ≠ line[ℝ, t.2.2.2, b] ∧ line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2.1, b] ∧
      line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2.2, b] ∧ line[ℝ, t.2.2.1, b] ≠ line[ℝ, t.2.2.2, b])).card := rfl
    omega
  -- the target contains all good stars
  have hT : ∑ b ∈ S, (Good b).card ≤ ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3, a4) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
        line[ℝ, a1, b] ∈ L4 ∧ line[ℝ, a2, b] ∈ L4 ∧ line[ℝ, a3, b] ∈ L4 ∧ line[ℝ, a4, b] ∈ L4 ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧ line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧ line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧ line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card := by
    have hdisj : (S : Set ℝ²).PairwiseDisjoint (fun b => (Good b).image (fun t => (b, t))) := by
      intro b _ b' _ hne
      refine Finset.disjoint_left.mpr (fun q h1 h2 => hne ?_)
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨t', -, he⟩ := Finset.mem_image.mp h2
      exact (congrArg Prod.fst he).symm
    calc ∑ b ∈ S, (Good b).card = ∑ b ∈ S, ((Good b).image (fun t => (b, t))).card := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.snd h)]
      _ = (S.biUnion (fun b => (Good b).image (fun t => (b, t)))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ _ := by
          apply Finset.card_le_card
          intro q hq
          obtain ⟨b, hb, hqb⟩ := Finset.mem_biUnion.mp hq
          obtain ⟨⟨a1, a2, a3, a4⟩, ht, rfl⟩ := Finset.mem_image.mp hqb
          obtain ⟨htN, d12, d13, d14, d23, d24, d34⟩ := Finset.mem_filter.mp ht
          simp only [hN4, Finset.mem_product] at htN
          obtain ⟨h1, h2, h3, h4⟩ := htN
          obtain ⟨h1S, h1n, h1L⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2S, h2n, h2L⟩ := Finset.mem_filter.mp h2
          obtain ⟨h3S, h3n, h3L⟩ := Finset.mem_filter.mp h3
          obtain ⟨h4S, h4n, h4L⟩ := Finset.mem_filter.mp h4
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · simp only [Finset.mem_product]
            exact ⟨hb, h1S, h2S, h3S, h4S⟩
          · exact ⟨h1n, h2n, h3n, h4n, h1L, h2L, h3L, h4L, d12, d13, d14, d23, d24, d34⟩
  -- real arithmetic
  have hnN : (⌈48 / δ ^ 4⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hN
  have hceil := Nat.le_ceil (48 / δ ^ 4)
  have hδ4 : 0 < δ ^ 4 := by positivity
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ 48 / δ ^ 4 := by positivity
    linarith
  have hn48 : 48 ≤ δ ^ 4 * n := by
    have h1 : 48 / δ ^ 4 ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hδ4] at h1
    linarith
  set D : ℝ := ∑ b ∈ S, (deg b : ℝ) with hDdef
  have hPM : D ^ 4 ≤ (n : ℝ) ^ 3 * ∑ b ∈ S, (deg b : ℝ) ^ 4 := by
    have := pow_sum_le_card_mul_sum_pow (s := S) (f := fun b => (deg b : ℝ))
      (fun b _ => Nat.cast_nonneg _) 3
    simpa using this
  have hdegle : ∀ b ∈ S, (deg b : ℝ) ≤ n := fun b _ => by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have h3 : ∑ b ∈ S, (deg b : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    calc ∑ b ∈ S, (deg b : ℝ) ^ 3 ≤ ∑ _b ∈ S, (n : ℝ) ^ 3 :=
          Finset.sum_le_sum (fun b hb => pow_le_pow_left₀ (Nat.cast_nonneg _) (hdegle b hb) 3)
      _ = (n : ℝ) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hGR : ∑ b ∈ S, (deg b : ℝ) ^ 4 ≤ ∑ b ∈ S, ((Good b).card : ℝ) + 24 * ∑ b ∈ S, (deg b : ℝ) ^ 3 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b hb
    exact_mod_cast hG b hb
  have hTR : ∑ b ∈ S, ((Good b).card : ℝ) ≤ (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3, a4) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
        line[ℝ, a1, b] ∈ L4 ∧ line[ℝ, a2, b] ∈ L4 ∧ line[ℝ, a3, b] ∈ L4 ∧ line[ℝ, a4, b] ∈ L4 ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧ line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧ line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧ line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hT
  have s1 : δ ^ 4 * (n : ℝ) ^ 5 ≤ ∑ b ∈ S, (deg b : ℝ) ^ 4 := by
    have h1 : (δ * (n : ℝ) ^ 2) ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ (mul_nonneg hδ.le (sq_nonneg _)) hA 4
    have h2 : (n : ℝ) ^ 3 * (δ ^ 4 * (n : ℝ) ^ 5) ≤ (n : ℝ) ^ 3 * ∑ b ∈ S, (deg b : ℝ) ^ 4 := by
      calc (n : ℝ) ^ 3 * (δ ^ 4 * (n : ℝ) ^ 5) = (δ * (n : ℝ) ^ 2) ^ 4 := by ring
        _ ≤ D ^ 4 := h1
        _ ≤ _ := hPM
    exact le_of_mul_le_mul_left h2 (pow_pos hnpos 3)
  have s2 : 24 * (n : ℝ) ^ 4 ≤ δ ^ 4 * (n : ℝ) ^ 5 / 2 := by
    have h48 : 48 * (n : ℝ) ^ 4 ≤ δ ^ 4 * n * (n : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right hn48 (pow_nonneg hnpos.le 4)
    have e : δ ^ 4 * (n : ℝ) ^ 5 = δ ^ 4 * n * (n : ℝ) ^ 4 := by ring
    rw [e]
    linarith
  linarith

end OMAProof68612H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17.H1 := OMAProof68612H1.main
