import OMAReductions.R_Erdos101_erdos_101_R14
import Mathlib

namespace OMAProof67867H1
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

theorem main : OMA.R_Erdos101_erdos_101_R14.H1 := by
  intro δ hδ
  refine ⟨δ ^ 4 / 8, by positivity, ⌈8 / δ ^ 2 + 72 / δ ^ 4⌉₊ + 1, ?_⟩
  intro S hN hL
  set n := S.card with hn
  set L4 := linesWithPointsFor 4 (S : Set ℝ²) with hL4
  set deg : ℝ² → ℕ := fun b => (S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ L4)).card with hdeg
  set Pb : ℝ² → Finset (ℝ² × ℝ²) := fun b => (S ×ˢ S).filter (fun ac =>
    (ac.1 ≠ b ∧ line[ℝ, ac.1, b] ∈ L4) ∧ (b ≠ ac.2 ∧ line[ℝ, b, ac.2] ∈ L4) ∧
      line[ℝ, ac.1, b] ≠ line[ℝ, b, ac.2]) with hPb
  set pc : ℝ² × ℝ² → ℕ := fun ac => (S.filter (fun b =>
    (ac.1 ≠ b ∧ line[ℝ, ac.1, b] ∈ L4) ∧ (b ≠ ac.2 ∧ line[ℝ, b, ac.2] ∈ L4) ∧
      line[ℝ, ac.1, b] ≠ line[ℝ, b, ac.2])).card with hpc
  -- Step A: many adjacent pairs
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
      simp only [hdeg, Finset.card_filter]
    have h5 : (L4.ncard : ℝ) ≤ ∑ b ∈ S, (deg b : ℝ) := by
      rw [← Nat.cast_sum, ← h4]
      exact_mod_cast h2.trans h3
    linarith
  -- Step B: per-vertex path count
  have hB : ∀ b ∈ S, deg b * deg b ≤ (Pb b).card + 4 * deg b := by
    intro b hb
    set A1 := S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ L4) with hA1
    set A2 := S.filter (fun c => b ≠ c ∧ line[ℝ, b, c] ∈ L4) with hA2
    have hA2c : A2.card = deg b := by
      rw [hdeg]
      congr 1
      apply Finset.filter_congr
      intro c _
      rw [lsymm b c, ne_comm]
    have hNN : (A1 ×ˢ A2).card = deg b * deg b := by rw [Finset.card_product, hA2c]
    have hsplit := Finset.card_filter_add_card_filter_not (s := A1 ×ˢ A2)
      (fun ac : ℝ² × ℝ² => line[ℝ, ac.1, b] ≠ line[ℝ, b, ac.2])
    have hle1 : ((A1 ×ˢ A2).filter (fun ac : ℝ² × ℝ² => line[ℝ, ac.1, b] ≠ line[ℝ, b, ac.2])).card
        ≤ (Pb b).card := by
      apply Finset.card_le_card
      intro ac hac
      obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hac
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      obtain ⟨h1S, h1E⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, h2E⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1S, h2S⟩, h1E, h2E, hne⟩
    have hle2 : ((A1 ×ˢ A2).filter (fun ac : ℝ² × ℝ² =>
        ¬ line[ℝ, ac.1, b] ≠ line[ℝ, b, ac.2])).card ≤ 4 * deg b := by
      refine (Finset.card_le_mul_card_image (f := fun ac : ℝ² × ℝ² => ac.1) _ 4 ?_).trans ?_
      · intro a _
        apply fib4 _ (fun ac : ℝ² × ℝ² => ac.2) (line[ℝ, a, b])
        · intro ac hac
          obtain ⟨hac1, hfa⟩ := Finset.mem_filter.mp hac
          obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hac1
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          rw [not_not] at heq
          refine ⟨(Finset.mem_filter.mp h2).1, ?_, ?_⟩
          · rw [← hfa, heq]
            exact right_mem_affineSpan_pair ℝ _ _
          · rw [← hfa]
            exact (Finset.mem_filter.mp h1).2.2
        · intro x hx y hy hxy
          have hx1 := (Finset.mem_filter.mp hx).2
          have hy1 := (Finset.mem_filter.mp hy).2
          exact Prod.ext (hx1.trans hy1.symm) hxy
      · apply Nat.mul_le_mul_left
        rw [hdeg]
        apply Finset.card_le_card
        intro a ha
        obtain ⟨ac, hac, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hac).1).1
    omega
  -- Step C: total paths
  have hC : ∑ ac ∈ S ×ˢ S, pc ac = ∑ b ∈ S, (Pb b).card := by
    simp only [hpc, hPb, Finset.card_filter]
    exact Finset.sum_comm
  -- Step D: closed walks through two fixed endpoints
  set Good4 := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    ((q.1 ≠ q.2.1 ∧ line[ℝ, q.1, q.2.1] ∈ L4) ∧ (q.2.1 ≠ q.2.2.1 ∧ line[ℝ, q.2.1, q.2.2.1] ∈ L4) ∧
      line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.1, q.2.2.1]) ∧
    ((q.1 ≠ q.2.2.2 ∧ line[ℝ, q.1, q.2.2.2] ∈ L4) ∧
      (q.2.2.2 ≠ q.2.2.1 ∧ line[ℝ, q.2.2.2, q.2.2.1] ∈ L4) ∧
      line[ℝ, q.1, q.2.2.2] ≠ line[ℝ, q.2.2.2, q.2.2.1])) with hGood4
  have hD : Good4.card = ∑ ac ∈ S ×ˢ S, pc ac * pc ac := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.2.1))
      (t := S ×ˢ S)]
    · apply Finset.sum_congr rfl
      intro ac hac
      rw [hpc]
      simp only
      rw [← Finset.card_product]
      apply Finset.card_nbij' (fun q => (q.2.1, q.2.2.2)) (fun bd => (ac.1, bd.1, ac.2, bd.2))
      · intro q hq
        obtain ⟨hq1, hqf⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq2, hP1, hP2⟩ := Finset.mem_filter.mp hq1
        simp only [Finset.mem_product] at hq2
        rw [← hqf]
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq2.2.1, hP1⟩,
          Finset.mem_filter.mpr ⟨hq2.2.2.2, hP2⟩⟩
      · intro bd hbd
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hbd
        obtain ⟨h1S, h1P⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2S, h2P⟩ := Finset.mem_filter.mp h2
        obtain ⟨haS, hcS⟩ := Finset.mem_product.mp hac
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, h1P, h2P⟩, rfl⟩
        simp only [Finset.mem_product]
        exact ⟨haS, h1S, hcS, h2S⟩
      · intro q hq
        have hqf := (Finset.mem_filter.mp hq).2
        simp only at hqf ⊢
        rw [← hqf]
      · intro bd _
        rfl
    · intro q hq
      have h := (Finset.mem_filter.mp hq).1
      simp only [Finset.mem_product] at h
      exact Finset.mem_product.mpr ⟨h.1, h.2.2.1⟩
  -- Step E: degenerate walks
  set T := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    let (a, b, c', d) := q
    a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
    line[ℝ, a, b] ∈ L4 ∧ line[ℝ, b, c'] ∈ L4 ∧ line[ℝ, c', d] ∈ L4 ∧ line[ℝ, d, a] ∈ L4 ∧
    line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧ line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
    line[ℝ, c', d] ≠ line[ℝ, d, a] ∧ line[ℝ, d, a] ≠ line[ℝ, a, b]) with hT
  have hE : Good4.card ≤ T.card + 9 * (n * (n * n)) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Good4)
      (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1 ≠ q.2.2.2 ∧
        line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
        line[ℝ, q.2.2.2, q.1] ≠ line[ℝ, q.1, q.2.1])
    have hgood : (Good4.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1 ≠ q.2.2.2 ∧
        line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
        line[ℝ, q.2.2.2, q.1] ≠ line[ℝ, q.1, q.2.1])).card ≤ T.card := by
      apply Finset.card_le_card
      rintro ⟨a, b, c, d⟩ hq
      obtain ⟨hq1, hbd, hbc, hda⟩ := Finset.mem_filter.mp hq
      obtain ⟨hS, ⟨⟨hab, hab4⟩, ⟨hbc', hbc4⟩, habc⟩, ⟨⟨had, had4⟩, ⟨hdc, hdc4⟩, hadc⟩⟩ :=
        Finset.mem_filter.mp hq1
      refine Finset.mem_filter.mpr ⟨hS, ?_⟩
      simp only at hbd hbc hda hab hab4 hbc' hbc4 habc had had4 hdc hdc4 hadc ⊢
      have hac : a ≠ c := by
        rintro rfl
        exact habc (lsymm _ _)
      rw [lsymm c d, lsymm d a] at *
      exact ⟨hab, hbc', fun h => hdc h.symm, fun h => had h.symm, hac, hbd, hab4, hbc4, hdc4,
        had4, habc, hbc, fun h => hadc (by rw [lsymm a d, h, lsymm]), hda⟩
    have hbad : (Good4.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => ¬ (q.2.1 ≠ q.2.2.2 ∧
        line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
        line[ℝ, q.2.2.2, q.1] ≠ line[ℝ, q.1, q.2.1]))).card ≤ 9 * (n * (n * n)) := by
      have hsub : Good4.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => ¬ (q.2.1 ≠ q.2.2.2 ∧
          line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
          line[ℝ, q.2.2.2, q.1] ≠ line[ℝ, q.1, q.2.1])) ⊆
          (Good4.filter (fun q => q.2.1 = q.2.2.2) ∪
            Good4.filter (fun q => line[ℝ, q.2.1, q.2.2.1] = line[ℝ, q.2.2.1, q.2.2.2])) ∪
            Good4.filter (fun q => line[ℝ, q.2.2.2, q.1] = line[ℝ, q.1, q.2.1]) := by
        intro q hq
        obtain ⟨hq1, hn⟩ := Finset.mem_filter.mp hq
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h1 : q.2.1 = q.2.2.2
        · exact Or.inl (Or.inl ⟨hq1, h1⟩)
        by_cases h2 : line[ℝ, q.2.1, q.2.2.1] = line[ℝ, q.2.2.1, q.2.2.2]
        · exact Or.inl (Or.inr ⟨hq1, h2⟩)
        by_cases h3 : line[ℝ, q.2.2.2, q.1] = line[ℝ, q.1, q.2.1]
        · exact Or.inr ⟨hq1, h3⟩
        exact absurd ⟨h1, h2, h3⟩ hn
      have hS3 : (S ×ˢ S ×ˢ S).card = n * (n * n) := by
        rw [Finset.card_product, Finset.card_product]
      have himg : ∀ s ⊆ Good4, (s.image (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.1, q.2.2.1))).card
          ≤ n * (n * n) := by
        intro s hs
        rw [← hS3]
        apply Finset.card_le_card
        intro t ht
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
        have h := (Finset.mem_filter.mp (hs hq)).1
        simp only [Finset.mem_product] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      have hb1 : (Good4.filter (fun q => q.2.1 = q.2.2.2)).card ≤ n * (n * n) := by
        refine le_trans ?_ (himg (Good4.filter (fun q => q.2.1 = q.2.2.2)) (Finset.filter_subset _ _))
        apply le_of_eq
        symm
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        have hx2 := (Finset.mem_filter.mp hx).2
        have hy2 := (Finset.mem_filter.mp hy).2
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨e1, e2, e3⟩ := hxy
        exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (by rw [← hx2, ← hy2, e2])))
      have hb2 : (Good4.filter (fun q => line[ℝ, q.2.1, q.2.2.1] = line[ℝ, q.2.2.1, q.2.2.2])).card
          ≤ 4 * (n * (n * n)) := by
        refine (Finset.card_le_mul_card_image (f := fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.1, q.2.2.1)) _ 4 ?_).trans
          (Nat.mul_le_mul_left 4 (himg (Good4.filter (fun q =>
            line[ℝ, q.2.1, q.2.2.1] = line[ℝ, q.2.2.1, q.2.2.2])) (Finset.filter_subset _ _)))
        intro t _
        apply fib4 _ (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.2) (line[ℝ, t.2.1, t.2.2])
        · intro q hq
          obtain ⟨hq1, hqt⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq2, heq⟩ := Finset.mem_filter.mp hq1
          obtain ⟨hS, ⟨-, ⟨-, hbc4⟩, -⟩, -⟩ := Finset.mem_filter.mp hq2
          simp only [Finset.mem_product] at hS
          rw [← hqt]
          refine ⟨hS.2.2.2, ?_, hbc4⟩
          simp only
          rw [heq]
          exact right_mem_affineSpan_pair ℝ _ _
        · intro x hx y hy hxy
          have hx2 := (Finset.mem_filter.mp hx).2
          have hy2 := (Finset.mem_filter.mp hy).2
          rw [← hy2] at hx2
          simp only [Prod.mk.injEq] at hx2
          exact Prod.ext hx2.1 (Prod.ext hx2.2.1 (Prod.ext hx2.2.2 hxy))
      have hb3 : (Good4.filter (fun q => line[ℝ, q.2.2.2, q.1] = line[ℝ, q.1, q.2.1])).card
          ≤ 4 * (n * (n * n)) := by
        refine (Finset.card_le_mul_card_image (f := fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.1, q.2.2.1)) _ 4 ?_).trans
          (Nat.mul_le_mul_left 4 (himg (Good4.filter (fun q =>
            line[ℝ, q.2.2.2, q.1] = line[ℝ, q.1, q.2.1])) (Finset.filter_subset _ _)))
        intro t _
        apply fib4 _ (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.2) (line[ℝ, t.1, t.2.1])
        · intro q hq
          obtain ⟨hq1, hqt⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq2, heq⟩ := Finset.mem_filter.mp hq1
          obtain ⟨hS, ⟨⟨-, hab4⟩, -, -⟩, -⟩ := Finset.mem_filter.mp hq2
          simp only [Finset.mem_product] at hS
          rw [← hqt]
          refine ⟨hS.2.2.2, ?_, hab4⟩
          simp only
          rw [← heq]
          exact left_mem_affineSpan_pair ℝ _ _
        · intro x hx y hy hxy
          have hx2 := (Finset.mem_filter.mp hx).2
          have hy2 := (Finset.mem_filter.mp hy).2
          rw [← hy2] at hx2
          simp only [Prod.mk.injEq] at hx2
          exact Prod.ext hx2.1 (Prod.ext hx2.2.1 (Prod.ext hx2.2.2 hxy))
      have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      omega
    omega
  -- Step F: real arithmetic
  have hnN : (⌈8 / δ ^ 2 + 72 / δ ^ 4⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hN
  have hceil := Nat.le_ceil (8 / δ ^ 2 + 72 / δ ^ 4)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hδ4 : 0 < δ ^ 4 := by positivity
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ 8 / δ ^ 2 + 72 / δ ^ 4 := by positivity
    linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hn8 : 8 ≤ δ ^ 2 * n := by
    have h1 : 8 / δ ^ 2 ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ 72 / δ ^ 4 := by positivity
      linarith
    rw [div_le_iff₀ hδ2] at h1
    linarith
  have hn72 : 72 ≤ δ ^ 4 * n := by
    have h1 : 72 / δ ^ 4 ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ 8 / δ ^ 2 := by positivity
      linarith
    rw [div_le_iff₀ hδ4] at h1
    linarith
  set D : ℝ := ∑ b ∈ S, (deg b : ℝ) with hDdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun b _ => Nat.cast_nonneg _)
  have hDle : D ≤ (n : ℝ) ^ 2 := by
    have : ∀ b ∈ S, (deg b : ℝ) ≤ n := fun b _ => by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc D ≤ ∑ _b ∈ S, (n : ℝ) := Finset.sum_le_sum this
      _ = (n : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, sq]
  have hCS1 : D ^ 2 ≤ n * ∑ b ∈ S, (deg b : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hBsum : ∑ b ∈ S, (deg b : ℝ) ^ 2 ≤ (∑ b ∈ S, ((Pb b).card : ℝ)) + 4 * D := by
    rw [hDdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b hb
    have := hB b hb
    rw [sq]
    exact_mod_cast this
  set Pt : ℝ := ∑ ac ∈ S ×ˢ S, (pc ac : ℝ) with hPt
  have hPtC : Pt = ∑ b ∈ S, ((Pb b).card : ℝ) := by
    rw [hPt]; exact_mod_cast hC
  have hCS2 : Pt ^ 2 ≤ (n * n : ℕ) * ∑ ac ∈ S ×ˢ S, (pc ac : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := S ×ˢ S) (f := fun ac => (pc ac : ℝ))
    rwa [Finset.card_product] at this
  have hX : (Good4.card : ℝ) = ∑ ac ∈ S ×ˢ S, (pc ac : ℝ) ^ 2 := by
    rw [hD]; push_cast; simp only [sq]
  have hER : (Good4.card : ℝ) ≤ T.card + 9 * ((n : ℝ) * (n * n)) := by exact_mod_cast hE
  push_cast at hCS2
  -- chain
  have s1 : δ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ b ∈ S, (deg b : ℝ) ^ 2 := by
    have h1 : (δ * (n : ℝ) ^ 2) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
    have h2 : (n : ℝ) * (δ ^ 2 * (n : ℝ) ^ 3) ≤ n * ∑ b ∈ S, (deg b : ℝ) ^ 2 := by
      calc (n : ℝ) * (δ ^ 2 * (n : ℝ) ^ 3) = (δ * (n : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ D ^ 2 := h1
        _ ≤ _ := hCS1
    exact le_of_mul_le_mul_left h2 hnpos
  have s2 : δ ^ 2 * (n : ℝ) ^ 3 / 2 ≤ Pt := by
    have h8 : 8 * (n : ℝ) ^ 2 ≤ δ ^ 2 * n * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hn8 (by positivity)
    have e : δ ^ 2 * (n : ℝ) ^ 3 = δ ^ 2 * n * (n : ℝ) ^ 2 := by ring
    rw [hPtC]
    linarith
  have s3 : δ ^ 4 * (n : ℝ) ^ 4 / 4 ≤ Good4.card := by
    have h1 : (δ ^ 2 * (n : ℝ) ^ 3 / 2) ^ 2 ≤ Pt ^ 2 := pow_le_pow_left₀ (by positivity) s2 2
    have h2 : ((n : ℝ) * n) * (δ ^ 4 * (n : ℝ) ^ 4 / 4) ≤ ((n : ℝ) * n) * Good4.card := by
      rw [hX]
      calc ((n : ℝ) * n) * (δ ^ 4 * (n : ℝ) ^ 4 / 4) = (δ ^ 2 * (n : ℝ) ^ 3 / 2) ^ 2 := by ring
        _ ≤ Pt ^ 2 := h1
        _ ≤ _ := hCS2
    exact le_of_mul_le_mul_left h2 (by positivity)
  have s4 : 9 * ((n : ℝ) * (n * n)) ≤ δ ^ 4 * (n : ℝ) ^ 4 / 8 := by
    have h72 : 72 * (n : ℝ) ^ 3 ≤ δ ^ 4 * n * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hn72 (by positivity)
    have e1 : 9 * ((n : ℝ) * (n * n)) = 72 * (n : ℝ) ^ 3 / 8 := by ring
    have e2 : δ ^ 4 * (n : ℝ) ^ 4 / 8 = δ ^ 4 * n * (n : ℝ) ^ 3 / 8 := by ring
    rw [e1, e2]
    linarith
  linarith

end OMAProof67867H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14.H1 := OMAProof67867H1.main
