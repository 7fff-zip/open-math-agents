import OMAReductions.R_Erdos101_erdos_101_R21

/-!
# Proof of `Erdos101.erdos_101.R21.H1` (Kővári–Sós–Turán `K_{2,3}` / 3-Theta Supersaturation)

Proves that any finite point set `S ⊆ ℝ²` with `|S| ≥ N(δ)` and at least `δ |S|²` four-point
lines contains at least `c(δ) |S|⁵` nondegenerate `K_{2,3}` (3-theta) configurations of
four-point lines.
-/

open EuclideanGeometry Finset
open scoped Classical

private lemma line_eq_of_mem_of_ne {a b u v : ℝ²} (huv : u ≠ v)
    (hu : u ∈ line[ℝ, a, b]) (hv : v ∈ line[ℝ, a, b]) :
    line[ℝ, u, v] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hu hv huv

private lemma line_comm (a b : ℝ²) : line[ℝ, a, b] = line[ℝ, b, a] := by
  rw [Set.pair_comm]

private lemma filter_mem_line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hnc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← hcoe, Set.ncard_coe_finset] at hnc
  exact hnc

private lemma cs_sq_sum_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * (∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have hinner : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      calc ∑ y ∈ s, (f x - f y) ^ 2
          = ∑ y ∈ s, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) :=
            Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ _y ∈ s, (f x) ^ 2) - (∑ y ∈ s, 2 * f x * f y) + ∑ y ∈ s, (f y) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
            simp [Finset.mul_sum, mul_assoc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith

private lemma linesWithPointsFor_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun e => line[ℝ, e.1, e.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
  exact (Finset.finite_toSet _).subset hsub

private lemma cube_sum_le_card_sq_mul_sum_cube {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∑ x ∈ s, f x) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ x ∈ s, (f x) ^ 3 := by
  set A := ∑ x ∈ s, f x
  set B := ∑ x ∈ s, (f x) ^ 2
  set C := ∑ x ∈ s, (f x) ^ 3
  have hA0 : 0 ≤ A := Finset.sum_nonneg hf
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun x hx => pow_nonneg (hf x hx) 3
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · rw [← hAeq]
    have : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [this]
    positivity
  · have hcs := cs_sq_sum_le (s := s) (f := f)
    change A ^ 2 ≤ (s.card : ℝ) * B at hcs
    have hAC : B ^ 2 ≤ A * C := by
      have hnonneg : 0 ≤ ∑ x ∈ s, f x * (A * f x - B) ^ 2 :=
        Finset.sum_nonneg fun x hx => mul_nonneg (hf x hx) (sq_nonneg _)
      have hexp : ∑ x ∈ s, f x * (A * f x - B) ^ 2 = A ^ 2 * C - 2 * A * B ^ 2 + B ^ 2 * A := by
        calc ∑ x ∈ s, f x * (A * f x - B) ^ 2
            = ∑ x ∈ s, (A ^ 2 * (f x) ^ 3 - 2 * A * B * (f x) ^ 2 + B ^ 2 * f x) := by
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = (∑ x ∈ s, A ^ 2 * (f x) ^ 3) - (∑ x ∈ s, 2 * A * B * (f x) ^ 2) +
                ∑ x ∈ s, B ^ 2 * f x := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = A ^ 2 * C - 2 * A * B * B + B ^ 2 * A := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = A ^ 2 * C - 2 * A * B ^ 2 + B ^ 2 * A := by ring
      rw [hexp] at hnonneg
      have hfac : 0 ≤ A * (A * C - B ^ 2) := by linarith
      nlinarith
    have hA4 : A ^ 4 ≤ (s.card : ℝ) ^ 2 * B ^ 2 := by
      have h1 := pow_le_pow_left₀ (sq_nonneg A) hcs 2
      have h2 : (A ^ 2) ^ 2 = A ^ 4 := by ring
      have h3 : ((s.card : ℝ) * B) ^ 2 = (s.card : ℝ) ^ 2 * B ^ 2 := by ring
      linarith
    have hmul : A ^ 4 ≤ (s.card : ℝ) ^ 2 * (A * C) :=
      hA4.trans (mul_le_mul_of_nonneg_left hAC (sq_nonneg _))
    have hmul' : A * A ^ 3 ≤ A * ((s.card : ℝ) ^ 2 * C) := by linarith
    exact le_of_mul_le_mul_left hmul' hApos

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21.H1 := by
  intro δ hδ
  refine ⟨186624 * δ ^ 6, by positivity, max (⌈1 / δ ^ 2⌉₊ + 1) (⌈1 / δ ^ 6⌉₊ + 1), ?_⟩
  intro S hSN hdense
  set n : ℕ := S.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1 ≤ n := le_trans (by omega) hSN
    exact Nat.cast_pos.mpr h1
  have hn_d2 : 1 ≤ δ ^ 2 * (n : ℝ) := by
    have h1 : (⌈1 / δ ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hSN))
    have h2 : 1 / δ ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    rwa [div_le_iff₀ (pow_pos hδ 2), mul_comm] at h2
  have hn_d6 : 1 ≤ δ ^ 6 * (n : ℝ) := by
    have h1 : (⌈1 / δ ^ 6⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hSN))
    have h2 : 1 / δ ^ 6 ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    rwa [div_le_iff₀ (pow_pos hδ 6), mul_comm] at h2
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (linesWithPointsFor_finite S).toFinset
  have hL4_card : (L4.card : ℝ) = ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    have h := Set.ncard_eq_toFinset_card (linesWithPointsFor 4 (S : Set ℝ²)) (linesWithPointsFor_finite S)
    exact_mod_cast h.symm
  let E : Finset (ℝ² × ℝ²) :=
    (S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hE_card : 12 * L4.card ≤ E.card := by
    have hdisj : (L4 : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => ((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)) := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := Finset.mem_filter.mp he1
      have h2 := Finset.mem_filter.mp he2
      have hp1 := Finset.mem_product.mp h1.1
      have hp2 := Finset.mem_product.mp h2.1
      have hL1m : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL1
      have hL2m : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL2
      obtain ⟨⟨a1, _, b1, _, _, rfl⟩, _⟩ := hL1m
      obtain ⟨⟨a2, _, b2, _, _, rfl⟩, _⟩ := hL2m
      have heq1 := line_eq_of_mem_of_ne h1.2 (Finset.mem_filter.mp hp1.1).2 (Finset.mem_filter.mp hp1.2).2
      have heq2 := line_eq_of_mem_of_ne h1.2 (Finset.mem_filter.mp hp2.1).2 (Finset.mem_filter.mp hp2.2).2
      exact hne (heq1.symm.trans heq2)
    have hsub : L4.biUnion (fun L => ((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)) ⊆ E := by
      intro e he
      obtain ⟨L, hL, heL⟩ := Finset.mem_biUnion.mp he
      have hLm : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL
      have h1 := Finset.mem_filter.mp heL
      have hp := Finset.mem_product.mp h1.1
      have ha := Finset.mem_filter.mp hp.1
      have hb := Finset.mem_filter.mp hp.2
      have hLm_save := hLm
      obtain ⟨⟨a0, _, b0, _, _, rfl⟩, _⟩ := hLm
      have hleq := line_eq_of_mem_of_ne h1.2 ha.2 hb.2
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha.1, hb.1⟩, h1.2, hleq.symm ▸ hLm_save⟩
    have hcard_each : ∀ L ∈ L4,
        (((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)).card = 12 := by
      intro L hL
      set P := S.filter (· ∈ L)
      have hP4 : P.card = 4 := filter_mem_line_card_eq_four ((Set.Finite.mem_toFinset _).mp hL)
      have hsplit : ((P ×ˢ P).filter (fun e => e.1 ≠ e.2)).card +
          ((P ×ˢ P).filter (fun e => ¬ e.1 ≠ e.2)).card = (P ×ˢ P).card :=
        Finset.card_filter_add_card_filter_not _
      have hdiag : ((P ×ˢ P).filter (fun e => ¬ e.1 ≠ e.2)).card = P.card := by
        have heq : (P ×ˢ P).filter (fun e => ¬ e.1 ≠ e.2) = P.image (fun x => (x, x)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
          · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
      rw [Finset.card_product, hdiag, hP4] at hsplit
      omega
    calc 12 * L4.card = ∑ _L ∈ L4, 12 := by simp [mul_comm]
      _ = ∑ L ∈ L4, (((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)).card :=
          (Finset.sum_congr rfl hcard_each).symm
      _ = (L4.biUnion (fun L => ((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ E.card := Finset.card_le_card hsub
  have hE_ge : 12 * δ * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have h1 : 12 * (L4.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hE_card
    rw [hL4_card] at h1
    linarith
  have hE_le : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : E.card ≤ (S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product] at h1
    have h2 : (E.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa [sq] using h2
  let N : ℝ² → Finset ℝ² := fun b =>
    S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hsum_N : ∑ b ∈ S, (N b).card = E.card := by
    have h1 : E.card = ∑ b ∈ S, (E.filter (fun e => e.2 = b)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, E, Finset.mem_product]
        constructor
        · rintro ⟨⟨ha, hb⟩, hne, hL⟩; exact ⟨b, hb, ⟨⟨ha, hb⟩, hne, hL⟩, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro e he1 he2
        exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
    rw [h1]
    refine Finset.sum_congr rfl fun b hb => ?_
    have heq : E.filter (fun e => e.2 = b) = (N b).image (fun a => (a, b)) := by
      ext ⟨a, b'⟩
      simp only [Finset.mem_filter, E, Finset.mem_product, N, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, hne, hL⟩, rfl⟩; exact ⟨a, ⟨ha, hne, hL⟩, rfl, rfl⟩
      · rintro ⟨x, ⟨hx, hne, hL⟩, rfl, rfl⟩; exact ⟨⟨⟨hx, hb⟩, hne, hL⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
  have hcs1 : 144 * δ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ b ∈ S, ((N b).card : ℝ) ^ 2 := by
    have hcs := cs_sq_sum_le (s := S) (f := fun b => ((N b).card : ℝ))
    have hsum_eq : ∑ b ∈ S, ((N b).card : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_N
    rw [hsum_eq] at hcs
    have hsq : (12 * δ * (n : ℝ) ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE_ge 2
    have hmul : (n : ℝ) * (144 * δ ^ 2 * (n : ℝ) ^ 3) ≤ (n : ℝ) * ∑ b ∈ S, ((N b).card : ℝ) ^ 2 := by
      have : (n : ℝ) * (144 * δ ^ 2 * (n : ℝ) ^ 3) = (12 * δ * (n : ℝ) ^ 2) ^ 2 := by ring
      rw [this]
      exact hsq.trans hcs
    exact le_of_mul_le_mul_left hmul hn_pos
  let W : Finset (ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S).filter (fun t =>
      let (a, b, c') := t
      a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'])
  have hW_ge : 72 * δ ^ 2 * (n : ℝ) ^ 3 ≤ (W.card : ℝ) := by
    let Wb : ℝ² → Finset (ℝ² × ℝ²) := fun b =>
      ((N b) ×ˢ (N b)).filter (fun p => p.1 ≠ p.2 ∧ line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])
    have hWb_inj : ∑ b ∈ S, (Wb b).card ≤ W.card := by
      have hdisj : (S : Set ℝ²).PairwiseDisjoint (fun b => (Wb b).image (fun p => (p.1, b, p.2))) := by
        intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨p1, _, rfl⟩ := Finset.mem_image.mp ht1
        obtain ⟨p2, _, h2⟩ := Finset.mem_image.mp ht2
        exact hne (congrArg (fun x => x.2.1) h2).symm
      have hsub : S.biUnion (fun b => (Wb b).image (fun p => (p.1, b, p.2))) ⊆ W := by
        intro t ht
        obtain ⟨b, hb, ht'⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨⟨a, c'⟩, hp, rfl⟩ := Finset.mem_image.mp ht'
        have hpf := Finset.mem_filter.mp hp
        have hpp := Finset.mem_product.mp hpf.1
        have ha := Finset.mem_filter.mp hpp.1
        have hc' := Finset.mem_filter.mp hpp.2
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        refine ⟨⟨ha.1, hb, hc'.1⟩, ha.2.1, hc'.2.1.symm, hpf.2.1, ha.2.2, ?_, hpf.2.2⟩
        rw [line_comm]
        exact hc'.2.2
      calc ∑ b ∈ S, (Wb b).card
          = ∑ b ∈ S, ((Wb b).image (fun p => (p.1, b, p.2))).card := by
            refine Finset.sum_congr rfl fun b _ => (Finset.card_image_of_injective _ ?_).symm
            rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2
        _ = (S.biUnion (fun b => (Wb b).image (fun p => (p.1, b, p.2)))).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ W.card := Finset.card_le_card hsub
    have hWb_lb : ∀ b ∈ S, ((N b).card : ℝ) ^ 2 - 4 * ((N b).card : ℝ) ≤ ((Wb b).card : ℝ) := by
      intro b _
      have hsplit : (Wb b).card +
          (((N b) ×ˢ (N b)).filter (fun p => ¬ (p.1 ≠ p.2 ∧ line[ℝ, p.1, b] ≠ line[ℝ, b, p.2]))).card =
          ((N b) ×ˢ (N b)).card :=
        Finset.card_filter_add_card_filter_not _
      have hbad_le : (((N b) ×ˢ (N b)).filter
          (fun p => ¬ (p.1 ≠ p.2 ∧ line[ℝ, p.1, b] ≠ line[ℝ, b, p.2]))).card ≤ 4 * (N b).card := by
        have hbad_sub : ((N b) ×ˢ (N b)).filter
            (fun p => ¬ (p.1 ≠ p.2 ∧ line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])) ⊆
            (N b).biUnion (fun a => (S.filter (· ∈ line[ℝ, a, b])).image (fun c' => (a, c'))) := by
          intro ⟨a, c'⟩ hp
          have hpf := Finset.mem_filter.mp hp
          have hpp := Finset.mem_product.mp hpf.1
          have hc' := Finset.mem_filter.mp hpp.2
          rw [Finset.mem_biUnion]
          refine ⟨a, hpp.1, Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr ⟨hc'.1, ?_⟩, rfl⟩⟩
          by_cases hac : a = c'
          · rw [← hac]; exact left_mem_affineSpan_pair ℝ a b
          · have hleq : line[ℝ, a, b] = line[ℝ, b, c'] := by
              by_contra hne; exact hpf.2 ⟨hac, hne⟩
            rw [hleq]
            exact right_mem_affineSpan_pair ℝ b c'
        calc (((N b) ×ˢ (N b)).filter _).card
            ≤ ((N b).biUnion (fun a => (S.filter (· ∈ line[ℝ, a, b])).image (fun c' => (a, c')))).card :=
              Finset.card_le_card hbad_sub
          _ ≤ ∑ a ∈ N b, ((S.filter (· ∈ line[ℝ, a, b])).image (fun c' => (a, c'))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ N b, 4 := by
              refine Finset.sum_le_sum fun a ha => ?_
              exact (Finset.card_image_le).trans (filter_mem_line_card_eq_four (Finset.mem_filter.mp ha).2.2).le
          _ = 4 * (N b).card := by simp [mul_comm]
      rw [Finset.card_product] at hsplit
      have hsplitR : ((Wb b).card : ℝ) +
          ((((N b) ×ˢ (N b)).filter
            (fun p => ¬ (p.1 ≠ p.2 ∧ line[ℝ, p.1, b] ≠ line[ℝ, b, p.2]))).card : ℝ) =
          ((N b).card : ℝ) ^ 2 := by
        have : (((N b).card * (N b).card : ℕ) : ℝ) = ((N b).card : ℝ) ^ 2 := by push_cast; ring
        rw [← this]
        exact_mod_cast hsplit
      have hbadR : ((((N b) ×ˢ (N b)).filter
          (fun p => ¬ (p.1 ≠ p.2 ∧ line[ℝ, p.1, b] ≠ line[ℝ, b, p.2]))).card : ℝ) ≤
          4 * ((N b).card : ℝ) := by exact_mod_cast hbad_le
      linarith
    have hsum_W : ∑ b ∈ S, ((N b).card : ℝ) ^ 2 - 4 * (E.card : ℝ) ≤ (W.card : ℝ) := by
      have h1 : ∑ b ∈ S, (((N b).card : ℝ) ^ 2 - 4 * ((N b).card : ℝ)) ≤ ∑ b ∈ S, ((Wb b).card : ℝ) :=
        Finset.sum_le_sum hWb_lb
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
      have hsum_eq : ∑ b ∈ S, ((N b).card : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_N
      rw [hsum_eq] at h1
      have h2 : ∑ b ∈ S, ((Wb b).card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hWb_inj
      exact h1.trans h2
    have h4n2 : 4 * (E.card : ℝ) ≤ 72 * δ ^ 2 * (n : ℝ) ^ 3 := by
      have h1 : 4 * (n : ℝ) ^ 2 ≤ 4 * (δ ^ 2 * (n : ℝ)) * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
      linarith
    linarith
  have hW_le : (W.card : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h1 : W.card ≤ (S ×ˢ S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, Finset.card_product] at h1
    have h2 : (W.card : ℝ) ≤ ((n * (n * n) : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa [pow_succ, pow_zero, mul_assoc] using h2
  -- Group W by endpoint pair p = (a, c') ∈ S ×ˢ S and apply cubic Hölder
  let M : ℝ² × ℝ² → Finset ℝ² := fun p => S.filter (fun b => (p.1, b, p.2) ∈ W)
  have hsum_M : ∑ p ∈ S ×ˢ S, (M p).card = W.card := by
    have h1 : W.card = ∑ p ∈ S ×ˢ S, (W.filter (fun t => (t.1, t.2.2) = p)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, b, c'⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro hW
          have hmem := (Finset.mem_filter.mp hW).1
          have h1 := Finset.mem_product.mp hmem
          have h2 := Finset.mem_product.mp h1.2
          exact ⟨(a, c'), ⟨h1.1, h2.2⟩, hW, rfl⟩
        · rintro ⟨_, _, hW, _⟩; exact hW
      · intro p1 _ p2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    rw [h1]
    refine Finset.sum_congr rfl fun ⟨a, c'⟩ _ => ?_
    have heq : W.filter (fun t => (t.1, t.2.2) = (a, c')) = (M (a, c')).image (fun b => (a, b, c')) := by
      ext ⟨a', b', c''⟩
      simp only [Finset.mem_filter, M, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hW, rfl, rfl⟩
        have hbS : b' ∈ S := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hW).1).2).1
        exact ⟨b', ⟨hbS, hW⟩, rfl, rfl, rfl⟩
      · rintro ⟨b, ⟨_, hW⟩, rfl, rfl, rfl⟩
        exact ⟨hW, rfl, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj (Prod.mk.inj h).2).1)]
  have hcubeM : 373248 * δ ^ 6 * (n : ℝ) ^ 5 ≤ ∑ p ∈ S ×ˢ S, ((M p).card : ℝ) ^ 3 := by
    have hc := cube_sum_le_card_sq_mul_sum_cube (S ×ˢ S) (fun p => ((M p).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    have hsum_eq : ∑ p ∈ S ×ˢ S, ((M p).card : ℝ) = (W.card : ℝ) := by exact_mod_cast hsum_M
    have hcard_prod : ((S ×ˢ S).card : ℝ) = (n : ℝ) ^ 2 := by
      rw [Finset.card_product]; push_cast; ring
    rw [hsum_eq, hcard_prod] at hc
    have hpow : (72 * δ ^ 2 * (n : ℝ) ^ 3) ^ 3 ≤ (W.card : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hW_ge 3
    have hmul : (n : ℝ) ^ 4 * (373248 * δ ^ 6 * (n : ℝ) ^ 5) ≤
        (n : ℝ) ^ 4 * ∑ p ∈ S ×ˢ S, ((M p).card : ℝ) ^ 3 := by
      have h1 : (n : ℝ) ^ 4 * (373248 * δ ^ 6 * (n : ℝ) ^ 5) = (72 * δ ^ 2 * (n : ℝ) ^ 3) ^ 3 := by ring
      have h2 : ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
      rw [h1, ← h2]
      exact hpow.trans hc
    exact le_of_mul_le_mul_left hmul (pow_pos hn_pos 4)
  let K23 : Finset (ℝ² × ℝ² × ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q =>
      let (a, c', b1, b2, b3) := q
      a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
      line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
      line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
      line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b3] ≠ line[ℝ, b3, c'])
  let Tp : ℝ² × ℝ² → Finset (ℝ² × ℝ² × ℝ²) := fun p =>
    ((M p) ×ˢ (M p) ×ˢ (M p)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hTp_inj : ∑ p ∈ S ×ˢ S, (Tp p).card ≤ K23.card := by
    have hdisj : ((S ×ˢ S : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²)).PairwiseDisjoint
        (fun p => (Tp p).image (fun t => (p.1, p.2, t.1, t.2.1, t.2.2))) := by
      intro p1 _ p2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hq2
      apply hne
      simp only [Prod.mk.injEq] at h2; exact Prod.ext h2.1.symm h2.2.1.symm
    have hsub : (S ×ˢ S).biUnion (fun p => (Tp p).image (fun t => (p.1, p.2, t.1, t.2.1, t.2.2))) ⊆ K23 := by
      intro q hq
      obtain ⟨⟨a, c'⟩, hp, hq'⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨⟨b1, b2, b3⟩, ht, rfl⟩ := Finset.mem_image.mp hq'
      have htf := Finset.mem_filter.mp ht
      have hpp1 := Finset.mem_product.mp htf.1
      have hpp2 := Finset.mem_product.mp hpp1.2
      have hb1 := Finset.mem_filter.mp hpp1.1
      have hb2 := Finset.mem_filter.mp hpp2.1
      have hb3 := Finset.mem_filter.mp hpp2.2
      have hw1 := (Finset.mem_filter.mp hb1.2).2
      have hw2 := (Finset.mem_filter.mp hb2.2).2
      have hw3 := (Finset.mem_filter.mp hb3.2).2
      have hpa := Finset.mem_product.mp hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨hpa.1, hpa.2, hb1.1, hb2.1, hb3.1⟩,
        hw1.2.2.1, htf.2.1, htf.2.2.1, htf.2.2.2,
        hw1.1, hw1.2.1, hw2.1, hw2.2.1, hw3.1, hw3.2.1,
        hw1.2.2.2.1, hw1.2.2.2.2.1, hw1.2.2.2.2.2,
        hw2.2.2.2.1, hw2.2.2.2.2.1, hw2.2.2.2.2.2,
        hw3.2.2.2.1, hw3.2.2.2.2.1, hw3.2.2.2.2.2⟩
    calc ∑ p ∈ S ×ˢ S, (Tp p).card
        = ∑ p ∈ S ×ˢ S, ((Tp p).image (fun t => (p.1, p.2, t.1, t.2.1, t.2.2))).card := by
          refine Finset.sum_congr rfl fun p _ => (Finset.card_image_of_injective _ ?_).symm
          rintro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 h.2.2.2.2)
      _ = ((S ×ˢ S).biUnion (fun p => (Tp p).image (fun t => (p.1, p.2, t.1, t.2.1, t.2.2)))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ K23.card := Finset.card_le_card hsub
  have hTp_lb : ∀ p ∈ S ×ˢ S, ((M p).card : ℝ) ^ 3 - 3 * ((M p).card : ℝ) ^ 2 ≤ ((Tp p).card : ℝ) := by
    intro p _
    set A := M p
    let Bad := (A ×ˢ A ×ˢ A).filter (fun t => ¬ (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2))
    have hsplit : (Tp p).card + Bad.card = (A ×ˢ A ×ˢ A).card :=
      Finset.card_filter_add_card_filter_not _
    let D12 := (A ×ˢ A).image (fun u => (u.1, u.1, u.2))
    let D13 := (A ×ˢ A).image (fun u => (u.1, u.2, u.1))
    let D23 := (A ×ˢ A).image (fun u => (u.1, u.2, u.2))
    have hbad_sub : Bad ⊆ D12 ∪ D13 ∪ D23 := by
      intro ⟨x, y, z⟩ ht
      have htf := Finset.mem_filter.mp ht
      have hp1 := Finset.mem_product.mp htf.1
      have hp2 := Finset.mem_product.mp hp1.2
      by_cases h12 : x = y
      · subst h12; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, z), Finset.mem_product.mpr ⟨hp1.1, hp2.2⟩, rfl⟩))
      · by_cases h13 : x = z
        · subst h13; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hp1.1, hp2.1⟩, rfl⟩))
        · have h23 : y = z := by by_contra hne; exact htf.2 ⟨h12, h13, hne⟩
          subst h23; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hp1.1, hp2.1⟩, rfl⟩)
    have hbad_le : Bad.card ≤ 3 * A.card ^ 2 := by
      have h1 := Finset.card_le_card hbad_sub
      have u1 := Finset.card_union_le (D12 ∪ D13) D23
      have u2 := Finset.card_union_le D12 D13
      have d1 : D12.card ≤ A.card ^ 2 := by
        simpa [Finset.card_product, sq] using (Finset.card_image_le (s := A ×ˢ A) (f := fun u : ℝ² × ℝ² => (u.1, u.1, u.2)))
      have d2 : D13.card ≤ A.card ^ 2 := by
        simpa [Finset.card_product, sq] using (Finset.card_image_le (s := A ×ˢ A) (f := fun u : ℝ² × ℝ² => (u.1, u.2, u.1)))
      have d3 : D23.card ≤ A.card ^ 2 := by
        simpa [Finset.card_product, sq] using (Finset.card_image_le (s := A ×ˢ A) (f := fun u : ℝ² × ℝ² => (u.1, u.2, u.2)))
      omega
    rw [Finset.card_product, Finset.card_product] at hsplit
    have hsplitR : ((Tp p).card : ℝ) + (Bad.card : ℝ) = (A.card : ℝ) ^ 3 := by
      have : ((A.card * (A.card * A.card) : ℕ) : ℝ) = (A.card : ℝ) ^ 3 := by push_cast; ring
      rw [← this]
      exact_mod_cast hsplit
    have hbadR : (Bad.card : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 := by exact_mod_cast hbad_le
    linarith
  have hsum_sqM : ∑ p ∈ S ×ˢ S, ((M p).card : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
    have h1 : ∑ p ∈ S ×ˢ S, ((M p).card : ℝ) ^ 2 ≤ ∑ p ∈ S ×ˢ S, (n : ℝ) * ((M p).card : ℝ) := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hle : ((M p).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) (M p).card]
    rw [← Finset.mul_sum] at h1
    have hsum_eq : ∑ p ∈ S ×ˢ S, ((M p).card : ℝ) = (W.card : ℝ) := by exact_mod_cast hsum_M
    rw [hsum_eq] at h1
    have h2 : (n : ℝ) * (W.card : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hW_le hn_pos.le
    nlinarith
  have hsum_K23 : ∑ p ∈ S ×ˢ S, ((M p).card : ℝ) ^ 3 - 3 * ∑ p ∈ S ×ˢ S, ((M p).card : ℝ) ^ 2 ≤ (K23.card : ℝ) := by
    have h1 : ∑ p ∈ S ×ˢ S, (((M p).card : ℝ) ^ 3 - 3 * ((M p).card : ℝ) ^ 2) ≤ ∑ p ∈ S ×ˢ S, ((Tp p).card : ℝ) :=
      Finset.sum_le_sum hTp_lb
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : ∑ p ∈ S ×ˢ S, ((Tp p).card : ℝ) ≤ (K23.card : ℝ) := by exact_mod_cast hTp_inj
    exact h1.trans h2
  have h3n4 : 3 * (n : ℝ) ^ 4 ≤ 186624 * δ ^ 6 * (n : ℝ) ^ 5 := by
    have h1 : 3 * (n : ℝ) ^ 4 ≤ 3 * (δ ^ 6 * (n : ℝ)) * (n : ℝ) ^ 4 := by
      nlinarith [pow_nonneg hn_pos.le 4]
    nlinarith [pow_nonneg hn_pos.le 5, pow_nonneg hδ.le 6]
  change 186624 * δ ^ 6 * (n : ℝ) ^ 5 ≤ (K23.card : ℝ)
  linarith
