import OMAReductions.R_Erdos101_erdos_101_R16

/-!
# Proof of `Erdos101.erdos_101.R16.H1` (Cubic Hölder / 3-Pencil Supersaturation)

Proves that any finite point set `S ⊆ ℝ²` with `|S| ≥ N(δ)` and at least `δ |S|²` four-point
lines contains at least `c(δ) |S|⁴` rich 3-stars `(b, a₁, a₂, a₃)`.
-/

open EuclideanGeometry Finset
open scoped Classical

private lemma line_eq_of_mem_of_ne {a b u v : ℝ²} (huv : u ≠ v)
    (hu : u ∈ line[ℝ, a, b]) (hv : v ∈ line[ℝ, a, b]) :
    line[ℝ, u, v] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hu hv huv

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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16.H1 := by
  intro δ hδ
  refine ⟨864 * δ ^ 3, by positivity, ⌈1 / δ ^ 3⌉₊ + 1, ?_⟩
  intro S hSN hdense
  set n : ℕ := S.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1 ≤ n := le_trans (by omega) hSN
    exact Nat.cast_pos.mpr h1
  have hn_d3 : 1 ≤ δ ^ 3 * (n : ℝ) := by
    have h1 : (⌈1 / δ ^ 3⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) hSN)
    have h2 : 1 / δ ^ 3 ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    have hpos : 0 < δ ^ 3 := pow_pos hδ 3
    rwa [div_le_iff₀ hpos, mul_comm] at h2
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
  have hcube : 1728 * δ ^ 3 * (n : ℝ) ^ 4 ≤ ∑ b ∈ S, ((N b).card : ℝ) ^ 3 := by
    have hc := cube_sum_le_card_sq_mul_sum_cube S (fun b => ((N b).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    have hsum_eq : ∑ b ∈ S, ((N b).card : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_N
    rw [hsum_eq] at hc
    have hpow : (12 * δ * (n : ℝ) ^ 2) ^ 3 ≤ (E.card : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hE_ge 3
    have hmul : (n : ℝ) ^ 2 * (1728 * δ ^ 3 * (n : ℝ) ^ 4) ≤
        (n : ℝ) ^ 2 * ∑ b ∈ S, ((N b).card : ℝ) ^ 3 := by
      have : (n : ℝ) ^ 2 * (1728 * δ ^ 3 * (n : ℝ) ^ 4) = (12 * δ * (n : ℝ) ^ 2) ^ 3 := by ring
      rw [this]
      exact hpow.trans hc
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hn_pos)
  let Star : Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q =>
      let (b, a1, a2, a3) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b])
  let Sb : ℝ² → Finset (ℝ² × ℝ² × ℝ²) := fun b =>
    ((N b) ×ˢ (N b) ×ˢ (N b)).filter (fun t =>
      line[ℝ, t.1, b] ≠ line[ℝ, t.2.1, b] ∧
      line[ℝ, t.1, b] ≠ line[ℝ, t.2.2, b] ∧
      line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2, b])
  have hSb_inj : ∑ b ∈ S, (Sb b).card ≤ Star.card := by
    have hdisj : (S : Set ℝ²).PairwiseDisjoint (fun b => (Sb b).image (fun t => (b, t.1, t.2.1, t.2.2))) := by
      intro b1 _ b2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hq2
      exact hne (congrArg Prod.fst h2).symm
    have hsub : S.biUnion (fun b => (Sb b).image (fun t => (b, t.1, t.2.1, t.2.2))) ⊆ Star := by
      intro q hq
      obtain ⟨b, hb, hq'⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨⟨a1, a2, a3⟩, ht, rfl⟩ := Finset.mem_image.mp hq'
      have htf := Finset.mem_filter.mp ht
      have hp1 := Finset.mem_product.mp htf.1
      have hp2 := Finset.mem_product.mp hp1.2
      have h1 := Finset.mem_filter.mp hp1.1
      have h2 := Finset.mem_filter.mp hp2.1
      have h3 := Finset.mem_filter.mp hp2.2
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨hb, h1.1, h2.1, h3.1⟩, h1.2.1, h2.2.1, h3.2.1, h1.2.2, h2.2.2, h3.2.2,
        htf.2.1, htf.2.2.1, htf.2.2.2⟩
    calc ∑ b ∈ S, (Sb b).card
        = ∑ b ∈ S, ((Sb b).image (fun t => (b, t.1, t.2.1, t.2.2))).card := by
          refine Finset.sum_congr rfl fun b _ => (Finset.card_image_of_injective _ ?_).symm
          rintro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)
      _ = (S.biUnion (fun b => (Sb b).image (fun t => (b, t.1, t.2.1, t.2.2)))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ Star.card := Finset.card_le_card hsub
  have hSb_lb : ∀ b ∈ S, ((N b).card : ℝ) ^ 3 - 12 * ((N b).card : ℝ) ^ 2 ≤ ((Sb b).card : ℝ) := by
    intro b _
    set M := N b
    let Bad := (M ×ˢ M ×ˢ M).filter (fun t => ¬ (line[ℝ, t.1, b] ≠ line[ℝ, t.2.1, b] ∧
      line[ℝ, t.1, b] ≠ line[ℝ, t.2.2, b] ∧ line[ℝ, t.2.1, b] ≠ line[ℝ, t.2.2, b]))
    have hsplit : (Sb b).card + Bad.card = (M ×ˢ M ×ˢ M).card :=
      Finset.card_filter_add_card_filter_not _
    have hpair_bad : ∀ (p : ℝ²), p ∈ M → (S.filter (· ∈ line[ℝ, p, b])).card = 4 := fun p hp =>
      filter_mem_line_card_eq_four (Finset.mem_filter.mp hp).2.2
    let B12 : Finset (ℝ² × ℝ² × ℝ²) :=
      (M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, u.1, b])).image (fun y => (u.1, y, u.2)))
    let B13 : Finset (ℝ² × ℝ² × ℝ²) :=
      (M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, u.1, b])).image (fun z => (u.1, u.2, z)))
    let B23 : Finset (ℝ² × ℝ² × ℝ²) :=
      (M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, u.2, b])).image (fun z => (u.1, u.2, z)))
    have hB12 : B12.card ≤ 4 * M.card ^ 2 := by
      calc B12.card ≤ ∑ u ∈ M ×ˢ M, ((S.filter (· ∈ line[ℝ, u.1, b])).image (fun y => (u.1, y, u.2))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ M ×ˢ M, 4 := by
            refine Finset.sum_le_sum fun u hu => ?_
            exact (Finset.card_image_le).trans (hpair_bad u.1 (Finset.mem_product.mp hu).1).le
        _ = 4 * M.card ^ 2 := by simp [Finset.card_product, sq, mul_comm]
    have hB13 : B13.card ≤ 4 * M.card ^ 2 := by
      calc B13.card ≤ ∑ u ∈ M ×ˢ M, ((S.filter (· ∈ line[ℝ, u.1, b])).image (fun z => (u.1, u.2, z))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ M ×ˢ M, 4 := by
            refine Finset.sum_le_sum fun u hu => ?_
            exact (Finset.card_image_le).trans (hpair_bad u.1 (Finset.mem_product.mp hu).1).le
        _ = 4 * M.card ^ 2 := by simp [Finset.card_product, sq, mul_comm]
    have hB23 : B23.card ≤ 4 * M.card ^ 2 := by
      calc B23.card ≤ ∑ u ∈ M ×ˢ M, ((S.filter (· ∈ line[ℝ, u.2, b])).image (fun z => (u.1, u.2, z))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ M ×ˢ M, 4 := by
            refine Finset.sum_le_sum fun u hu => ?_
            exact (Finset.card_image_le).trans (hpair_bad u.2 (Finset.mem_product.mp hu).2).le
        _ = 4 * M.card ^ 2 := by simp [Finset.card_product, sq, mul_comm]
    have hbad_sub : Bad ⊆ B12 ∪ B13 ∪ B23 := by
      intro ⟨a1, a2, a3⟩ ht
      have htf := Finset.mem_filter.mp ht
      have hp1 := Finset.mem_product.mp htf.1
      have hp2 := Finset.mem_product.mp hp1.2
      have ha1 := hp1.1
      have ha2 := hp2.1
      have ha3 := hp2.2
      have h2S : a2 ∈ S := (Finset.mem_filter.mp ha2).1
      have h3S : a3 ∈ S := (Finset.mem_filter.mp ha3).1
      by_cases h12 : line[ℝ, a1, b] = line[ℝ, a2, b]
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        refine Finset.mem_biUnion.mpr ⟨(a1, a3), Finset.mem_product.mpr ⟨ha1, ha3⟩,
          Finset.mem_image.mpr ⟨a2, Finset.mem_filter.mpr ⟨h2S, ?_⟩, rfl⟩⟩
        rw [h12]; exact left_mem_affineSpan_pair ℝ a2 b
      · by_cases h13 : line[ℝ, a1, b] = line[ℝ, a3, b]
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_biUnion.mpr ⟨(a1, a2), Finset.mem_product.mpr ⟨ha1, ha2⟩,
            Finset.mem_image.mpr ⟨a3, Finset.mem_filter.mpr ⟨h3S, ?_⟩, rfl⟩⟩
          rw [h13]; exact left_mem_affineSpan_pair ℝ a3 b
        · have h23 : line[ℝ, a2, b] = line[ℝ, a3, b] := by
            by_contra hne; exact htf.2 ⟨h12, h13, hne⟩
          refine Finset.mem_union_right _ ?_
          refine Finset.mem_biUnion.mpr ⟨(a1, a2), Finset.mem_product.mpr ⟨ha1, ha2⟩,
            Finset.mem_image.mpr ⟨a3, Finset.mem_filter.mpr ⟨h3S, ?_⟩, rfl⟩⟩
          rw [h23]; exact left_mem_affineSpan_pair ℝ a3 b
    have hbad_le : Bad.card ≤ 12 * M.card ^ 2 := by
      calc Bad.card
          ≤ (B12 ∪ B13 ∪ B23).card := Finset.card_le_card hbad_sub
        _ ≤ (B12 ∪ B13).card + B23.card := Finset.card_union_le _ _
        _ ≤ B12.card + B13.card + B23.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 12 * M.card ^ 2 := by omega
    rw [Finset.card_product, Finset.card_product] at hsplit
    have hsplitR : ((Sb b).card : ℝ) + (Bad.card : ℝ) = (M.card : ℝ) ^ 3 := by
      have : ((M.card * (M.card * M.card) : ℕ) : ℝ) = (M.card : ℝ) ^ 3 := by push_cast; ring
      rw [← this]
      exact_mod_cast hsplit
    have hbadR : (Bad.card : ℝ) ≤ 12 * (M.card : ℝ) ^ 2 := by exact_mod_cast hbad_le
    linarith
  have hsum_sq : ∑ b ∈ S, ((N b).card : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have h1 : ∑ b ∈ S, ((N b).card : ℝ) ^ 2 ≤ ∑ b ∈ S, (n : ℝ) * ((N b).card : ℝ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hle : ((N b).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) (N b).card]
    rw [← Finset.mul_sum] at h1
    have hsum_eq : ∑ b ∈ S, ((N b).card : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_N
    rw [hsum_eq] at h1
    have h2 : (n : ℝ) * (E.card : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hE_le hn_pos.le
    nlinarith
  have hsum_Star : ∑ b ∈ S, ((N b).card : ℝ) ^ 3 - 12 * ∑ b ∈ S, ((N b).card : ℝ) ^ 2 ≤ (Star.card : ℝ) := by
    have h1 : ∑ b ∈ S, (((N b).card : ℝ) ^ 3 - 12 * ((N b).card : ℝ) ^ 2) ≤ ∑ b ∈ S, ((Sb b).card : ℝ) :=
      Finset.sum_le_sum hSb_lb
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : ∑ b ∈ S, ((Sb b).card : ℝ) ≤ (Star.card : ℝ) := by exact_mod_cast hSb_inj
    exact h1.trans h2
  have h12n3 : 12 * (n : ℝ) ^ 3 ≤ 864 * δ ^ 3 * (n : ℝ) ^ 4 := by
    have h1 : 12 * (n : ℝ) ^ 3 ≤ 12 * (δ ^ 3 * (n : ℝ)) * (n : ℝ) ^ 3 := by
      nlinarith [pow_nonneg hn_pos.le 3]
    nlinarith [pow_nonneg hn_pos.le 3, pow_nonneg hδ.le 3]
  change 864 * δ ^ 3 * (n : ℝ) ^ 4 ≤ (Star.card : ℝ)
  linarith
