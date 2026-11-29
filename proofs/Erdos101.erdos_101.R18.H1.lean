import OMAReductions.R_Erdos101_erdos_101_R18
import Mathlib
namespace OMAProof68652H1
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

lemma core {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hR : ∀ x y, R x y → R y x) (θ : ℝ) :
    ∀ k : ℕ, ∀ T : Finset α, T.card = k → ∃ T' ⊆ T,
      (((T ×ˢ T).filter (fun p => R p.1 p.2)).card : ℝ) ≤
        ((T' ×ˢ T').filter (fun p => R p.1 p.2)).card + 2 * θ * ((T.card : ℝ) - T'.card) ∧
      ∀ v ∈ T', θ ≤ ((T'.filter (fun a => R v a)).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro T hT
    refine ⟨T, subset_refl _, by simp, ?_⟩
    intro v hv
    rw [Finset.card_eq_zero.mp hT] at hv
    simp at hv
  | succ k ih =>
    intro T hT
    by_cases hall : ∀ v ∈ T, θ ≤ ((T.filter (fun a => R v a)).card : ℝ)
    · exact ⟨T, subset_refl _, by simp, hall⟩
    push Not at hall
    obtain ⟨v, hvT, hv⟩ := hall
    have hT1 : (T.erase v).card = k := by rw [Finset.card_erase_of_mem hvT, hT]; rfl
    obtain ⟨T', hT'1, hE, hmin⟩ := ih (T.erase v) hT1
    refine ⟨T', hT'1.trans (Finset.erase_subset _ _), ?_, hmin⟩
    have hsub : (T ×ˢ T).filter (fun p => R p.1 p.2) ⊆
        ((T.erase v ×ˢ T.erase v).filter (fun p => R p.1 p.2) ∪
          (T.filter (fun a => R v a)).image (fun a => (v, a))) ∪
          (T.filter (fun a => R v a)).image (fun a => (a, v)) := by
      rintro ⟨x, y⟩ hp
      obtain ⟨hxy, hr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      simp only at hx hy hr
      by_cases h1 : x = v
      · subst h1
        apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hr⟩, rfl⟩
      by_cases h2 : y = v
      · subst h2
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hR _ _ hr⟩, rfl⟩
      apply Finset.mem_union_left; apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨h1, hx⟩, Finset.mem_erase.mpr ⟨h2, hy⟩⟩, hr⟩
    have hc := Finset.card_le_card hsub
    have u1 := Finset.card_union_le (((T.erase v ×ˢ T.erase v).filter (fun p => R p.1 p.2) ∪
          (T.filter (fun a => R v a)).image (fun a => (v, a))))
          ((T.filter (fun a => R v a)).image (fun a => (a, v)))
    have u2 := Finset.card_union_le ((T.erase v ×ˢ T.erase v).filter (fun p => R p.1 p.2))
          ((T.filter (fun a => R v a)).image (fun a => (v, a)))
    have i1 := Finset.card_image_le (s := T.filter (fun a => R v a)) (f := fun a => (v, a))
    have i2 := Finset.card_image_le (s := T.filter (fun a => R v a)) (f := fun a => (a, v))
    have key : ((T ×ˢ T).filter (fun p => R p.1 p.2)).card ≤
        ((T.erase v ×ˢ T.erase v).filter (fun p => R p.1 p.2)).card +
          2 * (T.filter (fun a => R v a)).card := by omega
    have keyR : (((T ×ˢ T).filter (fun p => R p.1 p.2)).card : ℝ) ≤
        ((T.erase v ×ˢ T.erase v).filter (fun p => R p.1 p.2)).card +
          2 * ((T.filter (fun a => R v a)).card : ℝ) := by exact_mod_cast key
    have hTc : (T.card : ℝ) = (T.erase v).card + 1 := by
      rw [hT, hT1]; push_cast; ring
    rw [hTc]
    nlinarith

theorem main : OMA.R_Erdos101_erdos_101_R18.H1 := by
  intro δ hδ
  refine ⟨δ ^ 3 / 128, by positivity, ⌈32 / δ⌉₊ + 1, ?_⟩
  intro S hN hL
  set n := S.card with hn
  set L4 := linesWithPointsFor 4 (S : Set ℝ²) with hL4
  have hRs : ∀ x y : ℝ², (x ≠ y ∧ line[ℝ, x, y] ∈ L4) → (y ≠ x ∧ line[ℝ, y, x] ∈ L4) :=
    fun x y h => ⟨h.1.symm, lsymm x y ▸ h.2⟩
  -- many adjacent ordered pairs
  have hA : δ * (n : ℝ) ^ 2 ≤ (((S ×ˢ S).filter (fun ab : ℝ² × ℝ² =>
        ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4)).card : ℝ) := by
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
    have h5 : (L4.ncard : ℝ) ≤ (((S ×ˢ S).filter (fun ab : ℝ² × ℝ² =>
        ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4)).card : ℝ) := by exact_mod_cast h2.trans h3
    linarith
  set θ : ℝ := δ * n / 4 with hθ
  obtain ⟨T, hTS, hE, hmin⟩ := core (fun x y : ℝ² => x ≠ y ∧ line[ℝ, x, y] ∈ L4) hRs θ n S rfl
  set E := (T ×ˢ T).filter (fun p : ℝ² × ℝ² => p.1 ≠ p.2 ∧ line[ℝ, p.1, p.2] ∈ L4) with hEdef
  have hES : (((S ×ˢ S).filter (fun ab : ℝ² × ℝ² =>
        ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4)).card : ℝ) ≤
      (((S ×ˢ S).filter (fun p : ℝ² × ℝ² => p.1 ≠ p.2 ∧ line[ℝ, p.1, p.2] ∈ L4)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h1, h2⟩)
  have hET : (((T ×ˢ T).filter (fun p : ℝ² × ℝ² => p.1 ≠ p.2 ∧ line[ℝ, p.1, p.2] ∈ L4)).card : ℝ) ≤
      (E.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h1, h2⟩)
  -- arithmetic facts
  have hnN : (⌈32 / δ⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hN
  have hceil := Nat.le_ceil (32 / δ)
  have hn32 : 32 ≤ δ * n := by
    have h1 : 32 / δ ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ 32 / δ := by positivity
    linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hTn : (T.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_card hTS
  have hEbig : δ * (n : ℝ) ^ 2 / 2 ≤ E.card := by
    have : 2 * θ * ((n : ℝ) - T.card) ≤ 2 * θ * n :=
      mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)])
        (by linarith)
    have e2 : 2 * θ * (n : ℝ) = δ * (n : ℝ) ^ 2 / 2 := by rw [hθ]; ring
    linarith
  -- left and right extensions of an edge
  set Aset : ℝ² × ℝ² → Finset ℝ² := fun e => (T.filter (fun a => e.1 ≠ a ∧ line[ℝ, e.1, a] ∈ L4)).filter
      (fun a => line[ℝ, a, e.1] ≠ line[ℝ, e.1, e.2]) with hAset
  set Dset : ℝ² × ℝ² → Finset ℝ² := fun e => (T.filter (fun d => e.2 ≠ d ∧ line[ℝ, e.2, d] ∈ L4)).filter
      (fun d => line[ℝ, e.2, d] ≠ line[ℝ, e.1, e.2]) with hDset
  have hAbig : ∀ e ∈ E, δ * n / 8 ≤ ((Aset e).card : ℝ) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    obtain ⟨heT1, -⟩ := Finset.mem_product.mp he1
    have hdeg := hmin e.1 heT1
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := T.filter (fun a => e.1 ≠ a ∧ line[ℝ, e.1, a] ∈ L4))
      (fun a => line[ℝ, a, e.1] ≠ line[ℝ, e.1, e.2])
    have hbad : ((T.filter (fun a => e.1 ≠ a ∧ line[ℝ, e.1, a] ∈ L4)).filter
        (fun a => ¬ line[ℝ, a, e.1] ≠ line[ℝ, e.1, e.2])).card ≤ 4 := by
      apply fib4 _ id (line[ℝ, e.1, e.2])
      · intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        refine ⟨hTS (Finset.mem_filter.mp ha1).1, ?_, he2.2⟩
        show a ∈ line[ℝ, e.1, e.2]
        rw [← not_not.mp ha2]
        exact left_mem_affineSpan_pair ℝ _ _
      · exact Set.injOn_id _
    have hdeg' : ((T.filter (fun a => e.1 ≠ a ∧ line[ℝ, e.1, a] ∈ L4)).card : ℝ) ≤
        (Aset e).card + 4 := by
      have : (T.filter (fun a => e.1 ≠ a ∧ line[ℝ, e.1, a] ∈ L4)).card ≤ (Aset e).card + 4 := by
        have hcov : T.filter (fun a => e.1 ≠ a ∧ line[ℝ, e.1, a] ∈ L4) ⊆ Aset e ∪
            (T.filter (fun a => e.1 ≠ a ∧ line[ℝ, e.1, a] ∈ L4)).filter (fun a => ¬ line[ℝ, a, e.1] ≠ line[ℝ, e.1, e.2]) := by
          intro x hx
          by_cases hc : line[ℝ, x, e.1] ≠ line[ℝ, e.1, e.2]
          · exact Finset.mem_union_left _ (by rw [hAset]; exact Finset.mem_filter.mpr ⟨hx, hc⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hc⟩)
        have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        omega
      exact_mod_cast this
    have hdeg2 : θ ≤ ((T.filter (fun a => e.1 ≠ a ∧ line[ℝ, e.1, a] ∈ L4)).card : ℝ) := by
      refine hdeg.trans (le_of_eq ?_)
      norm_cast
    rw [hθ] at hdeg2
    linarith
  have hDbig : ∀ e ∈ E, δ * n / 8 ≤ ((Dset e).card : ℝ) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    obtain ⟨-, heT2⟩ := Finset.mem_product.mp he1
    have hdeg := hmin e.2 heT2
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := T.filter (fun d => e.2 ≠ d ∧ line[ℝ, e.2, d] ∈ L4))
      (fun d => line[ℝ, e.2, d] ≠ line[ℝ, e.1, e.2])
    have hbad : ((T.filter (fun d => e.2 ≠ d ∧ line[ℝ, e.2, d] ∈ L4)).filter
        (fun d => ¬ line[ℝ, e.2, d] ≠ line[ℝ, e.1, e.2])).card ≤ 4 := by
      apply fib4 _ id (line[ℝ, e.1, e.2])
      · intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        refine ⟨hTS (Finset.mem_filter.mp ha1).1, ?_, he2.2⟩
        show a ∈ line[ℝ, e.1, e.2]
        rw [← not_not.mp ha2]
        exact right_mem_affineSpan_pair ℝ _ _
      · exact Set.injOn_id _
    have hdeg' : ((T.filter (fun d => e.2 ≠ d ∧ line[ℝ, e.2, d] ∈ L4)).card : ℝ) ≤
        (Dset e).card + 4 := by
      have : (T.filter (fun d => e.2 ≠ d ∧ line[ℝ, e.2, d] ∈ L4)).card ≤ (Dset e).card + 4 := by
        have hcov : T.filter (fun d => e.2 ≠ d ∧ line[ℝ, e.2, d] ∈ L4) ⊆ Dset e ∪
            (T.filter (fun d => e.2 ≠ d ∧ line[ℝ, e.2, d] ∈ L4)).filter (fun d => ¬ line[ℝ, e.2, d] ≠ line[ℝ, e.1, e.2]) := by
          intro x hx
          by_cases hc : line[ℝ, e.2, x] ≠ line[ℝ, e.1, e.2]
          · exact Finset.mem_union_left _ (by rw [hDset]; exact Finset.mem_filter.mpr ⟨hx, hc⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hc⟩)
        have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        omega
      exact_mod_cast this
    have hdeg2 : θ ≤ ((T.filter (fun d => e.2 ≠ d ∧ line[ℝ, e.2, d] ∈ L4)).card : ℝ) := by
      refine hdeg.trans (le_of_eq ?_)
      norm_cast
    rw [hθ] at hdeg2
    linarith
  -- the paths contain all extended edges
  set P := fun e : ℝ² × ℝ² => ((Aset e) ×ˢ (Dset e)).image
      (fun xy : ℝ² × ℝ² => (xy.1, e.1, e.2, xy.2)) with hP
  have hPc : ∀ e, (P e).card = (Aset e).card * (Dset e).card := by
    intro e
    rw [hP, Finset.card_image_of_injective, Finset.card_product]
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.2
  have hdisj : (E : Set (ℝ² × ℝ²)).PairwiseDisjoint P := by
    intro e _ e' _ hne
    refine Finset.disjoint_left.mpr (fun q h1 h2 => hne ?_)
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨t', -, he⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.2.1.symm he.2.2.1.symm
  have hsubP : E.biUnion P ⊆ (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d]) := by
    intro q hq
    obtain ⟨⟨b, c⟩, he, hqe⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp hqe
    obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨haT, hba, hbaL⟩ := Finset.mem_filter.mp ha1
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdT, hcd, hcdL⟩ := Finset.mem_filter.mp hd1
    obtain ⟨he1, hbc, hbcL⟩ := Finset.mem_filter.mp he
    obtain ⟨hbT, hcT⟩ := Finset.mem_product.mp he1
    simp only at ha2 hd2 hba hbaL hcd hcdL hbc hbcL hbT hcT
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_product]
      exact ⟨hTS haT, hTS hbT, hTS hcT, hTS hdT⟩
    · refine ⟨hba.symm, hbc, hcd, lsymm b a ▸ hbaL, hbcL, hcdL, ha2, fun h => hd2 h.symm⟩
  have hcount : (E.card : ℝ) * ((δ * n / 8) * (δ * n / 8)) ≤ ((E.biUnion P).card : ℝ) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    calc (E.card : ℝ) * ((δ * n / 8) * (δ * n / 8)) = ∑ _e ∈ E, (δ * n / 8) * (δ * n / 8) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ E, ((P e).card : ℝ) := by
          apply Finset.sum_le_sum
          intro e he
          rw [hPc e, Nat.cast_mul]
          exact mul_le_mul (hAbig e he) (hDbig e he) (by linarith) (Nat.cast_nonneg _)
  have hfin : ((E.biUnion P).card : ℝ) ≤ (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubP
  have hsq : 0 ≤ (δ * n / 8) * (δ * n / 8) := by
    have : 0 ≤ δ * n / 8 := by linarith
    exact mul_nonneg this this
  have hlast : δ ^ 3 / 128 * (n : ℝ) ^ 4 ≤ (E.card : ℝ) * ((δ * n / 8) * (δ * n / 8)) := by
    calc δ ^ 3 / 128 * (n : ℝ) ^ 4 = (δ * (n : ℝ) ^ 2 / 2) * ((δ * n / 8) * (δ * n / 8)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hEbig hsq
  linarith

end OMAProof68652H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18.H1 := OMAProof68652H1.main
