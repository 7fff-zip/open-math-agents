import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R1

/-!
Eliminate horizontal triples and split by nonzero slope sign in
`Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R1.H2`:
1. Close `d < 2` and `1 < δ` unconditionally.
2. Prove that horizontal triples (`(t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1`) determine unique horizontal lines,
   so by `InjOn (fun t => line[ℝ, t.1, t.2.1])` there are at most `S.card ≤ n` horizontal triples.
3. Remove horizontal triples (for `n ≥ 4 / δ`, at least `(3 * δ / 4) * n ^ 2` remain, and every
   remaining triple has all three `1`-coordinates pairwise distinct) and split by the nonzero slope
   sign `((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0)` into positive-slope
   (`H1`) and negative-slope (`H2`) halves with density `δ' = δ / 3`.
4. Re-derive the high-degree `y₀` witness (via pigeonhole and injectivity of `e ↦ e.1` on the
   `y₀`-fiber) and the Cauchy-Schwarz second-moment lower bound on the winning half.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma horiz_line_eq {p q p' q' : ℝ²}
    (hpq : p 0 ≠ q 0) (hpq' : p' 0 ≠ q' 0)
    (hy1 : p 1 = q 1) (hy2 : p' 1 = q' 1) (hy : p 1 = p' 1) :
    line[ℝ, p, q] = line[ℝ, p', q'] := by
  have hchar : ∀ a b : ℝ², a 0 ≠ b 0 → a 1 = b 1 →
      ∀ x : ℝ², x ∈ line[ℝ, a, b] ↔ x 1 = a 1 := by
    intro a b hab hay x
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply_module, hay]; ring
    · intro hxy
      refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (x 0 - a 0) / (b 0 - a 0)) * a 0 + (x 0 - a 0) / (b 0 - a 0) * b 0 = x 0
        have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
        field_simp [hne]
        ring
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (x 0 - a 0) / (b 0 - a 0)) * a 1 + (x 0 - a 0) / (b 0 - a 0) * b 1 = x 1
        rw [← hay, hxy]
        ring
  ext x
  rw [hchar p q hpq hy1 x, hchar p' q' hpq' hy2 x, hy]

private lemma distinct_y_of_nonhoriz {p q r : ℝ²}
    (hx12 : p 0 ≠ q 0) (hx13 : p 0 ≠ r 0) (hx23 : q 0 ≠ r 0)
    (hy12 : p 1 ≠ q 1) (hcol : Collinear ℝ ({p, q, r} : Set ℝ²)) :
    p 1 ≠ r 1 ∧ q 1 ≠ r 1 := by
  have hpq : p ≠ q := fun h => hx12 (congrArg (· 0) h)
  have hmem : r ∈ line[ℝ, p, q] :=
    Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hpq
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have hr0 : r 0 = (1 - t) * p 0 + t * q 0 := by
    have := congrArg (· 0) ht.symm
    simpa [AffineMap.lineMap_apply_module] using this
  have hr1 : r 1 = (1 - t) * p 1 + t * q 1 := by
    have := congrArg (· 1) ht.symm
    simpa [AffineMap.lineMap_apply_module] using this
  constructor
  · intro heq
    have hmul : t * (q 1 - p 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with ht0 | hq
    · subst ht0; apply hx13; linarith
    · exact hy12 (by linarith)
  · intro heq
    have hmul : (1 - t) * (p 1 - q 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with ht1 | hq
    · have : t = 1 := by linarith
      subst this; apply hx23; linarith
    · exact hy12 (by linarith)

private lemma fiber_stats {S : Finset ℝ²} {T' : Finset (S × S × S)} {δ' : ℝ} {n : ℕ}
    (hδ' : 0 < δ') (hn : 1 ≤ n) (hSn : S.card ≤ n) (hT' : δ' * (n : ℝ) ^ 2 ≤ (T'.card : ℝ))
    (hinj : (T' : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)])) :
    (∃ y₀ : S, δ' * (S.card : ℝ) ≤ ((T'.filter (fun e => e.2.1 = y₀)).card : ℝ) ∧
      ((T'.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
        (T'.filter (fun e => e.2.1 = y₀)).card) ∧
    δ' ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, ((T'.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 := by
  have hsum_nat : ∑ y : S, (T'.filter (fun e => e.2.1 = y)).card = T'.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp
    · intro y1 _ y2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      exact hne (h1.symm.trans h2)
  have hsum_r : ∑ y : S, ((T'.filter (fun e => e.2.1 = y)).card : ℝ) = (T'.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hT0 : T' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e _
      exact Finset.notMem_empty (e.1 : ℝ²) (hSe ▸ e.1.2)
    rw [hT0] at hT'
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    simp only [Finset.card_empty, Nat.cast_zero] at hT'
    nlinarith
  have hSn_r : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
  have hT'_S : δ' * (S.card : ℝ) ^ 2 ≤ (T'.card : ℝ) := by
    have : (S.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  constructor
  · by_contra hno
    push Not at hno
    have hlt_all : ∀ y : S, ((T'.filter (fun e => e.2.1 = y)).card : ℝ) < δ' * (S.card : ℝ) := by
      intro y
      by_contra hge
      have hge' : δ' * (S.card : ℝ) ≤ ((T'.filter (fun e => e.2.1 = y)).card : ℝ) := not_lt.mp hge
      have himg : ((T'.filter (fun e => e.2.1 = y)).image (fun e => e.1)).card =
          (T'.filter (fun e => e.2.1 = y)).card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb h
        dsimp only at h
        have ham := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        have hbm := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        have h2 : a.2.1 = b.2.1 := ham.2.trans hbm.2.symm
        exact hinj (Finset.mem_coe.mpr ham.1) (Finset.mem_coe.mpr hbm.1) (by simp only [h, h2])
      exact hno y hge' himg
    have huniv_ne : (Finset.univ : Finset S).Nonempty := by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hS_pos
      exact ⟨⟨p, hp⟩, Finset.mem_univ _⟩
    have hlt_sum : ∑ y : S, ((T'.filter (fun e => e.2.1 = y)).card : ℝ) <
        ∑ _y : S, (δ' * (S.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne (fun y _ => hlt_all y)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hlt_sum
    linarith
  · have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
      (f := fun y : S => ((T'.filter (fun e => e.2.1 = y)).card : ℝ))
    simp only [Finset.card_univ, Fintype.card_coe, hsum_r] at hcs
    have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
    have hsq : (δ' * (S.card : ℝ) ^ 2) ^ 2 ≤ (T'.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hT'_S 2
    nlinarith

private def Goal (F : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧
  let I := Set.Ioo (-r) r
  ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
  ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
  Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧ (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
  (∀ x ∈ I, eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
    eval (fun i => e.symm !₂[x, β x] i) F = 0 ∧ eval (fun i => e.symm !₂[x, γ x] i) F = 0) ∧
  (∀ L : AffineSubspace ℝ ℝ², ∀ a b q : ℝ², a ≠ b → a ∈ L → b ∈ L → q ∈ L →
    ∀ u ∈ I, ∀ v ∈ I, ∀ y ∈ I,
    ¬ ((a = !₂[u, α u] ∧ b = !₂[v, α v] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, β u] ∧ b = !₂[v, β v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, γ u] ∧ b = !₂[v, γ v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
  (∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I,
    Collinear ℝ ({!₂[u, α u], !₂[v, β v], !₂[w, γ w]} : Set ℝ²) ↔ f₁ u + f₂ v + f₃ w = 0)

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → 3 * δ ≤ 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
    (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T.card →
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    T.card ≤ S.card ^ 2 →
    (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
      (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
      0 < ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) ∧
      Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
    (∃ y₀ : S, δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
      ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card = (T.filter (fun e => e.2.1 = y₀)).card) →
    (∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card) →
    δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 →
    Goal F

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → 3 * δ ≤ 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
    (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T.card →
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    T.card ≤ S.card ^ 2 →
    (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
      (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
      ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) < 0 ∧
      Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
    (∃ y₀ : S, δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
      ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card = (T.filter (fun e => e.2.1 = y₀)).card) →
    (∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card) →
    δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 →
    Goal F

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R1.H2 := by
  intro h1 h2 d δ hδ
  by_cases hd2 : d < 2
  · refine ⟨1, fun n _ S _ F _ hF2 hFd _ _ _ _ _ _ _ _ _ => ?_⟩
    omega
  push Not at hd2
  by_cases hδ1 : 1 < δ
  · refine ⟨1, fun n hn S hSn F _ _ _ _ T hT _ hTle _ _ _ _ => ?_⟩
    have h1 : (T.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hTle
    have h2 : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith
  push Not at hδ1
  obtain ⟨N1, hN1⟩ := h1 d hd2 (δ / 3) (by linarith) (by linarith)
  obtain ⟨N2, hN2⟩ := h2 d hd2 (δ / 3) (by linarith) (by linarith)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 / δ)
  refine ⟨max (max 1 N0) (max N1 N2), ?_⟩
  intro n hn S hSn F hF hF2 hFd hSF T hT hinj hTle hprop _ hdeg _
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN0 : N0 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let Thoriz := T.filter fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1
  have hhoriz_le : Thoriz.card ≤ S.card := by
    have hcard_img : (S.image (fun p : ℝ² => p 1)).card ≤ S.card := Finset.card_image_le
    refine le_trans ?_ hcard_img
    apply Finset.card_le_card_of_injOn (fun t : S × S × S => (t.1 : ℝ²) 1)
    · intro t _
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(t.1 : ℝ²), t.1.2, rfl⟩)
    · intro a ha b hb h
      dsimp only at h
      have ham := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      have hbm := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hpa := hprop a ham.1
      have hpb := hprop b hbm.1
      have hline := horiz_line_eq hpa.1 hpb.1 ham.2 hbm.2 h
      exact hinj (Finset.mem_coe.mpr ham.1) (Finset.mem_coe.mpr hbm.1) hline
  let Tpos := T.filter fun t =>
    0 < ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0)
  let Tneg := T.filter fun t =>
    ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) < 0
  have hcov : T.card ≤ Thoriz.card + Tpos.card + Tneg.card := by
    have hsub : T ⊆ Thoriz ∪ (Tpos ∪ Tneg) := by
      intro t ht
      simp only [Thoriz, Tpos, Tneg, Finset.mem_union, Finset.mem_filter]
      by_cases hy : (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1
      · exact Or.inl ⟨ht, hy⟩
      · have hp := hprop t ht
        have h0 : (t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hp.1.symm
        have h1 : (t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        have hmul := mul_ne_zero h1 h0
        rcases lt_or_gt_of_ne hmul with hlt | hgt
        · exact Or.inr (Or.inr ⟨ht, hlt⟩)
        · exact Or.inr (Or.inl ⟨ht, hgt⟩)
    calc T.card ≤ (Thoriz ∪ (Tpos ∪ Tneg)).card := Finset.card_le_card hsub
      _ ≤ Thoriz.card + (Tpos ∪ Tneg).card := Finset.card_union_le _ _
      _ ≤ Thoriz.card + (Tpos.card + Tneg.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = Thoriz.card + Tpos.card + Tneg.card := by omega
  have h4_le : (4 : ℝ) ≤ δ * (n : ℝ) := by
    have h1 : 4 / δ < (N0 : ℝ) := hN0
    have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN0
    have h3 : 4 / δ < (n : ℝ) := lt_of_lt_of_le h1 h2
    have h4 := (div_lt_iff₀ hδ).mp h3
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hhoriz_r : (Thoriz.card : ℝ) ≤ (δ / 4) * (n : ℝ) ^ 2 := by
    have h1 : (Thoriz.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhoriz_le.trans hSn
    nlinarith
  have hcov_r : (T.card : ℝ) ≤ (Thoriz.card : ℝ) + (Tpos.card : ℝ) + (Tneg.card : ℝ) := by
    exact_mod_cast hcov
  have hsum_pn : (3 * δ / 4) * (n : ℝ) ^ 2 ≤ (Tpos.card : ℝ) + (Tneg.card : ℝ) := by linarith
  by_cases hpos_big : (δ / 3) * (n : ℝ) ^ 2 ≤ (Tpos.card : ℝ)
  · have hsub : Tpos ⊆ T := Finset.filter_subset _ T
    have hinj' := hinj.mono (Finset.coe_subset.mpr hsub)
    have hstats := fiber_stats (by linarith) hn1 hSn hpos_big hinj'
    exact hN1 n hnN1 S hSn F hF hF2 hFd hSF Tpos hpos_big hinj'
      ((Finset.card_le_card hsub).trans hTle)
      (fun t ht => by
        have htm := Finset.mem_filter.mp ht
        have hp := hprop t htm.1
        have hy12 : (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 := by
          intro heq; have hm := htm.2; rw [heq, sub_self, zero_mul] at hm; exact lt_irrefl 0 hm
        have hdy := distinct_y_of_nonhoriz hp.1 hp.2.1 hp.2.2.1 hy12 hp.2.2.2
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hy12, hdy.1, hdy.2, htm.2, hp.2.2.2⟩)
      hstats.1
      (fun y => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg y))
      hstats.2
  · have hneg_big : (δ / 3) * (n : ℝ) ^ 2 ≤ (Tneg.card : ℝ) := by nlinarith
    have hsub : Tneg ⊆ T := Finset.filter_subset _ T
    have hinj' := hinj.mono (Finset.coe_subset.mpr hsub)
    have hstats := fiber_stats (by linarith) hn1 hSn hneg_big hinj'
    exact hN2 n hnN2 S hSn F hF hF2 hFd hSF Tneg hneg_big hinj'
      ((Finset.card_le_card hsub).trans hTle)
      (fun t ht => by
        have htm := Finset.mem_filter.mp ht
        have hp := hprop t htm.1
        have hy12 : (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 := by
          intro heq; have hm := htm.2; rw [heq, sub_self, zero_mul] at hm; exact lt_irrefl 0 hm
        have hdy := distinct_y_of_nonhoriz hp.1 hp.2.1 hp.2.2.1 hy12 hp.2.2.2
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hy12, hdy.1, hdy.2, htm.2, hp.2.2.2⟩)
      hstats.1
      (fun y => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg y))
      hstats.2

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R1_H2_R1
