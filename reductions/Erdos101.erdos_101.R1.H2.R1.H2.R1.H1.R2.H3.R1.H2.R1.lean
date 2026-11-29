import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1

/-!
Eliminate horizontal triples, peel low-degree vertices, and split by slope sign in
`Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R1.H2`:
1. Close `d < 2` and `1 < ρ` unconditionally (from `2 ≤ F.totalDegree ≤ d` and `T2.card ≤ S.card ^ 2 ≤ n ^ 2`).
2. Prove that any horizontal triple (`(t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1`) determines the horizontal line
   `{x : ℝ² | x 1 = (t.1 : ℝ²) 1}`, so by `InjOn (fun t => line[ℝ, t.1, t.2.1])` there are at most
   `S.card ≤ n` horizontal triples in `T2`.
3. Remove horizontal triples (for `n ≥ 4 / ρ`, at least `(3 * ρ / 4) * n ^ 2` remain, and every
   remaining triple has all three `1`-coordinates pairwise distinct) and split by the nonzero slope
   sign `((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0)`.
4. Apply an unconditional iterative degree-peeling lemma to the larger slope-sign half to restore
   linear per-vertex degree lower bounds `(ρ' / 3) * n` on all three coordinates with `ρ' = ρ / 12`,
   splitting into positive-slope (`H1`) and negative-slope (`H2`) subgoals.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma mem_line_iff_exists_lineMap {p q x : ℝ²} :
    x ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, AffineMap.lineMap p q t = x :=
  mem_affineSpan_pair_iff_exists_lineMap_eq

private lemma horiz_line_eq {p q p' q' : ℝ²}
    (hpq : p 0 ≠ q 0) (hpq' : p' 0 ≠ q' 0)
    (hy1 : p 1 = q 1) (hy2 : p' 1 = q' 1) (hy : p 1 = p' 1) :
    line[ℝ, p, q] = line[ℝ, p', q'] := by
  have hchar : ∀ a b : ℝ², a 0 ≠ b 0 → a 1 = b 1 →
      ∀ x : ℝ², x ∈ line[ℝ, a, b] ↔ x 1 = a 1 := by
    intro a b hab hay x
    rw [mem_line_iff_exists_lineMap]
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
  obtain ⟨t, ht⟩ := mem_line_iff_exists_lineMap.mp hmem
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

private lemma peel_triples {S : Finset ℝ²} (T0 : Finset (S × S × S)) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ T' ⊆ T0,
      (T0.card : ℝ) - 3 * (S.card : ℝ) * τ ≤ (T'.card : ℝ) ∧
      ∀ t ∈ T',
        τ ≤ ((T'.filter (·.1 = t.1)).card : ℝ) ∧
        τ ≤ ((T'.filter (·.2.1 = t.2.1)).card : ℝ) ∧
        τ ≤ ((T'.filter (·.2.2 = t.2.2)).card : ℝ) := by
  have hrec : ∀ k : ℕ, ∀ T : Finset (S × S × S), T.card ≤ k → T ⊆ T0 →
      (T0.card : ℝ) - (T.card : ℝ) ≤
        ((3 * S.card - ((T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
          (T.image (fun t => t.2.2)).card) : ℕ) : ℝ) * τ →
      ∃ T' ⊆ T0,
        (T0.card : ℝ) - 3 * (S.card : ℝ) * τ ≤ (T'.card : ℝ) ∧
        ∀ t ∈ T',
          τ ≤ ((T'.filter (·.1 = t.1)).card : ℝ) ∧
          τ ≤ ((T'.filter (·.2.1 = t.2.1)).card : ℝ) ∧
          τ ≤ ((T'.filter (·.2.2 = t.2.2)).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro T hTk hTsub hinv
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hTk)
      subst hT0
      refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
      simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Finset.image_empty, add_zero,
        Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat] at hinv ⊢
      linarith
    | succ k ih =>
      intro T hTk hTsub hinv
      by_cases hall : ∀ t ∈ T,
          τ ≤ ((T.filter (·.1 = t.1)).card : ℝ) ∧
          τ ≤ ((T.filter (·.2.1 = t.2.1)).card : ℝ) ∧
          τ ≤ ((T.filter (·.2.2 = t.2.2)).card : ℝ)
      · refine ⟨T, hTsub, ?_, hall⟩
        have hle3 : ((3 * S.card - ((T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
            (T.image (fun t => t.2.2)).card) : ℕ) : ℝ) ≤ 3 * (S.card : ℝ) := by
          have : 3 * S.card - ((T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
              (T.image (fun t => t.2.2)).card) ≤ 3 * S.card := Nat.sub_le _ _
          exact_mod_cast this
        nlinarith
      · push Not at hall
        obtain ⟨t0, ht0, hbad⟩ := hall
        have himg_le : ∀ f : S × S × S → S, (T.image f).card ≤ S.card := fun f => by
          simpa using (Finset.card_le_univ (T.image f))
        have hsum_le : (T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
            (T.image (fun t => t.2.2)).card ≤ 3 * S.card := by
          have h1 := himg_le Prod.fst
          have h2 := himg_le (fun t => t.2.1)
          have h3 := himg_le (fun t => t.2.2)
          omega
        by_cases h1 : ((T.filter (·.1 = t0.1)).card : ℝ) < τ
        · let T' := T.filter (fun t => t.1 ≠ t0.1)
          have hT'_sub : T' ⊆ T := Finset.filter_subset _ T
          have hsplit : (T.filter (·.1 = t0.1)).card + T'.card = T.card := by
            rw [← Finset.card_union_of_disjoint
              (Finset.disjoint_filter.mpr (fun _ _ ha hb => hb ha))]
            congr 1; ext t; by_cases h : t.1 = t0.1 <;> simp [T', h]
          have hpos : 0 < (T.filter (·.1 = t0.1)).card :=
            Finset.card_pos.mpr ⟨t0, Finset.mem_filter.mpr ⟨ht0, rfl⟩⟩
          have hdrop : (T'.image Prod.fst).card + 1 ≤ (T.image Prod.fst).card := by
            have hsub : T'.image Prod.fst ⊆ (T.image Prod.fst).erase t0.1 := by
              intro y hy
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
              have htm := Finset.mem_filter.mp ht
              exact Finset.mem_erase.mpr ⟨htm.2, Finset.mem_image.mpr ⟨t, htm.1, rfl⟩⟩
            have hmem : t0.1 ∈ T.image Prod.fst := Finset.mem_image.mpr ⟨t0, ht0, rfl⟩
            have hce := Finset.card_erase_add_one hmem
            have hle := Finset.card_le_card hsub
            omega
          have hsub2 : (T'.image (fun t => t.2.1)).card ≤ (T.image (fun t => t.2.1)).card :=
            Finset.card_le_card (Finset.image_subset_image hT'_sub)
          have hsub3 : (T'.image (fun t => t.2.2)).card ≤ (T.image (fun t => t.2.2)).card :=
            Finset.card_le_card (Finset.image_subset_image hT'_sub)
          have hinc : (3 * S.card - ((T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
              (T.image (fun t => t.2.2)).card)) + 1 ≤
              3 * S.card - ((T'.image Prod.fst).card + (T'.image (fun t => t.2.1)).card +
              (T'.image (fun t => t.2.2)).card) := by omega
          have hinc_r : ((3 * S.card - ((T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
              (T.image (fun t => t.2.2)).card) : ℕ) : ℝ) + 1 ≤
              ((3 * S.card - ((T'.image Prod.fst).card + (T'.image (fun t => t.2.1)).card +
              (T'.image (fun t => t.2.2)).card) : ℕ) : ℝ) := by exact_mod_cast hinc
          have hsplit_r : ((T.filter (·.1 = t0.1)).card : ℝ) + (T'.card : ℝ) = (T.card : ℝ) := by
            exact_mod_cast hsplit
          exact ih T' (by omega) (hT'_sub.trans hTsub) (by nlinarith)
        · by_cases h2 : ((T.filter (·.2.1 = t0.2.1)).card : ℝ) < τ
          · let T' := T.filter (fun t => t.2.1 ≠ t0.2.1)
            have hT'_sub : T' ⊆ T := Finset.filter_subset _ T
            have hsplit : (T.filter (·.2.1 = t0.2.1)).card + T'.card = T.card := by
              rw [← Finset.card_union_of_disjoint
                (Finset.disjoint_filter.mpr (fun _ _ ha hb => hb ha))]
              congr 1; ext t; by_cases h : t.2.1 = t0.2.1 <;> simp [T', h]
            have hpos : 0 < (T.filter (·.2.1 = t0.2.1)).card :=
              Finset.card_pos.mpr ⟨t0, Finset.mem_filter.mpr ⟨ht0, rfl⟩⟩
            have hdrop : (T'.image (fun t => t.2.1)).card + 1 ≤ (T.image (fun t => t.2.1)).card := by
              have hsub : T'.image (fun t => t.2.1) ⊆ (T.image (fun t => t.2.1)).erase t0.2.1 := by
                intro y hy
                obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
                have htm := Finset.mem_filter.mp ht
                exact Finset.mem_erase.mpr ⟨htm.2, Finset.mem_image.mpr ⟨t, htm.1, rfl⟩⟩
              have hmem : t0.2.1 ∈ T.image (fun t => t.2.1) := Finset.mem_image.mpr ⟨t0, ht0, rfl⟩
              have hce := Finset.card_erase_add_one hmem
              have hle := Finset.card_le_card hsub
              omega
            have hsub1 : (T'.image Prod.fst).card ≤ (T.image Prod.fst).card :=
              Finset.card_le_card (Finset.image_subset_image hT'_sub)
            have hsub3 : (T'.image (fun t => t.2.2)).card ≤ (T.image (fun t => t.2.2)).card :=
              Finset.card_le_card (Finset.image_subset_image hT'_sub)
            have hinc : (3 * S.card - ((T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
                (T.image (fun t => t.2.2)).card)) + 1 ≤
                3 * S.card - ((T'.image Prod.fst).card + (T'.image (fun t => t.2.1)).card +
                (T'.image (fun t => t.2.2)).card) := by omega
            have hinc_r : ((3 * S.card - ((T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
                (T.image (fun t => t.2.2)).card) : ℕ) : ℝ) + 1 ≤
                ((3 * S.card - ((T'.image Prod.fst).card + (T'.image (fun t => t.2.1)).card +
                (T'.image (fun t => t.2.2)).card) : ℕ) : ℝ) := by exact_mod_cast hinc
            have hsplit_r : ((T.filter (·.2.1 = t0.2.1)).card : ℝ) + (T'.card : ℝ) = (T.card : ℝ) := by
              exact_mod_cast hsplit
            exact ih T' (by omega) (hT'_sub.trans hTsub) (by nlinarith)
          · have h3 : ((T.filter (·.2.2 = t0.2.2)).card : ℝ) < τ :=
              hbad (not_lt.mp h1) (not_lt.mp h2)
            let T' := T.filter (fun t => t.2.2 ≠ t0.2.2)
            have hT'_sub : T' ⊆ T := Finset.filter_subset _ T
            have hsplit : (T.filter (·.2.2 = t0.2.2)).card + T'.card = T.card := by
              rw [← Finset.card_union_of_disjoint
                (Finset.disjoint_filter.mpr (fun _ _ ha hb => hb ha))]
              congr 1; ext t; by_cases h : t.2.2 = t0.2.2 <;> simp [T', h]
            have hpos : 0 < (T.filter (·.2.2 = t0.2.2)).card :=
              Finset.card_pos.mpr ⟨t0, Finset.mem_filter.mpr ⟨ht0, rfl⟩⟩
            have hdrop : (T'.image (fun t => t.2.2)).card + 1 ≤ (T.image (fun t => t.2.2)).card := by
              have hsub : T'.image (fun t => t.2.2) ⊆ (T.image (fun t => t.2.2)).erase t0.2.2 := by
                intro y hy
                obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
                have htm := Finset.mem_filter.mp ht
                exact Finset.mem_erase.mpr ⟨htm.2, Finset.mem_image.mpr ⟨t, htm.1, rfl⟩⟩
              have hmem : t0.2.2 ∈ T.image (fun t => t.2.2) := Finset.mem_image.mpr ⟨t0, ht0, rfl⟩
              have hce := Finset.card_erase_add_one hmem
              have hle := Finset.card_le_card hsub
              omega
            have hsub1 : (T'.image Prod.fst).card ≤ (T.image Prod.fst).card :=
              Finset.card_le_card (Finset.image_subset_image hT'_sub)
            have hsub2 : (T'.image (fun t => t.2.1)).card ≤ (T.image (fun t => t.2.1)).card :=
              Finset.card_le_card (Finset.image_subset_image hT'_sub)
            have hinc : (3 * S.card - ((T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
                (T.image (fun t => t.2.2)).card)) + 1 ≤
                3 * S.card - ((T'.image Prod.fst).card + (T'.image (fun t => t.2.1)).card +
                (T'.image (fun t => t.2.2)).card) := by omega
            have hinc_r : ((3 * S.card - ((T.image Prod.fst).card + (T.image (fun t => t.2.1)).card +
                (T.image (fun t => t.2.2)).card) : ℕ) : ℝ) + 1 ≤
                ((3 * S.card - ((T'.image Prod.fst).card + (T'.image (fun t => t.2.1)).card +
                (T'.image (fun t => t.2.2)).card) : ℕ) : ℝ) := by exact_mod_cast hinc
            have hsplit_r : ((T.filter (·.2.2 = t0.2.2)).card : ℝ) + (T'.card : ℝ) = (T.card : ℝ) := by
              exact_mod_cast hsplit
            exact ih T' (by omega) (hT'_sub.trans hTsub) (by nlinarith)
  exact hrec T0.card T0 le_rfl (Finset.Subset.refl _) (by simp [mul_nonneg (Nat.cast_nonneg _) hτ])

private def Goal (F G H : MvPolynomial (Fin 2) ℝ) : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧ let I := Set.Ioo (-r) r
    let C := fun h => ContinuousOn h I
    C α ∧ C β ∧ C γ ∧ C f₁ ∧ C f₂ ∧ C f₃ ∧ Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
    (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
    (∀ x ∈ I, ev (e.symm (g α x)) F = 0 ∧ ev (e.symm (g β x)) G = 0 ∧ ev (e.symm (g γ x)) H = 0) ∧
    (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
      ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
        ¬ ((p₁ = g α x₁ ∧ p₂ = g α x₂ ∧ (q = g β y ∨ q = g γ y)) ∨
           (p₁ = g β x₁ ∧ p₂ = g β x₂ ∧ (q = g α y ∨ q = g γ y)) ∨
           (p₁ = g γ x₁ ∧ p₂ = g γ x₂ ∧ (q = g α y ∨ q = g β y)))) ∧
    (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
      Collinear ℝ ({g α x₁, g β x₂, g γ x₃} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

def H1 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : ℝ, 0 < ρ → 12 * ρ ≤ 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
          (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
          T2.card ≤ S.card ^ 2 →
          (∀ t ∈ T2, ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
            ev t.1 (pderiv 1 F) ≠ 0 ∧ ev t.2.1 (pderiv 1 G) ≠ 0 ∧ ev t.2.2 (pderiv 1 H) ≠ 0 ∧
            (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧ (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
            0 < ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) ∧
            Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²) ∧
            (ρ / 3) * n ≤ (T2.filter (·.1 = t.1)).card ∧ (ρ / 3) * n ≤ (T2.filter (·.2.1 = t.2.1)).card ∧
            (ρ / 3) * n ≤ (T2.filter (·.2.2 = t.2.2)).card) →
          Goal F G H

def H2 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  ∀ d : ℕ, 2 ≤ d → ∀ ρ : ℝ, 0 < ρ → 12 * ρ ≤ 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
          (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
          T2.card ≤ S.card ^ 2 →
          (∀ t ∈ T2, ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
            ev t.1 (pderiv 1 F) ≠ 0 ∧ ev t.2.1 (pderiv 1 G) ≠ 0 ∧ ev t.2.2 (pderiv 1 H) ≠ 0 ∧
            (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧ (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
            ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) < 0 ∧
            Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²) ∧
            (ρ / 3) * n ≤ (T2.filter (·.1 = t.1)).card ∧ (ρ / 3) * n ≤ (T2.filter (·.2.1 = t.2.1)).card ∧
            (ρ / 3) * n ≤ (T2.filter (·.2.2 = t.2.2)).card) →
          Goal F G H

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1.H2
  intro ev g d ρ hρ
  by_cases hd2 : d < 2
  · refine ⟨1, fun n _ S _ F _ _ _ _ _ hF2 _ _ hFd _ _ _ _ _ _ _ => ?_⟩
    omega
  push Not at hd2
  by_cases hρ1 : 1 < ρ
  · refine ⟨1, fun n hn S hSn F G H _ _ _ _ _ _ _ _ _ T2 hT _ hTle _ => ?_⟩
    have h1 : (T2.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hTle
    have h2 : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith
  push Not at hρ1
  obtain ⟨N1, hN1⟩ := h1 d hd2 (ρ / 12) (by linarith) (by linarith)
  obtain ⟨N2, hN2⟩ := h2 d hd2 (ρ / 12) (by linarith) (by linarith)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 / ρ)
  refine ⟨max (max 1 N0) (max N1 N2), ?_⟩
  intro n hn S hSn F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd T2 hT hinj hTle hprop
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN0 : N0 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let Thoriz := T2.filter fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1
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
      have hline := horiz_line_eq hpa.2.2.2.2.2.2.1 hpb.2.2.2.2.2.2.1 ham.2 hbm.2 h
      exact hinj (Finset.mem_coe.mpr ham.1) (Finset.mem_coe.mpr hbm.1) hline
  let Tpos := T2.filter fun t =>
    0 < ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0)
  let Tneg := T2.filter fun t =>
    ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) < 0
  have hcov : T2.card ≤ Thoriz.card + Tpos.card + Tneg.card := by
    have hsub : T2 ⊆ Thoriz ∪ (Tpos ∪ Tneg) := by
      intro t ht
      simp only [Thoriz, Tpos, Tneg, Finset.mem_union, Finset.mem_filter]
      by_cases hy : (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1
      · exact Or.inl ⟨ht, hy⟩
      · have hp := hprop t ht
        have h0 : (t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hp.2.2.2.2.2.2.1.symm
        have h1 : (t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        have hmul := mul_ne_zero h1 h0
        rcases lt_or_gt_of_ne hmul with hlt | hgt
        · exact Or.inr (Or.inr ⟨ht, hlt⟩)
        · exact Or.inr (Or.inl ⟨ht, hgt⟩)
    calc T2.card ≤ (Thoriz ∪ (Tpos ∪ Tneg)).card := Finset.card_le_card hsub
      _ ≤ Thoriz.card + (Tpos ∪ Tneg).card := Finset.card_union_le _ _
      _ ≤ Thoriz.card + (Tpos.card + Tneg.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = Thoriz.card + Tpos.card + Tneg.card := by omega
  have h4_le : (4 : ℝ) ≤ ρ * (n : ℝ) := by
    have h1 : 4 / ρ < (N0 : ℝ) := hN0
    have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN0
    have h3 : 4 / ρ < (n : ℝ) := lt_of_lt_of_le h1 h2
    have h4 := (div_lt_iff₀ hρ).mp h3
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hhoriz_r : (Thoriz.card : ℝ) ≤ (ρ / 4) * (n : ℝ) ^ 2 := by
    have h1 : (Thoriz.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhoriz_le.trans hSn
    nlinarith
  have hcov_r : (T2.card : ℝ) ≤ (Thoriz.card : ℝ) + (Tpos.card : ℝ) + (Tneg.card : ℝ) := by
    exact_mod_cast hcov
  have hsum_pn : (3 * ρ / 4) * (n : ℝ) ^ 2 ≤ (Tpos.card : ℝ) + (Tneg.card : ℝ) := by linarith
  by_cases hpos_big : (ρ / 3) * (n : ℝ) ^ 2 ≤ (Tpos.card : ℝ)
  · obtain ⟨T', hT'sub, hT'card, hT'deg⟩ :=
      peel_triples Tpos ((ρ / 12) * (n : ℝ)) (by positivity)
    have hT'sub2 : T' ⊆ T2 := hT'sub.trans (Finset.filter_subset _ T2)
    have hS_r : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    have hT'dens : (ρ / 12) * (n : ℝ) ^ 2 ≤ (T'.card : ℝ) := by nlinarith
    exact hN1 n hnN1 S hSn F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd T' hT'dens
      (hinj.mono (Finset.coe_subset.mpr hT'sub2))
      ((Finset.card_le_card hT'sub2).trans hTle)
      (fun t ht => by
        have htm := Finset.mem_filter.mp (hT'sub ht)
        have hp := hprop t htm.1
        have hy12 : (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 := by
          intro heq
          have hmul := htm.2
          rw [heq, sub_self, zero_mul] at hmul
          exact lt_irrefl 0 hmul
        have hdy := distinct_y_of_nonhoriz hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1
          hp.2.2.2.2.2.2.2.2.1 hy12 hp.2.2.2.2.2.2.2.2.2.1
        have hdeg := hT'deg t ht
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
          hy12, hdy.1, hdy.2, htm.2, hp.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
        · linarith [hdeg.1]
        · linarith [hdeg.2.1]
        · linarith [hdeg.2.2])
  · have hneg_big : (ρ / 3) * (n : ℝ) ^ 2 ≤ (Tneg.card : ℝ) := by nlinarith
    obtain ⟨T', hT'sub, hT'card, hT'deg⟩ :=
      peel_triples Tneg ((ρ / 12) * (n : ℝ)) (by positivity)
    have hT'sub2 : T' ⊆ T2 := hT'sub.trans (Finset.filter_subset _ T2)
    have hS_r : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    have hT'dens : (ρ / 12) * (n : ℝ) ^ 2 ≤ (T'.card : ℝ) := by nlinarith
    exact hN2 n hnN2 S hSn F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd T' hT'dens
      (hinj.mono (Finset.coe_subset.mpr hT'sub2))
      ((Finset.card_le_card hT'sub2).trans hTle)
      (fun t ht => by
        have htm := Finset.mem_filter.mp (hT'sub ht)
        have hp := hprop t htm.1
        have hy12 : (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 := by
          intro heq
          have hmul := htm.2
          rw [heq, sub_self, zero_mul] at hmul
          exact lt_irrefl 0 hmul
        have hdy := distinct_y_of_nonhoriz hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1
          hp.2.2.2.2.2.2.2.2.1 hy12 hp.2.2.2.2.2.2.2.2.2.1
        have hdeg := hT'deg t ht
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
          hy12, hdy.1, hdy.2, htm.2, hp.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
        · linarith [hdeg.1]
        · linarith [hdeg.2.1]
        · linarith [hdeg.2.2])

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1
