import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R1

/-!
# Reduction of Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R3.H1.R1.H2

We prove two unconditional consequences and split `T₀` by the sign of `(a e.1 e.2.2 : ℝ)`:
1. `12 * η₀ < 1`: because `e ↦ line[ℝ, e.1, e.2.1]` maps `T₀` injectively into
   `linesWithPointsFor 4 (S : Set ℝ²)`, double-counting ordered pairs gives
   `12 * T₀.card ≤ S.card * (S.card - 1) < S.card ^ 2`, closing `1 / 12 ≤ η₀`.
2. `η₀ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard`: combining the same
   injection with Melchior's premise (for `5 ≤ S.card`).
3. Splits `T₀ = Tpos ∪ Tneg` by the sign of the nonzero unit `(a e.1 e.2.2 : ℝ)`, passing to the
   larger half with density `η₀ / 2` and re-deriving both the Cauchy-Schwarz second-moment bound
   and the high-degree `y₀` pigeonhole witness on that half:
   - `H1`: `0 < (a e.1 e.2.2 : ℝ)` for every `e ∈ T₀`.
   - `H2`: `(a e.1 e.2.2 : ℝ) < 0` for every `e ∈ T₀`.
-/

-- Reduction Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R3.H1.R1.H2.R1 of step Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R3.H1.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

private lemma linesWithPointsFor_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithPointsFor k (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma linesWithPointsFor_filter_card {k : ℕ} {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = k := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_eq_of_mem_mem {p q x y : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hpq : p ≠ q) (hL : line[ℝ, p, q] = L)
    (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) :
    line[ℝ, x, y] = L := by
  have hle : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  have hdir_le : (line[ℝ, x, y]).direction ≤ L.direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hfin2 : Module.finrank ℝ L.direction = 1 := by
    rw [← hL, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (line[ℝ, x, y]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨x, left_mem_affineSpan_pair ℝ x y, hx⟩

private lemma twelve_mul_four_le (S : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) := by
  have hfin := linesWithPointsFor_finite 4 S
  let Ls := hfin.toFinset
  have hncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = Ls.card := by
    rw [← Set.ncard_coe_finset]; simp [Ls]
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [hncard, ← hoff]
  have hbi : (Ls.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag)) ⊆ S.offDiag := by
    intro xy hxy
    rcases Finset.mem_biUnion.mp hxy with ⟨L, _, hmem⟩
    rw [Finset.mem_offDiag] at hmem ⊢
    exact ⟨(Finset.mem_filter.mp hmem.1).1, (Finset.mem_filter.mp hmem.2.1).1, hmem.2.2⟩
  have hdisj : (Ls : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter (fun p => p ∈ L)).offDiag) := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xy h1 h2
    rw [Finset.mem_offDiag] at h1 h2
    rcases (hfin.mem_toFinset.mp hL₁).1 with ⟨p₁, _, q₁, _, hpq₁, he₁⟩
    rcases (hfin.mem_toFinset.mp hL₂).1 with ⟨p₂, _, q₂, _, hpq₂, he₂⟩
    have e1 := line_eq_of_mem_mem hpq₁ he₁ h1.2.2
      (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp h1.2.1).2
    have e2 := line_eq_of_mem_mem hpq₂ he₂ h1.2.2
      (Finset.mem_filter.mp h2.1).2 (Finset.mem_filter.mp h2.2.1).2
    exact hne (e1.symm.trans e2)
  have hcard : (Ls.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag)).card = 12 * Ls.card := by
    rw [Finset.card_biUnion hdisj]
    have h12 : ∀ L ∈ Ls, ((S.filter (fun p => p ∈ L)).offDiag).card = 12 := by
      intro L hL
      rw [Finset.offDiag_card, linesWithPointsFor_filter_card (hfin.mem_toFinset.mp hL)]
    rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← hcard]
  exact Finset.card_le_card hbi

private lemma card_T0_le_four_lines {S : Finset ℝ²} {T₀ : Finset (S × S × S)}
    (hinj : (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (h4 : ∀ e ∈ T₀, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    T₀.card ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  have hfin := linesWithPointsFor_finite 4 S
  have hncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = hfin.toFinset.card := by
    rw [← Set.ncard_coe_finset]; simp
  rw [hncard]
  have himg_sub : T₀.image (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ⊆ hfin.toFinset := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨e, he, rfl⟩
    exact hfin.mem_toFinset.mpr (h4 e he)
  have hcard_eq : (T₀.image (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = T₀.card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard_eq]
  exact Finset.card_le_card himg_sub

private lemma explicitDisjoint_subset {α : Type*} {T T₀ : Finset (α × α × α)}
    (hsub : T ⊆ T₀) (h : ExplicitDisjoint T₀) : ExplicitDisjoint T :=
  { inj₀ := fun _ _ _ _ ha hb => h.inj₀ (hsub ha) (hsub hb)
    inj₁ := fun _ _ _ _ ha hb => h.inj₁ (hsub ha) (hsub hb)
    inj₂ := fun _ _ _ _ ha hb => h.inj₂ (hsub ha) (hsub hb) }

private lemma second_moment_bound {S : Finset ℝ²} {T : Finset (S × S × S)} {η : ℝ}
    (hη : 0 < η) (hSpos : 1 ≤ S.card) (hT : η * (S.card : ℝ) ^ 2 ≤ T.card) :
    η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
  have hsum_nat : ∑ x : S, (T.filter (fun e => e.1 = x)).card = T.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_R : ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) = T.card := by
    exact_mod_cast hsum_nat
  have hcs : (∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ)) ^ 2 ≤
      (Fintype.card S : ℝ) * ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
      (f := fun x : S => ((T.filter (fun e => e.1 = x)).card : ℝ))
    simpa [Fintype.card] using h
  rw [hsum_R, Fintype.card_coe] at hcs
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hsq : (η * (S.card : ℝ) ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 := by
    have hnn : 0 ≤ η * (S.card : ℝ) ^ 2 := by positivity
    nlinarith
  nlinarith

private lemma exists_high_deg_y {S : Finset ℝ²} {T : Finset (S × S × S)} {η : ℝ}
    (hSpos : 1 ≤ S.card) (hED : ExplicitDisjoint T) (hT : η * (S.card : ℝ) ^ 2 ≤ T.card) :
    ∃ y₀ : S, η * (S.card : ℝ) ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
      ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
        (T.filter (fun e => e.2.1 = y₀)).card := by
  have hsum_nat : ∑ y : S, (T.filter (fun e => e.2.1 = y)).card = T.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_R : ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) = T.card := by
    exact_mod_cast hsum_nat
  have hne : (Finset.univ : Finset S).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact (Finset.card_pos.mp (by omega)).coe_sort
  have hsum_ge : ∑ _y : S, (η * (S.card : ℝ)) ≤
      ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hsum_R]
    nlinarith
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_le_of_sum_le hne hsum_ge
  refine ⟨y₀, hy₀, Finset.card_image_of_injOn ?_⟩
  intro e₁ he₁ e₂ he₂ heq
  rcases e₁ with ⟨a₁, b₁, c₁⟩
  rcases e₂ with ⟨a₂, b₂, c₂⟩
  simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂ heq
  have hb : b₁ = b₂ := he₁.2.trans he₂.2.symm
  subst heq; subst hb
  have hc : c₁ = c₂ := hED.inj₂ he₁.1 he₂.1
  subst hc
  rfl

/-- Positive-weight half: `0 < (a e.1 e.2.2 : ℝ)` for every `e ∈ T₀`, with `12 * η₀ < 1`
and Melchior ordinary-line lower bound `η₀ * S.card ^ 2 ≤ |L₂(S)|`. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → 12 * η₀ < 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    η₀ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      2 * T₀.card ≤ S.card ^ 2 →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, 0 < (a e.1 e.2.2 : ℝ) ∧
        (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      (∀ e ∈ T₀, a e.1 e.2.2 * d e.1 e.2.1 / b e.2.1 e.2.2 = 1) →
      (∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →
      η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T₀.filter (fun e => e.2.1 = y₀)).card) →
      ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
          (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

/-- Negative-weight half: `(a e.1 e.2.2 : ℝ) < 0` for every `e ∈ T₀`, with `12 * η₀ < 1`
and Melchior ordinary-line lower bound `η₀ * S.card ^ 2 ≤ |L₂(S)|`. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → 12 * η₀ < 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    η₀ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      2 * T₀.card ≤ S.card ^ 2 →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) < 0 ∧
        (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      (∀ e ∈ T₀, a e.1 e.2.2 * d e.1 e.2.1 / b e.2.1 e.2.2 = 1) →
      (∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →
      η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T₀.filter (fun e => e.2.1 = y₀)).card) →
      ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
          (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R1.H2 := by
  intro h1 h2 η₀ hη₀ _
  by_cases h12 : 12 * η₀ < 1
  · have hhalf : 0 < η₀ / 2 := by linarith
    have h12' : 12 * (η₀ / 2) < 1 := by linarith
    obtain ⟨k₁, η₁, hη₁, N₁, hN₁⟩ := h1 (η₀ / 2) hhalf h12'
    obtain ⟨k₂, η₂, hη₂, N₂, hN₂⟩ := h2 (η₀ / 2) hhalf h12'
    refine ⟨max k₁ k₂, min η₁ η₂, lt_min hη₁ hη₂, max (max N₁ N₂) 5, ?_⟩
    intro S hS hnc hmel T₀ hED hT₀ h2T₀ hinj hprop a b d habd hrat hrel hdeg _ _
    have hS5 : 5 ≤ S.card := le_trans (le_max_right _ _) hS
    have hS1 : 1 ≤ S.card := by omega
    have h4le := card_T0_le_four_lines hinj (fun e he => (hprop e he).2.2.2)
    have h2le : T₀.card ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := h4le.trans (hmel hS5)
    have h2_R : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := by
      have h2' : (T₀.card : ℝ) ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := by exact_mod_cast h2le
      have hnn : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    let Tpos := T₀.filter (fun e => 0 < (a e.1 e.2.2 : ℝ))
    let Tneg := T₀.filter (fun e => (a e.1 e.2.2 : ℝ) < 0)
    have hunion : T₀ ⊆ Tpos ∪ Tneg := by
      intro e he
      rw [Finset.mem_union]
      have hne0 : (a e.1 e.2.2 : ℝ) ≠ 0 := (a e.1 e.2.2).ne_zero
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr (Finset.mem_filter.mpr ⟨he, hlt⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨he, hgt⟩)
    have hsum : (T₀.card : ℝ) ≤ (Tpos.card : ℝ) + (Tneg.card : ℝ) := by
      have := (Finset.card_le_card hunion).trans (Finset.card_union_le Tpos Tneg)
      exact_mod_cast this
    by_cases hpos : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ Tpos.card
    · have hsub : Tpos ⊆ T₀ := Finset.filter_subset _ _
      have hED' := explicitDisjoint_subset hsub hED
      have h2' : 2 * Tpos.card ≤ S.card ^ 2 :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans h2T₀
      have hdeg' : ∀ x : S, (Tpos.filter (fun e => e.1 = x)).card ≤ S.card := fun x =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg x)
      obtain ⟨T, hTTpos, hTcard, K, hKcard, hKmem⟩ :=
        hN₁ S (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS) hnc h2_R
          Tpos hED' hpos h2' (hinj.mono (by exact_mod_cast hsub))
          (fun e he => hprop e (hsub he)) a b d
          (fun e he => ⟨(Finset.mem_filter.mp he).2, habd e (hsub he)⟩)
          (fun e he => hrat e (hsub he)) (fun e he => hrel e (hsub he)) hdeg'
          (second_moment_bound hhalf hS1 hpos) (exists_high_deg_y hS1 hED' hpos)
      refine ⟨T, hTTpos.trans hsub, ?_, K, hKcard.trans (le_max_left _ _), hKmem⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hTcard
    · have hneg : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ Tneg.card := by linarith
      have hsub : Tneg ⊆ T₀ := Finset.filter_subset _ _
      have hED' := explicitDisjoint_subset hsub hED
      have h2' : 2 * Tneg.card ≤ S.card ^ 2 :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans h2T₀
      have hdeg' : ∀ x : S, (Tneg.filter (fun e => e.1 = x)).card ≤ S.card := fun x =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg x)
      obtain ⟨T, hTTneg, hTcard, K, hKcard, hKmem⟩ :=
        hN₂ S (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS) hnc h2_R
          Tneg hED' hneg h2' (hinj.mono (by exact_mod_cast hsub))
          (fun e he => hprop e (hsub he)) a b d
          (fun e he => ⟨(Finset.mem_filter.mp he).2, habd e (hsub he)⟩)
          (fun e he => hrat e (hsub he)) (fun e he => hrel e (hsub he)) hdeg'
          (second_moment_bound hhalf hS1 hneg) (exists_high_deg_y hS1 hED' hneg)
      refine ⟨T, hTTneg.trans hsub, ?_, K, hKcard.trans (le_max_right _ _), hKmem⟩
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hTcard
  · refine ⟨0, 1, by norm_num, 5, ?_⟩
    intro S hS _ _ T₀ _ hT₀ _ hinj hprop _ _ _ _ _ _ _ _ _
    exfalso
    have h4le := card_T0_le_four_lines hinj (fun e he => (hprop e he).2.2.2)
    have h12S := twelve_mul_four_le S
    have hnat : 12 * T₀.card ≤ S.card * (S.card - 1) :=
      (Nat.mul_le_mul_left 12 h4le).trans h12S
    have hlt : S.card * (S.card - 1) < S.card ^ 2 := by
      have : S.card * (S.card - 1) + S.card = S.card ^ 2 := by
        have h1 : S.card * (S.card - 1) + S.card * 1 = S.card * ((S.card - 1) + 1) :=
          (Nat.mul_add _ _ _).symm
        rw [mul_one, Nat.sub_add_cancel (by omega), ← sq] at h1
        exact h1
      omega
    have h12lt : 12 * (T₀.card : ℝ) < (S.card : ℝ) ^ 2 := by
      have : 12 * T₀.card < S.card ^ 2 := lt_of_le_of_lt hnat hlt
      exact_mod_cast this
    have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
      positivity
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R1_H2_R1
