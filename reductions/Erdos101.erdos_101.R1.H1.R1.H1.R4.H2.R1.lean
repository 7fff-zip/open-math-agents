import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4

/-!
A marked point on two distinct lines through fixed pivots is determined by
the two points at which those lines meet the chosen component of the curve.
The first hypothesis samples two pivots for each of three marks and thins
their projections to matchings. The second is an inverse problem for three
partial matchings on one irreducible curve. Its density counts pairs of
curve parameters whose reconstructed points span a transversal.

To see the sampling mechanism, first discard marks in small pencils. Each
remaining mark has linearly many choices of another mark as pivot, one per
incident line. Two independent choices give distinct rays with positive
probability. Make these choices independently for the three roles on a
line and average over pivot tuples. Each projection has bounded fibers by
the four-point cap. Coloring the marks by role and by their indices in the
two projection fibers gives injective projections at constant density.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Sample pairs of pivots on a dense family of lines with three marks
and one point of a disjoint set. In each role the two projections give
a partial matching between copies of that set. -/
def H1 : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S W Q : Finset ℝ², N ≤ S.card → W ⊆ S → Q ⊆ S → Disjoint W Q →
  NonCollinearFor 5 (S : Set ℝ²) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), θ * (S.card : ℝ)^2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      3 ≤ (W.filter (fun p => p ∈ L)).card ∧ ∃ q ∈ Q, q ∈ L) →
    ∃ (a b : Fin 3 → ℝ²) (X : Fin 3 → Finset ℝ²) (f m : Fin 3 → ℝ² → ℝ²),
      (∀ i, a i ∈ W ∧ b i ∈ W ∧ X i ⊆ Q ∧ Set.InjOn (f i) (X i) ∧
        Set.InjOn (m i) (X i) ∧ ∀ x ∈ X i, f i x ∈ Q ∧ m i x ∈ W ∧
          line[ℝ,a i,x] ≠ line[ℝ,b i,f i x] ∧
          m i x ∈ line[ℝ,a i,x] ∧ m i x ∈ line[ℝ,b i,f i x]) ∧
      (∀ i j, i ≠ j → Disjoint ((X i).image (m i)) ((X j).image (m j))) ∧
      η * (S.card : ℝ)^2 ≤ (((X 0).product (X 1)).filter (fun xy =>
        (∃ z ∈ X 2, m 2 z ∈ line[ℝ,m 0 xy.1,m 1 xy.2]) ∧
        ∃ q ∈ Q, q ∈ line[ℝ,m 0 xy.1,m 1 xy.2])).card

/-- Inverse theorem for three partial matchings on an irreducible curve.
Realize each matched pair as the intersection of its two pivot lines.
A dense family of transversals through the curve forces concentration
on a bounded-degree curve in at least one of the three images. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S Q : Finset ℝ², N ≤ S.card → Q ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G → G.totalDegree ≤ d →
    (∀ q ∈ Q, eval (fun i => q i) G = 0) →
  ∀ (a b : Fin 3 → ℝ²) (X : Fin 3 → Finset ℝ²) (f m : Fin 3 → ℝ² → ℝ²),
    (∀ i, a i ∈ S ∧ b i ∈ S ∧ a i ∉ Q ∧ b i ∉ Q ∧ X i ⊆ Q ∧
      Set.InjOn (f i) (X i) ∧ Set.InjOn (m i) (X i) ∧ ∀ x ∈ X i,
        f i x ∈ Q ∧ m i x ∈ S ∧ eval (fun j => m i x j) G ≠ 0 ∧
        line[ℝ,a i,x] ≠ line[ℝ,b i,f i x] ∧
        m i x ∈ line[ℝ,a i,x] ∧ m i x ∈ line[ℝ,b i,f i x]) →
    (∀ i j, i ≠ j → Disjoint ((X i).image (m i)) ((X j).image (m j))) →
    η * (S.card : ℝ)^2 ≤ (((X 0).product (X 1)).filter (fun xy =>
      (∃ z ∈ X 2, m 2 z ∈ line[ℝ,m 0 xy.1,m 1 xy.2]) ∧
      ∃ q ∈ Q, q ∈ line[ℝ,m 0 xy.1,m 1 xy.2])).card →
    ∃ i : Fin 3, ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
      c * S.card ≤ ((X i).filter (fun x => eval (fun j => m i x j) F = 0)).card

lemma component_cover (G : MvPolynomial (Fin 2) ℝ) (nonzero : G ≠ 0) :
    ∃ K : Finset (MvPolynomial (Fin 2) ℝ), K.card ≤ G.totalDegree ∧
      (∀ g ∈ K, Irreducible g ∧ g ∣ G) ∧
      ∀ q : ℝ², eval (fun i => q i) G = 0 → ∃ g ∈ K, eval (fun i => q i) g = 0 := by
  classical
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (nonzero rfl).elim
  | unit u hu =>
    exact ⟨∅, by simp, by simp, fun q hq => ((hu.map (eval (fun i => q i))).ne_zero hq).elim⟩
  | mul g h hg hh ih =>
    obtain ⟨K, hK, hf, hcov⟩ := ih hg
    have hpos : 0 < h.totalDegree := by
      by_contra! hzero
      have he := totalDegree_eq_zero_iff_eq_C.mp (show h.totalDegree = 0 by omega)
      have hn : h.coeff 0 ≠ 0 := fun hz => hh.ne_zero (he.trans (by simp [hz]))
      exact hh.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hn).map C)
    refine ⟨insert h K, ?_, ?_, ?_⟩
    · rw [totalDegree_mul_of_isDomain hh.ne_zero hg]
      exact (Finset.card_insert_le ..).trans (by omega)
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨hh, dvd_mul_right ..⟩
      · exact ⟨(hf k hk).1, (hf k hk).2.trans (dvd_mul_left ..)⟩
    · intro q hq
      rw [map_mul, mul_eq_zero] at hq
      rcases hq with hq | hq
      · exact ⟨h, Finset.mem_insert_self .., hq⟩
      · obtain ⟨k, hk, hz⟩ := hcov q hq
        exact ⟨k, Finset.mem_insert_of_mem hk, hz⟩

lemma constant_flags (S V Z : Finset ℝ²) (sub : Z ⊆ V)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0)
    (vanish : ∀ p ∈ Z, eval (fun i => p i) F = 0)
    (c τ : ℝ) (hc : 0 < c) (hτ : 0 < τ) (large : 2 ≤ τ * S.card)
    (mass : c * S.card ≤ Z.card)
    (pencils : ∀ p ∈ Z, τ * S.card ≤ (A.filter (fun L => p ∈ L)).card) :
    ∃ P : Polynomial (MvPolynomial (Fin 2) ℝ), P ≠ 0 ∧
      (∀ j, (P.coeff j).totalDegree ≤ F.totalDegree) ∧
      (P.natDegree : ℝ) ≤ (c * τ / 2) * S.card / 2 ∧
      ∃ T : ℝ² → Finset ℝ, (c * τ / 2) * (S.card : ℝ)^2 ≤ ∑ p ∈ V, ((T p).card : ℝ) ∧
        ∀ p ∈ V, ∀ t ∈ T p,
          (∃ q ∈ S, q 1 ≠ p 1 ∧ line[ℝ,p,q] ∈ A ∧ t = (q 0-p 0)/(q 1-p 1)) ∧
          (P.map (eval (fun i => p i))).eval t = 0 := by
  classical
  choose T hT ht using OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.pencil_slopes A rich
  let U (p : ℝ²) := if p ∈ Z then T p else ∅
  have hsize (p : ℝ²) (hp : p ∈ Z) : τ * S.card / 2 ≤ (U p).card := by
    have hcard : ((A.filter (fun L => p ∈ L)).card : ℝ) ≤ (T p).card + 1 := by
      exact_mod_cast hT p
    simp only [U, if_pos hp]
    linarith [pencils p hp]
  refine ⟨Polynomial.C F, by simpa using hF, ?_, by simp; positivity, U, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · simp [hj]
    · simp [Polynomial.coeff_C, hj]
  · calc
      _ = (c * S.card) * (τ * S.card / 2) := by ring
      _ ≤ (Z.card : ℝ) * (τ * S.card / 2) := mul_le_mul_of_nonneg_right mass (by positivity)
      _ = ∑ _p ∈ Z, τ * S.card / 2 := by simp
      _ ≤ ∑ p ∈ Z, ((U p).card : ℝ) := Finset.sum_le_sum hsize
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _
  · intro p _ t h
    by_cases hp : p ∈ Z
    · exact ⟨ht p t (by simpa [U, hp] using h), by simpa using vanish p hp⟩
    · simp [U, hp] at h

lemma large_cover_member {α β : Type*} [DecidableEq β] (K : Finset α) (B : Finset β)
    (f : α → Finset β) (sub : B ⊆ K.biUnion f) (d : ℕ) (size : K.card ≤ d)
    (s : ℝ) (hs : 0 < s) (mass : s * (d + 1) ≤ B.card) :
    ∃ k ∈ K, s ≤ (f k).card := by
  by_contra! small
  have h : (B.card : ℝ) ≤ (d : ℝ) * s := calc
    _ ≤ ∑ k ∈ K, ((f k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ K, s := Finset.sum_le_sum fun k hk => (small k hk).le
    _ = (K.card : ℝ) * s := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) hs.le
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.H2 := by
  classical
  intro sample inverse d δ hδ
  let τ := δ / 2
  let θ := τ / ((d : ℝ) + 1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hden : 0 < (d : ℝ) + 1 := by positivity
  have hθ : 0 < θ := div_pos hτ hden
  obtain ⟨η, hη, N, hsample⟩ := sample θ hθ
  obtain ⟨e, c, hc, M, hinverse⟩ := inverse d η hη
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 / τ)
  refine ⟨e, c * τ / 2, by positivity, max 1 (max J (max N M)), ?_⟩
  intro S V hn hVS hcap G hG hd hoff A hA rich
  have npos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have large : 2 ≤ τ * S.card := by
    have hJ' : (J : ℝ) ≤ S.card := by exact_mod_cast (show J ≤ S.card by omega)
    linarith [(div_lt_iff₀ hτ).mp hJ, mul_le_mul_of_nonneg_right hJ' hτ.le]
  obtain ⟨W, hWV, B, hBA, hB, hMarks, pencils⟩ :=
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.dense_pencils hVS hδ A hA
      (fun L hL => (rich L hL).2.1)
  obtain ⟨K, hK, factors, zeros⟩ := component_cover G hG
  let hits (g : MvPolynomial (Fin 2) ℝ) := B.filter (fun L =>
    ∃ q ∈ S, q ∈ L ∧ eval (fun j => q j) g = 0)
  have cover : B ⊆ K.biUnion hits := by
    intro L hL
    obtain ⟨q, hq, hqL, hz⟩ := (rich L (hBA hL)).2.2
    obtain ⟨g, hg, hqg⟩ := zeros q hz
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr ⟨hL, q, hq, hqL, hqg⟩⟩
  have eqmass : θ * (S.card : ℝ)^2 * (d + 1) = τ * (S.card : ℝ)^2 := by
    dsimp [θ]
    field_simp
  obtain ⟨g, hg, hcount⟩ := large_cover_member K B hits cover d (hK.trans hd)
    (θ * (S.card : ℝ)^2) (by positivity) (eqmass ▸ hB)
  obtain ⟨irr, divides⟩ := factors g hg
  let Q := S.filter (fun q => eval (fun j => q j) g = 0)
  have off (p : ℝ²) (hp : p ∈ W) : eval (fun j => p j) g ≠ 0 := by
    intro hz
    obtain ⟨r, he⟩ := divides
    exact hoff p (hWV hp) (by rw [he, map_mul, hz, zero_mul])
  have disj : Disjoint W Q := Finset.disjoint_left.mpr fun _ hp hq =>
    off _ hp (Finset.mem_filter.mp hq).2
  have hRich (L) (hL : L ∈ hits g) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      3 ≤ (W.filter (fun p => p ∈ L)).card ∧ ∃ q ∈ Q, q ∈ L := by
    obtain ⟨hLB, q, hq, hqL, hz⟩ := Finset.mem_filter.mp hL
    exact ⟨(rich L (hBA hLB)).1, hMarks L hLB, q, Finset.mem_filter.mpr ⟨hq, hz⟩, hqL⟩
  obtain ⟨a, b, X, f, m, legs, separate, count⟩ := hsample S W Q (by omega)
    (hWV.trans hVS) (Finset.filter_subset ..) disj hcap (hits g) hcount hRich
  obtain ⟨i, F, hF, deg, mass⟩ := hinverse S Q (by omega) (Finset.filter_subset ..) hcap g
    irr ((totalDegree_le_of_dvd_of_isDomain divides hG).trans hd)
    (fun q hq => (Finset.mem_filter.mp hq).2) a b X f m (fun i => by
      obtain ⟨ha, hb, hx, hf, hm, leg⟩ := legs i
      refine ⟨hVS (hWV ha), hVS (hWV hb), Finset.disjoint_left.mp disj ha,
        Finset.disjoint_left.mp disj hb, hx, hf, hm, ?_⟩
      intro x hx
      obtain ⟨hq, hw, hlines⟩ := leg x hx
      exact ⟨hq, hVS (hWV hw), off _ hw, hlines⟩) separate count
  let Y := (X i).filter (fun x => eval (fun j => m i x j) F = 0)
  let Z := Y.image (m i)
  obtain ⟨_, _, _, _, inj, leg⟩ := legs i
  have cardZ : Z.card = Y.card :=
    Finset.card_image_of_injOn (inj.mono (Finset.filter_subset ..))
  have hZW : Z ⊆ W := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact (leg x (Finset.mem_filter.mp hx).1).2.1
  have vanish (p : ℝ²) (hp : p ∈ Z) : eval (fun j => p j) F = 0 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hx).2
  obtain ⟨P, nz, coeffs, slopeDegree, flags⟩ := constant_flags S V Z (hZW.trans hWV) A
    (fun L hL => (rich L hL).1) F hF vanish c τ hc hτ large (cardZ ▸ mass)
    (fun p hp => pencils p (hZW hp))
  exact ⟨P, nz, fun j => (coeffs j).trans deg, slopeDegree, flags⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R1
