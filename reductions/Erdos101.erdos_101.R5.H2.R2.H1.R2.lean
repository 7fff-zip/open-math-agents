import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2

/-!
For degree d, the space of plane polynomials has m = (d + 2).choose 2 monomials
in its standard basis. The geometric hypothesis asks for a positive density of
singular m-point samples among points incident to many four-point lines. The
sampling hypothesis turns this density into a lower bound for the number of
points lying on a single curve.

Mark one point on each line. The pencil bound gives many distinct marks of
large multiplicity, so a curve capturing many of these marks retains a dense
family of lines. Repeat for each of the four positions, restricting the family
at every step. The product of the four polynomials captures the surviving lines.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_points pencil_bound)

/-- Local interpolation obstruction. Sample as many high-degree points as there are
monomials. A positive fraction of samples fail to impose independent conditions.
The polynomial witnessing failure may be different for every sample. -/
def H1 : Prop :=
  ∀ η ρ : ℝ, 0 < η → 0 < ρ → ∃ d : ℕ, ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ,
    ∀ V W S : Finset ℝ², N ≤ V.card → W ⊆ V → S ⊆ V →
      NonCollinearFor 5 (V : Set ℝ²) →
      let q : Fin 3 → ℝ² := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
      let P := fun i : Fin 3 => W.image (fun p => line[ℝ, q i, p])
      (∀ i, q i ∈ V) → η * (V.card : ℝ) ≤ W.card →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        ∀ i, line[ℝ, q i, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, η * (V.card : ℝ) ≤ (P i).card) →
      ρ * (V.card : ℝ) ≤ S.card →
      (∀ p ∈ S, ∃ A : Finset (AffineSubspace ℝ ℝ²), ρ * (V.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      let m := (d + 2).choose 2
      β * (S.card : ℝ) ^ m ≤ (Finset.univ.filter (fun x : Fin m → S =>
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∀ i, eval (fun j => (x i).val j) F = 0)).card

/-- Sequential interpolation bound. Until the evaluation conditions reach full rank,
their common kernel contains a nonzero polynomial. The first rank failure occurs
at one of m draws and that draw is a zero of such a polynomial. -/
def H2 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 0 < β → ∀ S : Finset ℝ², S.Nonempty →
    let m := (d + 2).choose 2
    β * (S.card : ℝ) ^ m ≤ (Finset.univ.filter (fun x : Fin m → S =>
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ i, eval (fun j => (x i).val j) F = 0)).card →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      β / m * S.card ≤ (S.filter (fun p => eval (fun j => p j) F = 0)).card

/-- Mark one incident point per line. Discarding points with small fibers
still leaves linearly many points, by the upper bound on a pencil. -/
lemma popular_marks {V : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hV : 0 < V.card) {δ : ℝ} (hδ : 0 < δ) (hA : δ * (V.card : ℝ) ^ 2 ≤ A.card)
    (hfour : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (f : AffineSubspace ℝ ℝ² → ℝ²) (hf : ∀ L ∈ A, f L ∈ V ∧ f L ∈ L) :
    ∃ S ⊆ V, δ / 2 * (V.card : ℝ) ≤ S.card ∧
      ∀ p ∈ S, δ / 2 * (V.card : ℝ) ≤ (A.filter (fun L => f L = p)).card := by
  let w := fun p : ℝ² => ((A.filter (fun L => f L = p)).card : ℝ)
  let t := δ / 2 * (V.card : ℝ)
  let S := V.filter (fun p => t ≤ w p)
  refine ⟨S, Finset.filter_subset .., ?_, fun _ hp => (Finset.mem_filter.mp hp).2⟩
  have ht : (A.card : ℝ) = ∑ p ∈ V, w p := by
    dsimp only [w]
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (s := A) (t := V)
      (f := f) (fun L hL => (hf L hL).1)
  have hub : ∀ p ∈ V, w p ≤ (V.card : ℝ) := by
    intro p hp
    have hs : A.filter (fun L => f L = p) ⊆ A.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hL, he⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hL, he ▸ (hf L hL).2⟩
    have hpencil := pencil_bound hfour hp
    have hfiber := Finset.card_le_card hs
    dsimp only [w]
    exact_mod_cast (show (A.filter (fun L => f L = p)).card ≤ V.card by omega)
  have hs : (∑ p ∈ S, w p) ≤ S.card * (V.card : ℝ) := by
    simpa using Finset.sum_le_sum (s := S) (g := fun _ => (V.card : ℝ))
      (fun p hp => hub p (Finset.mem_filter.mp hp).1)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have hrest : (∑ p ∈ V \ S, w p) ≤ V.card * t := calc
    _ ≤ ∑ _p ∈ V \ S, t := Finset.sum_le_sum fun p hp => by
      obtain ⟨hpV, hpS⟩ := Finset.mem_sdiff.mp hp
      exact le_of_not_ge (fun h => hpS (Finset.mem_filter.mpr ⟨hpV, h⟩))
    _ = ((V \ S).card : ℝ) * t := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ ht0
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : V \ S ⊆ V)
  have he := Finset.sum_sdiff (s₁ := S) (s₂ := V) (f := w) (Finset.filter_subset ..)
  have hn : (0 : ℝ) < V.card := by exact_mod_cast hV
  apply le_of_mul_le_mul_right _ hn
  dsimp only [t] at hrest
  nlinarith

/-- A point concentration result transfers to successively many marked incidences
on the same dense subfamily. The product adds the degree bounds. -/
lemma capture_marks (G : Finset ℝ² → Prop)
    (pointCapture : ∀ ρ : ℝ, 0 < ρ → ∃ d : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
      ∀ V S : Finset ℝ², G V → N ≤ V.card → S ⊆ V → ρ * (V.card : ℝ) ≤ S.card →
        (∀ p ∈ S, ∃ A : Finset (AffineSubspace ℝ ℝ²), ρ * (V.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          b * S.card ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card)
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), G V → N ≤ V.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        δ * (V.card : ℝ) ^ 2 ≤ A.card →
        ∀ f : ℕ → AffineSubspace ℝ ℝ² → ℝ², (∀ i < k, ∀ L ∈ A, f i L ∈ V ∧ f i L ∈ L) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ D ∧
          ∃ B ⊆ A, c * (V.card : ℝ) ^ 2 ≤ B.card ∧
            ∀ L ∈ B, ∀ i < k, eval (fun j => f i L j) F = 0 := by
  induction k with
  | zero =>
    refine ⟨0, δ, hδ, 1, ?_⟩
    intro V A _ _ _ hd f _
    exact ⟨1, one_ne_zero, by simp, A, Finset.Subset.rfl, hd, by simp⟩
  | succ k ih =>
    obtain ⟨D, c, hc, N, ih⟩ := ih
    let ρ := c / 2
    have hρ : 0 < ρ := half_pos hc
    obtain ⟨d, b, hb, M, hpoint⟩ := pointCapture ρ hρ
    refine ⟨D + d, b * ρ ^ 2, by positivity, max 1 (max M N), ?_⟩
    intro V A hG hsize hfour hd f hf
    obtain ⟨F, hF, hFD, B, hBA, hB, hvan⟩ :=
      ih V A hG (by omega) hfour hd f (fun i hi => hf i (by omega))
    obtain ⟨S, hSV, hS, hpop⟩ := popular_marks (by omega : 0 < V.card) hc hB
      (fun L hL => hfour L (hBA hL)) (f k) (fun L hL => hf k (by omega) L (hBA hL))
    obtain ⟨P, hP, hPd, hzeros⟩ := hpoint V S hG (by omega) hSV hS (by
      intro p hp
      refine ⟨B.filter (fun L => f k L = p), hpop p hp, ?_⟩
      intro L hL
      obtain ⟨hL, he⟩ := Finset.mem_filter.mp hL
      exact ⟨he ▸ (hf k (by omega) L (hBA hL)).2, hfour L (hBA hL)⟩)
    let T := S.filter (fun p => eval (fun j => p j) P = 0)
    let C := B.filter (fun L => f k L ∈ T)
    have hC : (T.card : ℝ) * (ρ * V.card) ≤ C.card := calc
      _ = ∑ _p ∈ T, ρ * (V.card : ℝ) := by simp
      _ ≤ ∑ p ∈ T, ((B.filter (fun L => f k L = p)).card : ℝ) :=
        Finset.sum_le_sum fun p hp => hpop p (Finset.mem_filter.mp hp).1
      _ = _ := by exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter B T (f k)
    have hT : b * (ρ * V.card) ≤ (T.card : ℝ) :=
      (mul_le_mul_of_nonneg_left hS hb.le).trans hzeros
    refine ⟨F * P, mul_ne_zero hF hP, (totalDegree_mul ..).trans (Nat.add_le_add hFD hPd),
      C, (Finset.filter_subset ..).trans hBA, ?_, ?_⟩
    · calc
        _ = (b * (ρ * V.card)) * (ρ * V.card) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hT (by positivity)).trans hC
    · intro L hL i hi
      obtain ⟨hLB, hLT⟩ := Finset.mem_filter.mp hL
      rw [map_mul]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
      · exact mul_eq_zero_of_left (hvan L hLB i hik) _
      · exact mul_eq_zero_of_right _ (Finset.mem_filter.mp hLT).2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2.H1 := by
  intro hlocal hprob η hη
  let q : Fin 3 → ℝ² := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  let pencil (W : Finset ℝ²) (i : Fin 3) := W.image (fun p => line[ℝ, q i, p])
  let G := fun V : Finset ℝ² => ∃ W ⊆ V, NonCollinearFor 5 (V : Set ℝ²) ∧
    (∀ i, q i ∈ V) ∧ η * (V.card : ℝ) ≤ W.card ∧
    (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
      ∀ i, line[ℝ, q i, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) ∧
    (∀ i j, i ≠ j → Disjoint (pencil W i) (pencil W j)) ∧
    ∀ i, η * (V.card : ℝ) ≤ (pencil W i).card
  obtain ⟨D, c, hc, N, hcap⟩ := capture_marks G (by
    intro ρ hρ
    obtain ⟨d, β, hβ, N, hloc⟩ := hlocal η ρ hη hρ
    have hm : 0 < (d + 2).choose 2 := Nat.choose_pos (by omega)
    refine ⟨d, β / (d + 2).choose 2, by positivity, max 1 N, ?_⟩
    intro V S hG hN hSV hS hdeg
    obtain ⟨W, hWV, hnc, hq, hW, hf, hdis, hsz⟩ := hG
    have hV : (0 : ℝ) < V.card := by exact_mod_cast (show 0 < V.card by omega)
    have hSne : S.Nonempty := Finset.card_pos.mp (by
      exact_mod_cast (mul_pos hρ hV).trans_le hS)
    exact hprob d β hβ S hSne (hloc V W S (by omega) hWV hSV hnc hq hW hf hdis hsz hS hdeg))
    (η ^ 2 / 4) (by positivity) 4
  refine ⟨D, c, hc, N, ?_⟩
  intro V W hN hWV hnc h0 hx hy hW hf h01 h12 h20 hs0 hs1 hs2 A hfour hd
  have hG : G V := by
    refine ⟨W, hWV, hnc, ?_, hW, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact h0 | exact hx | exact hy
    · intro p hp
      obtain ⟨hpx, hpy, hpxy, ha, hb, hc'⟩ := hf p hp
      refine ⟨hpx, hpy, hpxy, fun i => ?_⟩
      fin_cases i <;> first | exact ha | exact hb | exact hc'
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact h01 | exact h01.symm |
                exact h12 | exact h12.symm | exact h20 | exact h20.symm
    · intro i
      fin_cases i <;> first | exact hs0 | exact hs1 | exact hs2
  let e (L) (hL : L ∈ A) : (V.filter (fun p => p ∈ L)) ≃ Fin 4 :=
    Finset.equivFinOfCardEq (four_points (hfour L hL))
  let f (i : ℕ) (L : AffineSubspace ℝ ℝ²) : ℝ² :=
    if h : L ∈ A then ((e L h).symm (Fin.ofNat 4 i)).val else 0
  obtain ⟨F, hF, hD, B, hBA, hB, hvan⟩ := hcap V A hG hN hfour hd f (by
    intro i _ L hL
    simpa only [f, dif_pos hL] using
      Finset.mem_filter.mp (((e L hL).symm (Fin.ofNat 4 i)).property))
  have hsub : B ⊆ A.filter (fun L => ∀ p ∈ V, p ∈ L → eval (fun j => p j) F = 0) := by
    intro L hLB
    have hLA := hBA hLB
    refine Finset.mem_filter.mpr ⟨hLA, ?_⟩
    intro p hpV hpL
    let u : V.filter (fun x => x ∈ L) := ⟨p, Finset.mem_filter.mpr ⟨hpV, hpL⟩⟩
    let i := e L hLA u
    have he : f i.val L = p := by simp [f, hLA, i, u]
    simpa only [he] using hvan L hLB i.val i.isLt
  exact ⟨F, hF, hD, hB.trans (by exact_mod_cast Finset.card_le_card hsub)⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R2
