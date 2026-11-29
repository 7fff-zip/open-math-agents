import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1

/-!
Sending two anchors to infinity turns their pencils into coordinate fibres.
The reduction accounts for points and incidences lost on the exceptional line
and transfers a degree bound from this chart back to the original plane.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/- Choose an ordinary pair among the anchors. Through a fixed anchor the other
five cannot all be paired on three-point lines. In an affine frame put the pair
at (0,0) and (1,0). The two quotients below are constant on their respective
pencils. Conics through both infinite points have basis 1, x, y, xy.
For the common neighbours omit the exceptional line and the lines from each
of the four finite anchors to its at most four exceptional points. -/
def H1 : Prop :=
  ∀ S B W : Finset ℝ², B ⊆ S → W ⊆ S → B.card = 6 →
    NonCollinearFor 5 (S : Set ℝ²) → NonCollinearFor 4 (B : Set ℝ²) →
    (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
      (∀ a ∈ B, eval (fun i => a i) F = 0) → F = 0) →
    (∀ a ∈ B, ∀ w ∈ W, a ≠ w ∧ line[ℝ,a,w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ g : ℝ² ≃ᵃ[ℝ] ℝ²,
      let f : ℝ² → ℝ² := fun p =>
        WithLp.toLp 2 ![g p 0 / g p 1, (g p 0 - 1) / g p 1]
      let J := fun D : Finset ℝ² => (D.filter (fun p => g p 1 ≠ 0)).image f
      (S.filter (fun p => g p 1 = 0)).card ≤ 4 ∧ (J B).card = 4 ∧
      (∀ r s t u : ℝ, (∀ a ∈ J B, r + s*a 0 + t*a 1 + u*a 0*a 1 = 0) →
        r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0) ∧
      (∀ i : Fin 2, ∀ x : ℝ, ((J S).filter (fun p => p i = x)).card ≤ 3) ∧
      ∃ V ⊆ J W, W.card ≤ V.card + 80 ∧
        (∀ w ∈ V, ∀ i : Fin 2, ((J S).filter (fun p => p i = w i)).card = 3) ∧
        ∀ a ∈ J B, ∀ w ∈ V, a ≠ w ∧ line[ℝ,a,w] ∈ linesWithPointsFor 4 (J S : Set ℝ²)

/- A pencil at a surviving point loses at most one line per exceptional
point. The other lines keep all four points under projective transport. -/
def H2 : Prop :=
  ∀ (g : ℝ² ≃ᵃ[ℝ] ℝ²) (S : Finset ℝ²),
    let f : ℝ² → ℝ² := fun p =>
      WithLp.toLp 2 ![g p 0 / g p 1, (g p 0 - 1) / g p 1]
    let U := (S.filter (fun p => g p 1 ≠ 0)).image f
    NonCollinearFor 5 (S : Set ℝ²) → (S.filter (fun p => g p 1 = 0)).card ≤ 4 →
    NonCollinearFor 5 (U : Set ℝ²) ∧
      ∀ p ∈ S, g p 1 ≠ 0 → ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∃ D : Finset (AffineSubspace ℝ ℝ²), A.card ≤ D.card + 4 ∧
          ∀ L ∈ D, f p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)

/- The coordinate pairs of U are the edges of a bipartite graph of maximum
degree three. Each edge in V joins two degree-three vertices. The four
remaining anchors determine every bilinear polynomial. -/
def H3 : Prop :=
  ∀ τ δ : ℝ, 0 < τ → 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (U M K V : Finset ℝ²), N ≤ n → U.card ≤ n →
      M ⊆ U → K ⊆ M → V ⊆ U → K.card = 4 → NonCollinearFor 5 (U : Set ℝ²) →
      (∀ r s t u : ℝ, (∀ a ∈ K, r + s*a 0 + t*a 1 + u*a 0*a 1 = 0) →
        r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0) →
      (∀ i : Fin 2, ∀ x : ℝ, (U.filter (fun p => p i = x)).card ≤ 3) →
      (∀ w ∈ V, ∀ i : Fin 2, (U.filter (fun p => p i = w i)).card = 3) →
      (∀ a ∈ K, ∀ w ∈ V, a ≠ w ∧ line[ℝ,a,w] ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      τ * n ≤ M.card → δ * n ≤ V.card →
      (∀ p ∈ M, ∃ D : Finset (AffineSubspace ℝ ℝ²), τ * n ≤ D.card ∧
        ∀ L ∈ D, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * n ≤ (M.filter (fun p => eval (fun i => p i) F = 0)).card

/- Homogenize to degree d before substituting the three affine-linear
forms. The substitution in homogeneous coordinates is invertible. -/
def H4 : Prop :=
  ∀ (g : ℝ² ≃ᵃ[ℝ] ℝ²) (d : ℕ) (G : MvPolynomial (Fin 2) ℝ),
    G ≠ 0 → G.totalDegree ≤ d →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ p : ℝ², g p 1 ≠ 0 →
        eval (fun i => p i) F = (g p 1)^d *
          eval ![g p 0 / g p 1, (g p 0 - 1) / g p 1] G

lemma chart_injective (g : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Set.InjOn (fun p : ℝ² =>
      (WithLp.toLp 2 ![g p 0 / g p 1, (g p 0 - 1) / g p 1] : ℝ²))
      {p | g p 1 ≠ 0} := by
  intro p hp q hq he
  change g p 1 ≠ 0 at hp
  change g q 1 ≠ 0 at hq
  have hx := congrArg (fun v : ℝ² => v 0) he
  have hy := congrArg (fun v : ℝ² => v 1) he
  change g p 0 / g p 1 = g q 0 / g q 1 at hx
  change (g p 0 - 1) / g p 1 = (g q 0 - 1) / g q 1 at hy
  rw [div_eq_div_iff hp hq] at hx hy
  have hd : g p 1 = g q 1 := by linarith only [hx, hy]
  apply g.injective
  ext i
  fin_cases i
  · rw [hd] at hx
    exact mul_right_cancel₀ hq hx
  · exact hd

lemma absorb_loss {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∃ N : ℕ, ∀ n a b : ℕ, N ≤ n → α * n ≤ a → a ≤ b + k →
      α / 2 * n ≤ b := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (k : ℝ) / α)
  refine ⟨N, ?_⟩
  intro n a b hn ha hab
  have hlarge := (div_lt_iff₀ hα).mp (hN.trans_le (by exact_mod_cast hn : (N : ℝ) ≤ n))
  have hsum : (a : ℝ) ≤ b + (k : ℝ) := by exact_mod_cast hab
  linarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1.H2 := by
  intro frame pencils core pull τ δ hτ hδ
  obtain ⟨d, c, hc, N, solve⟩ := core (τ/2) (δ/2) (by positivity) (by positivity)
  obtain ⟨P, halfT⟩ := absorb_loss hτ 4
  obtain ⟨Q, halfW⟩ := absorb_loss hδ 80
  refine ⟨d, c, hc, max N (max P Q), ?_⟩
  intro S T hn hTS hnc hT stars B W hBT hB hWS _ hBnc huni hW joins
  obtain ⟨g, hexc, hK, hbil, hcap, V, hV, hVcard, hsat, hlines⟩ :=
    frame S B W (hBT.trans hTS) hWS hB hnc hBnc huni joins
  let f : ℝ² → ℝ² := fun p => WithLp.toLp 2 ![g p 0 / g p 1, (g p 0 - 1) / g p 1]
  let J := fun D : Finset ℝ² => (D.filter (fun p => g p 1 ≠ 0)).image f
  have mono {A D : Finset ℝ²} (h : A ⊆ D) : J A ⊆ J D :=
    Finset.image_subset_image (Finset.filter_subset_filter _ h)
  have size : (J S).card ≤ S.card :=
    Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
  have kept : (J T).card = (T.filter (fun p => g p 1 ≠ 0)).card :=
    Finset.card_image_of_injOn (fun _ hp _ hq => chart_injective g
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
  have lost : (T.filter (fun p => g p 1 = 0)).card ≤ 4 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans hexc
  have part := Finset.card_filter_add_card_filter_not (s := T) (fun p => g p 1 = 0)
  have partition : (T.filter (fun p => g p 1 = 0)).card + (J T).card = T.card := by
    rw [kept]
    exact part
  have surviving : T.card ≤ (J T).card + 4 := by omega
  obtain ⟨hnc', transport⟩ := pencils g S hnc hexc
  have hP : P ≤ S.card := by omega
  have hQ : Q ≤ S.card := by omega
  obtain ⟨G, hG, hdeg, hmany⟩ :=
    solve S.card (J S) (J T) (J B) V (by omega) size (mono hTS) (mono hBT)
      (hV.trans (mono hWS)) hK hnc' hbil hcap hsat hlines
      (halfT _ _ _ hP hT surviving) (halfW _ _ _ hQ hW hVcard) (by
        intro u hu
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
        obtain ⟨A, hA, hs⟩ := stars p hpT
        obtain ⟨D, hD, hd⟩ := transport p (hTS hpT) hpY A hs
        exact ⟨D, halfT _ _ _ hP hA hD, hd⟩)
  obtain ⟨F, hF, hdF, evalF⟩ := pull g d G hG hdeg
  refine ⟨F, hF, hdF, hmany.trans ?_⟩
  have sub : (J T).filter (fun p => eval (fun i => p i) G = 0) ⊆
      (T.filter (fun p => eval (fun i => p i) F = 0)).image f := by
    intro u hu
    obtain ⟨huT, huG⟩ := Finset.mem_filter.mp hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huT
    obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpT, ?_⟩)
    rw [evalF p hpY]
    exact mul_eq_zero_of_right _ huG
  exact_mod_cast (Finset.card_le_card sub).trans Finset.card_image_le

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1
