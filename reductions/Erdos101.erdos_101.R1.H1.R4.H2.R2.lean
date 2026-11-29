import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4

/-!
Four-point lines meeting a marked set give a dense linear hypergraph.
After extracting four separated graphs, each surviving line has a unique
slope-intercept pair which occurs in two independent secant tables.
The marked graph is the first input to the first table.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Ordered extraction for a linear four-uniform hypergraph. Partition the second
coordinates into consecutive bands of small mass. Edges hitting one band twice
are bounded by the number of within-band pairs, since a pair determines an edge.
Pigeonhole the surviving edges by their four bands and the marked band. In each
band one can then select one vertex per height, at a constant loss since each
height has at most four vertices. The labels need no geometric realization. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S →
      (∀ t : ℝ, (S.filter (fun p => p 1 = t)).card ≤ 4) →
      ∀ (ι : Type) (A : Finset ι) (e : ι → Finset ℝ²),
        δ * (S.card : ℝ)^2 ≤ A.card →
        (∀ a ∈ A, e a ⊆ S ∧ (e a).card = 4 ∧ ∃ p ∈ W, p ∈ e a) →
        (∀ a ∈ A, ∀ b ∈ A, ∀ p ∈ e a, ∀ q ∈ e a,
          p ≠ q → p ∈ e b → q ∈ e b → a = b) →
        ∃ (D : Fin 4 → Finset ℝ) (f : ℝ → ℝ),
          let g := fun t => (WithLp.toLp 2 ![f t, t] : ℝ²)
          (∀ i j, i ≠ j →
            (∀ x ∈ D i, ∀ y ∈ D j, x < y) ∨ (∀ x ∈ D i, ∀ y ∈ D j, y < x)) ∧
          (∀ i, (D i).image g ⊆ S) ∧ (D 0).image g ⊆ W ∧
          ∃ B ⊆ A, κ * (S.card : ℝ)^2 ≤ B.card ∧
            ∀ a ∈ B, ∀ i, ∃ t ∈ D i, g t ∈ e a

/-- A one-variable divided-difference problem. Each pair of samples gives a
slope and intercept. Compare the table for bands zero and one to the table
for bands two and three. If the tables have quadratically many distinct common
entries, there is bounded-degree algebraic dependence on the marked band.
The agreement bound is imposed on all affine functions on the sampled domain. -/
def H2 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ (D : Fin 4 → Finset ℝ) (f : ℝ → ℝ),
      (∀ i j, i ≠ j →
        (∀ x ∈ D i, ∀ y ∈ D j, x < y) ∨ (∀ x ∈ D i, ∀ y ∈ D j, y < x)) →
      (Finset.univ.biUnion D).card ≤ n →
      (∀ m b : ℝ, ((Finset.univ.biUnion D).filter (fun t => f t = m*t+b)).card ≤ 4) →
      let sec := fun z : ℝ × ℝ =>
        let m := (f z.1 - f z.2) / (z.1 - z.2)
        (m, f z.1 - m*z.1)
      let table := fun i j => ((D i ×ˢ D j).image sec)
      κ * (n : ℝ)^2 ≤ ((table 0 1 ∩ table 2 3).card : ℝ) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * n ≤ ((D 0).filter (fun t => eval ![f t, t] F = 0)).card

lemma dense_lines_meeting {S T : Finset ℝ²} {τ : ℝ} (hτ : 0 < τ)
    (hTS : T ⊆ S) (hT : τ * S.card ≤ T.card)
    (hstars : ∀ p ∈ T, ∃ Ap : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ Ap.card ∧
      ∀ L ∈ Ap, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), (τ ^ 2 / 4) * (S.card : ℝ) ^ 2 ≤ A.card ∧
      ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L := by
  let Aall := (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset
  let A := Aall.filter (fun L => ∃ p ∈ T, p ∈ L)
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L := by
    intro L hL
    obtain ⟨hLall, hmeet⟩ := Finset.mem_filter.mp hL
    exact ⟨((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset).mp hLall, hmeet⟩
  have hdeg : ∀ p ∈ T, τ * (S.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ) := by
    intro p hp
    obtain ⟨Ap, hApcard, hAp⟩ := hstars p hp
    have hsub : Ap ⊆ A.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hpL, hfour⟩ := hAp L hL
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ⟨p, hp, hpL⟩⟩, hpL⟩
      exact ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset).mpr hfour
    exact hApcard.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hcount : (∑ p ∈ T, (A.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ A, (T.filter (fun p => p ∈ L)).card :=
    (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)).symm
  have hupper : (∑ p ∈ T, (A.filter (fun L => p ∈ L)).card) ≤ 4 * A.card := by
    rw [hcount]
    calc
      ∑ L ∈ A, (T.filter (fun p => p ∈ L)).card
        ≤ ∑ _L ∈ A, 4 := Finset.sum_le_sum fun L hL =>
          (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans_eq
            (OMA.R_Erdos101_erdos_101_R1.four_points (hA L hL).1)
      _ = 4 * A.card := by simp [mul_comm]
  have hlower : (τ * (S.card : ℝ)) * (τ * (S.card : ℝ)) ≤
      ∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
    calc
      (τ * (S.card : ℝ)) * (τ * (S.card : ℝ))
        ≤ (T.card : ℝ) * (τ * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = ∑ _p ∈ T, (τ * (S.card : ℝ)) := by simp
      _ ≤ ∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) :=
          Finset.sum_le_sum hdeg
  have hupperR : (∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ)) ≤ 4 * (A.card : ℝ) := by
    exact_mod_cast hupper
  refine ⟨A, ?_, hA⟩
  nlinarith only [hlower, hupperR]

lemma parametric_cap {S T : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²))
    (hT : T ⊆ S) (a v : ℝ²) (hparam : ∀ p ∈ T, ∃ r : ℝ, p = r • v +ᵥ a) :
    T.card ≤ 4 := by
  by_contra h
  obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ T.card by omega)
  apply hS (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans hT)) U.finite_toSet (by simpa using hcard)
  exact (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨a, v, fun p hp => hparam p (hU hp)⟩

lemma height_cap {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (t : ℝ) :
    (S.filter (fun p => p 1 = t)).card ≤ 4 := by
  apply parametric_cap hS (Finset.filter_subset _ _) (EuclideanSpace.single 1 t)
    (EuclideanSpace.single 0 1)
  intro p hp
  refine ⟨p 0, ?_⟩
  have ht := (Finset.mem_filter.mp hp).2
  ext i
  fin_cases i <;> simp [ht]

lemma separated_ne {D : Fin 4 → Finset ℝ}
    (hsep : ∀ i j, i ≠ j →
      (∀ x ∈ D i, ∀ y ∈ D j, x < y) ∨ (∀ x ∈ D i, ∀ y ∈ D j, y < x))
    {i j : Fin 4} (hij : i ≠ j) {x y : ℝ} (hx : x ∈ D i) (hy : y ∈ D j) : x ≠ y := by
  rcases hsep i j hij with h | h
  · exact (h x hx y hy).ne
  · exact (h x hx y hy).ne'

lemma secant_entry (f : ℝ → ℝ) {x y m b : ℝ} (hne : x ≠ y)
    (hx : f x = m*x+b) (hy : f y = m*y+b) :
    (let s := (f x - f y) / (x-y); (s, f x - s*x)) = (m,b) := by
  have hs : (f x - f y) / (x-y) = m := (div_eq_iff (sub_ne_zero.mpr hne)).mpr (by rw [hx, hy]; ring)
  dsimp only
  rw [hs, hx]
  congr 1
  ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R4.H2 := by
  intro extract overlap η hη
  obtain ⟨κ, hκ, N₁, hbands⟩ := extract (η^2/4) (by positivity)
  obtain ⟨d, c, hc, N₂, hsecants⟩ := overlap κ hκ
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro S W hN hWS hcap hW _ _ _ _ hstars
  obtain ⟨A, hsize, hA⟩ := dense_lines_meeting hη hWS hW hstars
  let e := fun L : AffineSubspace ℝ ℝ² => S.filter (fun p => p ∈ L)
  have hedges : ∀ L ∈ A, e L ⊆ S ∧ (e L).card = 4 ∧ ∃ p ∈ W, p ∈ e L := by
    intro L hL
    obtain ⟨hfour, p, hpW, hpL⟩ := hA L hL
    exact ⟨Finset.filter_subset _ _, OMA.R_Erdos101_erdos_101_R1.four_points hfour,
      p, hpW, Finset.mem_filter.mpr ⟨hWS hpW, hpL⟩⟩
  have hlinear : ∀ L ∈ A, ∀ M ∈ A, ∀ p ∈ e L, ∀ q ∈ e L,
      p ≠ q → p ∈ e M → q ∈ e M → L = M := by
    intro L hL M hM p hp q hq hpq hp' hq'
    have hline := OMA.R_Erdos101_erdos_101_R1.line_through (hA L hL).1
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq
    exact hline.symm.trans (OMA.R_Erdos101_erdos_101_R1.line_through (hA M hM).1
      (Finset.mem_filter.mp hp').2 (Finset.mem_filter.mp hq').2 hpq)
  obtain ⟨D, f, hsep, hsub, hmarked, B, hBA, hBsize, hhits⟩ :=
    hbands S W ((le_max_left _ _).trans hN) hWS (height_cap hcap) _ A e hsize hedges hlinear
  let g := fun t => (WithLp.toLp 2 ![f t, t] : ℝ²)
  have hinj : Function.Injective g := fun _ _ h => congrArg (fun p : ℝ² => p 1) h
  let U := Finset.univ.biUnion D
  have hUS : U.image g ⊆ S := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp ht
    exact hsub i (Finset.mem_image_of_mem g hti)
  have hcardU : U.card ≤ S.card := by
    simpa only [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hUS
  have hagree (m b : ℝ) : (U.filter (fun t => f t = m*t+b)).card ≤ 4 := by
    let T := U.filter (fun t => f t = m*t+b)
    rw [← Finset.card_image_of_injective T hinj]
    apply parametric_cap hcap ((Finset.image_subset_image (Finset.filter_subset _ _)).trans hUS)
      (EuclideanSpace.single 0 b) (EuclideanSpace.single 0 m + EuclideanSpace.single 1 1)
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨t, ?_⟩
    have ht' := (Finset.mem_filter.mp ht).2
    ext i
    fin_cases i
    · change f t = _
      simpa [mul_comm] using ht'
    · change t = _
      simp
  let sec := fun z : ℝ × ℝ =>
    let m := (f z.1 - f z.2) / (z.1 - z.2)
    (m, f z.1 - m*z.1)
  let table := fun i j => (D i ×ˢ D j).image sec
  have chart : ∀ L ∈ B, ∃ z : ℝ × ℝ, ∀ p : ℝ², p ∈ L ↔ p 0 = z.1 * p 1 + z.2 := by
    intro L hL
    rcases OMA.R_Erdos101_erdos_101_R1.charts (hA L (hBA hL)).1 with ⟨b, hb⟩ | ⟨m, b, h⟩
    · obtain ⟨x, hx, hxL⟩ := hhits L hL 0
      obtain ⟨y, hy, hyL⟩ := hhits L hL 1
      have hx' : x = b := (hb (g x)).mp (Finset.mem_filter.mp hxL).2
      have hy' : y = b := (hb (g y)).mp (Finset.mem_filter.mp hyL).2
      exact (separated_ne hsep (by decide : (0 : Fin 4) ≠ 1) hx hy (hx'.trans hy'.symm)).elim
    · exact ⟨(m,b), h⟩
  choose code hcode using chart
  let encode := fun L => if hL : L ∈ B then code L hL else (0,0)
  have henc (L) (hL : L ∈ B) (p : ℝ²) :
      p ∈ L ↔ p 0 = (encode L).1 * p 1 + (encode L).2 := by
    simpa [encode, hL] using hcode L hL p
  have injB : Set.InjOn encode (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL M hM h
    ext p
    rw [henc L hL, henc M hM, h]
  have inTable (L) (hL : L ∈ B) (i j : Fin 4) (hij : i ≠ j) : encode L ∈ table i j := by
    obtain ⟨x, hx, hxL⟩ := hhits L hL i
    obtain ⟨y, hy, hyL⟩ := hhits L hL j
    apply Finset.mem_image.mpr
    refine ⟨(x,y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
    exact secant_entry f (separated_ne hsep hij hx hy)
      ((henc L hL (g x)).mp (Finset.mem_filter.mp hxL).2)
      ((henc L hL (g y)).mp (Finset.mem_filter.mp hyL).2)
  have hcommon : B.image encode ⊆ table 0 1 ∩ table 2 3 := by
    rintro _ hz
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_inter.mpr ⟨inTable L hL 0 1 (by decide), inTable L hL 2 3 (by decide)⟩
  have hcount := Finset.card_le_card hcommon
  rw [Finset.card_image_of_injOn injB] at hcount
  obtain ⟨F, hF, hd, hmass⟩ := hsecants S.card ((le_max_right _ _).trans hN) D f
    hsep hcardU hagree (hBsize.trans (by exact_mod_cast hcount))
  refine Or.inr ⟨F, hF, hd, hmass.trans ?_⟩
  have hpush : ((D 0).filter (fun t => eval ![f t,t] F = 0)).image g ⊆
      W.filter (fun p => eval (fun i => p i) F = 0) := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨htD, htF⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hmarked (Finset.mem_image_of_mem g htD), htF⟩
  have hle := Finset.card_le_card hpush
  rw [Finset.card_image_of_injective _ hinj] at hle
  exact_mod_cast hle

end OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2
