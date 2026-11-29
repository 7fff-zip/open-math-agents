import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
Separate the four points into rectangles with disjoint projections on both axes.
Within one such configuration the two anchor points determine the parameters.
The two remaining incidences then become explicit determinant equations.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Ordered localization of a linear four-uniform hypergraph with a marked vertex
set. On each axis, large equal-coordinate fibers can form their own bins. The
other bins have small mass, so pair uniqueness bounds the number of edges lost
to bin collisions. Pigeonholing the surviving rectangle patterns keeps a
quadratic number of edges, with the marked vertex in the first rectangle. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (ι : Type) (I : Finset ι) (edge : ι → Finset ℝ²) (T U : Finset ℝ²),
      N ≤ T.card → ε * (T.card : ℝ)^2 ≤ I.card →
      (∀ l ∈ I, edge l ⊆ T ∧ (edge l).card = 4 ∧ (edge l ∩ U).Nonempty) →
      (∀ l ∈ I, ∀ k : Fin 2, Set.InjOn (fun p : ℝ² => p k) (edge l)) →
      (∀ l ∈ I, ∀ t ∈ I, ∀ p ∈ edge l, ∀ q ∈ edge l, p ≠ q →
        p ∈ edge t → q ∈ edge t → l = t) →
      ∃ B : Fin 4 → Finset ℝ², (∀ i, B i ⊆ T) ∧ B 0 ⊆ U ∧
        (∀ i j, i ≠ j → ∀ k : Fin 2,
          (∀ p ∈ B i, ∀ q ∈ B j, p k < q k) ∨
          (∀ p ∈ B j, ∀ q ∈ B i, p k < q k)) ∧
        δ * (T.card : ℝ)^2 ≤ (I.filter (fun l => ∀ i, (edge l ∩ B i).Nonempty)).card

/-- In four separated sets, count pairs from the first two sets whose determinant
equation has a completion in each of the last two. Here the determinant uses
coordinates (y / x, y), in which the original curves are straight lines. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ B : Fin 4 → Finset ℝ²,
      (∀ i, (B i).card ≤ n) →
      (∀ i j, i ≠ j → ∀ k : Fin 2,
        (∀ p ∈ B i, ∀ q ∈ B j, p k < q k) ∨
        (∀ p ∈ B j, ∀ q ∈ B i, p k < q k)) →
      (∀ i, ∀ p ∈ B i, p 0 ≠ 0 ∧ p 1 ≠ 0) →
      (∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        ((Finset.univ.biUnion B).filter (fun p => p 0 * p 1 = a * p 1 + b * p 0)).card ≤ 4) →
      let m := fun p : ℝ² => p 1 / p 0
      let col := fun p q r : ℝ² =>
        (r 1 - p 1) * (m q - m p) = (q 1 - p 1) * (m r - m p)
      δ * (n : ℝ)^2 ≤ (((B 0) ×ˢ (B 1)).filter (fun pq =>
        m pq.1 ≠ m pq.2 ∧ (∃ r ∈ B 2, col pq.1 pq.2 r) ∧
          (∃ s ∈ B 3, col pq.1 pq.2 s))).card →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
        c * (n : ℝ) ≤ ((B 0).filter (fun p => eval (fun i => p i) G = 0)).card

lemma fixed_coord {x y z a b : ℝ} (hx : x ≠ 0) (hb : b ≠ 0)
    (hy : x * y = a * y + b * x) (hz : x * z = a * z + b * x) : y = z := by
  have hxa : x - a ≠ 0 := by
    intro h
    have : b * x = 0 := by linear_combination y * h - hy
    exact (mul_ne_zero hb hx) this
  have h : (x - a) * (y - z) = 0 := by linear_combination hy - hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hxa)

lemma params_unique {x y u v a b c e : ℝ} (hx : x ≠ 0) (hu : u ≠ 0)
    (hne : y ≠ v)
    (hp : x * y = a * y + b * x) (hr : u * v = a * v + b * u)
    (hp' : x * y = c * y + e * x) (hr' : u * v = c * v + e * u) :
    a = c ∧ b = e := by
  have hd : u * y - x * v ≠ 0 := by
    intro h
    have hzero : x * u * (y - v) = 0 := by
      linear_combination u * hp - x * hr + a * h
    exact (mul_ne_zero (mul_ne_zero hx hu) (sub_ne_zero.mpr hne)) hzero
  have hzero : (a - c) * (u * y - x * v) = 0 := by
    linear_combination u * (hp' - hp) - x * (hr' - hr)
  have hac := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hd)
  subst c
  have hbx : (b - e) * x = 0 := by linear_combination hp' - hp
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hbx).resolve_right hx)⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1.H2 := by
  intro hloc hdet η hη
  obtain ⟨δ, hδ, N₁, localize⟩ := hloc (η^2 / 4) (by positivity)
  obtain ⟨d, c, hc, N₂, capture⟩ := hdet δ hδ
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro T U hN hUT hU hoff hcap hstars
  let incident := fun (p : ℝ²) (l : ℝ × ℝ) => p 0 * p 1 = l.1 * p 1 + l.2 * p 0
  let edge := fun l : ℝ × ℝ => T.filter (fun p => incident p l)
  have hex (p : ℝ²) (hp : p ∈ U) : ∃ A : Finset (ℝ × ℝ),
      η * (T.card : ℝ) ≤ A.card ∧
      ∀ l ∈ A, l.1 ≠ 0 ∧ l.2 ≠ 0 ∧ incident p l ∧ 4 ≤ (edge l).card := hstars p hp
  choose! star hstar using hex
  let I := U.biUnion star
  have edge_info (l) (hl : l ∈ I) :
      l.1 ≠ 0 ∧ l.2 ≠ 0 ∧ edge l ⊆ T ∧ (edge l).card = 4 ∧ (edge l ∩ U).Nonempty := by
    obtain ⟨p, hp, hlp⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨ha, hb, hpl, hfour⟩ := (hstar p hp).2 l hlp
    exact ⟨ha, hb, Finset.filter_subset _ _, le_antisymm (hcap _ _ ha hb) hfour,
      p, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hUT hp, hpl⟩, hp⟩⟩
  have hcount : η ^ 2 / 4 * (T.card : ℝ)^2 ≤ I.card := by
    have hlow (p) (hp : p ∈ U) :
        η * (T.card : ℝ) ≤ (I.bipartiteAbove incident p).card := by
      refine (hstar p hp).1.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, hl⟩, ((hstar p hp).2 l hl).2.2.1⟩
    have hupp (l) (hl : l ∈ I) : ((U.bipartiteBelow incident l).card : ℝ) ≤ 4 := by
      have hsub : U.bipartiteBelow incident l ⊆ edge l :=
        Finset.filter_subset_filter _ hUT
      exact_mod_cast (Finset.card_le_card hsub).trans (edge_info l hl).2.2.2.1.le
    have h := Finset.card_nsmul_le_card_nsmul incident hlow hupp
    simp only [nsmul_eq_mul] at h
    have hprod := mul_le_mul_of_nonneg_right hU (show 0 ≤ η * (T.card : ℝ) by positivity)
    nlinarith
  have hinj (l) (hl : l ∈ I) (k : Fin 2) : Set.InjOn (fun p : ℝ² => p k) (edge l) := by
    intro p hp q hq h
    obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqT, hqL⟩ := Finset.mem_filter.mp hq
    change p 0 * p 1 = l.1 * p 1 + l.2 * p 0 at hpL
    change q 0 * q 1 = l.1 * q 1 + l.2 * q 0 at hqL
    have hpar := edge_info l hl
    fin_cases k
    · change p 0 = q 0 at h
      rw [← h] at hqL
      have hy := fixed_coord (hoff p hpT).1 hpar.2.1 hpL hqL
      ext i
      fin_cases i
      · exact h
      · exact hy
    · change p 1 = q 1 at h
      rw [← h] at hqL
      have hx : p 0 = q 0 := fixed_coord (hoff p hpT).2 hpar.1
        (a := l.2) (by linear_combination hpL) (by linear_combination hqL)
      ext i
      fin_cases i
      · exact hx
      · exact h
  have hunique (l) (hl : l ∈ I) (t) (_ht : t ∈ I) (p) (hp : p ∈ edge l)
      (q) (hq : q ∈ edge l) (hne : p ≠ q) (hp' : p ∈ edge t) (hq' : q ∈ edge t) : l = t := by
    have hy : p 1 ≠ q 1 := fun h => hne (hinj l hl 1 hp hq h)
    have hab := params_unique (hoff p (Finset.mem_filter.mp hp).1).1
      (hoff q (Finset.mem_filter.mp hq).1).1 hy
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
      (Finset.mem_filter.mp hp').2 (Finset.mem_filter.mp hq').2
    exact Prod.ext hab.1 hab.2
  obtain ⟨B, hBT, hBU, hsep, hmany⟩ := localize (ℝ × ℝ) I edge T U
    ((le_max_left _ _).trans hN) hcount (fun l hl => (edge_info l hl).2.2) hinj hunique
  let J := I.filter (fun l => ∀ i, (edge l ∩ B i).Nonempty)
  have hpoint (l : ℝ × ℝ) (i : Fin 4) (hl : l ∈ J) : ∃ p, p ∈ edge l ∧ p ∈ B i := by
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hl).2 i
    exact ⟨p, Finset.mem_inter.mp hp⟩
  choose! pt hpt using hpoint
  let pair := fun l => (pt l 0, pt l 1)
  have hdiff (l) (hl : l ∈ J) : pt l 0 1 ≠ pt l 1 1 := by
    obtain h | h := hsep 0 1 (by decide) 1
    · exact (h _ (hpt l 0 hl).2 _ (hpt l 1 hl).2).ne
    · exact (h _ (hpt l 1 hl).2 _ (hpt l 0 hl).2).ne'
  have hpair : Set.InjOn pair (J : Set (ℝ × ℝ)) := by
    intro l hl t ht h
    have h0 : pt l 0 = pt t 0 := congrArg Prod.fst h
    have h1 : pt l 1 = pt t 1 := congrArg Prod.snd h
    exact hunique l (Finset.mem_filter.mp hl).1 t (Finset.mem_filter.mp ht).1
      _ (hpt l 0 hl).1 _ (hpt l 1 hl).1 (fun he => hdiff l hl (he ▸ rfl))
      (h0 ▸ (hpt t 0 ht).1) (h1 ▸ (hpt t 1 ht).1)
  let m := fun p : ℝ² => p 1 / p 0
  let col := fun p q r : ℝ² =>
    (r 1 - p 1) * (m q - m p) = (q 1 - p 1) * (m r - m p)
  let pairs := ((B 0) ×ˢ (B 1)).filter (fun pq =>
    m pq.1 ≠ m pq.2 ∧ (∃ r ∈ B 2, col pq.1 pq.2 r) ∧ (∃ s ∈ B 3, col pq.1 pq.2 s))
  have hsub : J.image pair ⊆ pairs := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
    have hline (i : Fin 4) : pt l i 1 = l.1 * m (pt l i) + l.2 := by
      obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp (hpt l i hl).1
      dsimp [m]
      field_simp [(hoff _ hpT).1]
      linear_combination hpL
    have hcol (i : Fin 4) : col (pt l 0) (pt l 1) (pt l i) := by
      dsimp only [col]
      rw [hline i, hline 0, hline 1]
      ring
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨(hpt l 0 hl).2, (hpt l 1 hl).2⟩, ?_,
      ⟨pt l 2, (hpt l 2 hl).2, hcol 2⟩, ⟨pt l 3, (hpt l 3 hl).2, hcol 3⟩⟩
    intro he
    apply hdiff l hl
    rw [hline 0, hline 1, show m (pt l 0) = m (pt l 1) from he]
  have hpairs : δ * (T.card : ℝ)^2 ≤ pairs.card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hpair] at hle
    exact hmany.trans (Nat.cast_le.mpr hle)
  have hunion : Finset.univ.biUnion B ⊆ T := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact hBT i hi
  obtain ⟨G, hG, hd, hzeros⟩ := capture T.card ((le_max_right _ _).trans hN) B
    (fun i => Finset.card_le_card (hBT i)) hsep (fun i p hp => hoff p (hBT i hp))
    (fun a b ha hb => (Finset.card_le_card (Finset.filter_subset_filter _ hunion)).trans
      (hcap a b ha hb)) hpairs
  exact ⟨G, hG, hd, hzeros.trans (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.filter_subset_filter _ hBU)))⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R1
