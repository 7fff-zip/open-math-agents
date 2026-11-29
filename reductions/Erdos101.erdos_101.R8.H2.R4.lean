import OMAReductions.R_Erdos101_erdos_101_R8

-- Reduction Erdos101.erdos_101.R8.H2.R4 of step Erdos101.erdos_101.R8.H2

/-!
# Balanced `(2, 2)` Chord-Matching Core and Inversive Cubic Curve Exclusion (`R8.H2.R4`)

Target `OMA.R_Erdos101_erdos_101_R8.H2` asks for subquadratic sparsity `|U| ≤ ε |Sstar|^2` of exact
four-point circles through the origin in any large set `Sstar ⊆ ℝ² \ {0}` with no five points on
any origin-passing circle.

We prove unconditionally:
1. **Unique origin-circle determination (`origin_circle_unique_of_pair`)**: any two distinct
   nonzero points `q1 ≠ q2` lie on at most one circle `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1`.
2. **Bilateral `(2, 2)` chord-matching and part-size bounds (`chord_matching_bounds`,
   `part_card_lower_bound`)**: in any `(2, 2)`-bipartite minimum-degree origin-circle core
   `(A, B, U')`, circles in `U'` inject into ordered `A`-chords and ordered `B`-chords
   (`2 * |U'| ≤ |A|(|A| - 1)` and `2 * |U'| ≤ |B|(|B| - 1)`), while disjointness of opposite-side
   chords along any star forces `2 * δ * |Sstar| ≤ |A|` and `2 * δ * |Sstar| ≤ |B|`.
3. **Inversive Bézout cubic curve exclusion (`inversive_cubic_exclusion`)**: via origin inversion
   `q ↦ ((q 0 ^ 2 + q 1 ^ 2)⁻¹) • q`, any nonzero bivariate polynomial `P : MvPolynomial (Fin 2) ℝ`
   of `totalDegree ≤ 3` vanishes on the four inverted points of at most `3` circles in `U'`.

This splits `R8.H2` into:
- `H1`: balanced `(2, 2)` concyclic chord-bipartition (`Bool` 2-coloring first moment `3 / 8`) and
  minimum-degree vertex pruning (`3 / 16`).
- `H2`: subquadratic sparsity of balanced `(2, 2)` chord-matched four-point origin-circle cores
  equipped with linear part bounds, bilateral chord-matching bounds, and inversive cubic curve
  exclusion (`deg P ≤ 3 → ≤ 3` circles).
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R4

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R8
open scoped Classical Finset

/-- Balanced `(2, 2)` concyclic chord-bipartition and minimum-degree pruning on four-point circles
through the origin. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ Sstar U : Finset ℝ²,
      (∀ u ∈ U, u ≠ 0 ∧
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) →
      ε * (Sstar.card : ℝ) ^ 2 < (U.card : ℝ) →
      ∃ A B U' : Finset ℝ²,
        A ⊆ Sstar ∧ B ⊆ Sstar ∧ Disjoint A B ∧ U' ⊆ U ∧
        δ * (Sstar.card : ℝ) ^ 2 ≤ (U'.card : ℝ) ∧
        (∀ u ∈ U',
          (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2 ∧
          (B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2) ∧
        (∀ q ∈ A ∪ B,
          δ * (Sstar.card : ℝ) ≤
            ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ))

/-- Core: subquadratic sparsity of balanced `(2, 2)` chord-matched four-point origin-circle cores
with bilateral chord-matching conservation and inversive degree-`≤ 3` curve exclusion. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ N : ℕ,
    ∀ Sstar A B U' : Finset ℝ²,
      N ≤ Sstar.card → (0 : ℝ²) ∉ Sstar →
      A ⊆ Sstar → B ⊆ Sstar → Disjoint A B →
      2 * δ * (Sstar.card : ℝ) ≤ (A.card : ℝ) →
      2 * δ * (Sstar.card : ℝ) ≤ (B.card : ℝ) →
      2 * U'.card ≤ A.card * (A.card - 1) →
      2 * U'.card ≤ B.card * (B.card - 1) →
      (∀ u : ℝ², u ≠ 0 →
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4) →
      (∀ u ∈ U', u ≠ 0 ∧
        (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2 ∧
        (B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2) →
      (∀ q ∈ A ∪ B,
        δ * (Sstar.card : ℝ) ≤
          ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (U'.filter (fun u =>
          ∀ q ∈ (A ∪ B).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1),
            MvPolynomial.eval (fun i => ((q 0 ^ 2 + q 1 ^ 2)⁻¹) * q i) P = 0)).card ≤ 3) →
      (U'.card : ℝ) < δ * (Sstar.card : ℝ) ^ 2

lemma r2_ext {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma sq_norm_pos_of_ne_zero {q : ℝ²} (hq : q ≠ 0) : 0 < q 0 ^ 2 + q 1 ^ 2 := by
  simpa using sq_dist_pos (o := (0 : ℝ²)) hq

/-- Two distinct nonzero points on an origin-passing circle uniquely determine its parameter `u`. -/
lemma origin_circle_unique_of_pair {q1 q2 u v : ℝ²}
    (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hne : q1 ≠ q2)
    (hu1 : q1 0 ^ 2 + q1 1 ^ 2 = u 0 * q1 0 + u 1 * q1 1)
    (hu2 : q2 0 ^ 2 + q2 1 ^ 2 = u 0 * q2 0 + u 1 * q2 1)
    (hv1 : q1 0 ^ 2 + q1 1 ^ 2 = v 0 * q1 0 + v 1 * q1 1)
    (hv2 : q2 0 ^ 2 + q2 1 ^ 2 = v 0 * q2 0 + v 1 * q2 1) :
    u = v := by
  have hd1_pos : 0 < q1 0 ^ 2 + q1 1 ^ 2 := sq_norm_pos_of_ne_zero hq1
  have hd2_pos : 0 < q2 0 ^ 2 + q2 1 ^ 2 := sq_norm_pos_of_ne_zero hq2
  have hdet_ne : q1 0 * q2 1 - q1 1 * q2 0 ≠ 0 := by
    intro hdet
    have hscale : (q1 0 ^ 2 + q1 1 ^ 2) * q2 0 = (q1 0 * q2 0 + q1 1 * q2 1) * q1 0 ∧
        (q1 0 ^ 2 + q1 1 ^ 2) * q2 1 = (q1 0 * q2 0 + q1 1 * q2 1) * q1 1 := by
      constructor
      · linear_combination -q1 1 * hdet
      · linear_combination q1 0 * hdet
    let c : ℝ := (q1 0 * q2 0 + q1 1 * q2 1) / (q1 0 ^ 2 + q1 1 ^ 2)
    have hq20 : q2 0 = c * q1 0 := by
      dsimp [c]; field_simp [hd1_pos.ne']; linarith [hscale.1]
    have hq21 : q2 1 = c * q1 1 := by
      dsimp [c]; field_simp [hd1_pos.ne']; linarith [hscale.2]
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_mul] at hq20 hq21
      exact hq2 (r2_ext hq20 hq21)
    have hsq2 : q2 0 ^ 2 + q2 1 ^ 2 = c ^ 2 * (q1 0 ^ 2 + q1 1 ^ 2) := by
      rw [hq20, hq21]; ring
    have hrhs2 : u 0 * q2 0 + u 1 * q2 1 = c * (u 0 * q1 0 + u 1 * q1 1) := by
      rw [hq20, hq21]; ring
    have heqc : c ^ 2 * (q1 0 ^ 2 + q1 1 ^ 2) = c * (q1 0 ^ 2 + q1 1 ^ 2) := by
      calc
        c ^ 2 * (q1 0 ^ 2 + q1 1 ^ 2) = q2 0 ^ 2 + q2 1 ^ 2 := hsq2.symm
        _ = u 0 * q2 0 + u 1 * q2 1 := hu2
        _ = c * (u 0 * q1 0 + u 1 * q1 1) := hrhs2
        _ = c * (q1 0 ^ 2 + q1 1 ^ 2) := by rw [← hu1]
    have hc1 : c = 1 := by
      have hmul : c * (c - 1) * (q1 0 ^ 2 + q1 1 ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd1_pos.ne') with h0 | h1
      · exact False.elim (hc_ne h0)
      · linarith
    rw [hc1, one_mul] at hq20 hq21
    exact hne (r2_ext hq20.symm hq21.symm)
  have heq1 : (u 0 - v 0) * q1 0 + (u 1 - v 1) * q1 1 = 0 := by linarith
  have heq2 : (u 0 - v 0) * q2 0 + (u 1 - v 1) * q2 1 = 0 := by linarith
  have hu0 : (q1 0 * q2 1 - q1 1 * q2 0) * (u 0 - v 0) = 0 := by
    linear_combination q2 1 * heq1 - q1 1 * heq2
  have hu1' : (q1 0 * q2 1 - q1 1 * q2 0) * (u 1 - v 1) = 0 := by
    linear_combination -q2 0 * heq1 + q1 0 * heq2
  have h0 : u 0 = v 0 := sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left hdet_ne)
  have h1 : u 1 = v 1 := sub_eq_zero.mp ((mul_eq_zero.mp hu1').resolve_left hdet_ne)
  exact r2_ext h0 h1

/-- Chord-matching conservation: if every circle in `U'` meets `X ⊆ ℝ² \ {0}` in exactly `2`
points, then `2 * U'.card ≤ X.card * (X.card - 1)`. -/
lemma chord_matching_bound {X U' : Finset ℝ²}
    (hX0 : (0 : ℝ²) ∉ X)
    (hU'X : ∀ u ∈ U',
      (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2) :
    2 * U'.card ≤ X.card * (X.card - 1) := by
  let chords : ℝ² → Finset (ℝ² × ℝ²) := fun u =>
    (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).offDiag
  have hdisj : (U' : Set ℝ²).PairwiseDisjoint chords := by
    intro u1 hu1 u2 hu2 hne
    refine Finset.disjoint_left.mpr fun qp h1 h2 => ?_
    obtain ⟨h1a, h1b, hqp_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp h2
    obtain ⟨hqX, hqu1⟩ := Finset.mem_filter.mp h1a
    obtain ⟨hpX, hpu1⟩ := Finset.mem_filter.mp h1b
    obtain ⟨_, hqu2⟩ := Finset.mem_filter.mp h2a
    obtain ⟨_, hpu2⟩ := Finset.mem_filter.mp h2b
    have hq0 : qp.1 ≠ 0 := fun h => hX0 (h ▸ hqX)
    have hp0 : qp.2 ≠ 0 := fun h => hX0 (h ▸ hpX)
    exact hne (origin_circle_unique_of_pair hq0 hp0 hqp_ne hqu1 hpu1 hqu2 hpu2)
  have hcard2 : ∀ u ∈ U', (chords u).card = 2 := by
    intro u hu
    dsimp [chords]
    rw [Finset.offDiag_card, hU'X u hu]
  have hsub : U'.biUnion chords ⊆ X.offDiag := by
    intro qp hqp
    obtain ⟨u, _, hqpu⟩ := Finset.mem_biUnion.mp hqp
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hqpu
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
  calc
    2 * U'.card = ∑ u ∈ U', (chords u).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (U'.biUnion chords).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card hsub
    _ = X.card * X.card - X.card := X.offDiag_card
    _ = X.card * (X.card - 1) := (Nat.mul_sub_one X.card X.card).symm

/-- Star-chord disjointness: around any vertex `a ∈ X`, incident circles in `U'` cut pairwise
disjoint `2`-point chords in a disjoint set `Y ⊆ ℝ² \ {0}`, forcing `2 * deg_{U'}(a) ≤ Y.card`. -/
lemma star_opposite_chord_bound {X Y U' : Finset ℝ²}
    (hX0 : (0 : ℝ²) ∉ X) (hY0 : (0 : ℝ²) ∉ Y) (hXY : Disjoint X Y)
    (hU'Y : ∀ u ∈ U',
      (Y.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)
    {a : ℝ²} (haX : a ∈ X) :
    2 * (U'.filter (fun u => a 0 ^ 2 + a 1 ^ 2 = u 0 * a 0 + u 1 * a 1)).card ≤ Y.card := by
  let S_a := U'.filter (fun u => a 0 ^ 2 + a 1 ^ 2 = u 0 * a 0 + u 1 * a 1)
  let fib : ℝ² → Finset ℝ² := fun u =>
    Y.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
  have ha0 : a ≠ 0 := fun h => hX0 (h ▸ haX)
  have hdisj : (S_a : Set ℝ²).PairwiseDisjoint fib := by
    intro u1 hu1 u2 hu2 hne
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    obtain ⟨_, hau1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨_, hau2⟩ := Finset.mem_filter.mp hu2
    obtain ⟨hbY, hbu1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨_, hbu2⟩ := Finset.mem_filter.mp hb2
    have hb0 : b ≠ 0 := fun h => hY0 (h ▸ hbY)
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hXY haX (h ▸ hbY)
    exact hne (origin_circle_unique_of_pair ha0 hb0 hab hau1 hbu1 hau2 hbu2)
  have hcard2 : ∀ u ∈ S_a, (fib u).card = 2 :=
    fun u hu => hU'Y u (Finset.mem_filter.mp hu).1
  have hsub : S_a.biUnion fib ⊆ Y := by
    intro b hb
    obtain ⟨u, _, hbu⟩ := Finset.mem_biUnion.mp hb
    exact (Finset.mem_filter.mp hbu).1
  calc
    2 * S_a.card = ∑ u ∈ S_a, (fib u).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (S_a.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Y.card := Finset.card_le_card hsub

lemma eval_line_poly (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_le (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u P).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (P.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree := (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ P.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

/-- If `P` (`totalDegree ≤ 3`) vanishes on the inverted images of `4` distinct nonzero points of an
origin-circle `u ≠ 0`, then `P` vanishes on the entire inverted affine line `u 0 * x 0 + u 1 * x 1 = 1`. -/
lemma vanish_on_inverted_circle_line {C : Finset ℝ²} {u : ℝ²}
    (hu : u ≠ 0) (hC0 : (0 : ℝ²) ∉ C) (hC4 : C.card = 4)
    (hCu : ∀ q ∈ C, q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
    {P : MvPolynomial (Fin 2) ℝ} (hd : P.totalDegree ≤ 3)
    (hvan : ∀ q ∈ C, MvPolynomial.eval (fun i => ((q 0 ^ 2 + q 1 ^ 2)⁻¹) * q i) P = 0) :
    ∀ x : ℝ², u 0 * x 0 + u 1 * x 1 = 1 → MvPolynomial.eval (fun i => x i) P = 0 := by
  let d : ℝ := u 0 ^ 2 + u 1 ^ 2
  have hd_pos : 0 < d := sq_norm_pos_of_ne_zero hu
  have hd_nz : d ≠ 0 := hd_pos.ne'
  let a : ℝ² := d⁻¹ • u
  let v : ℝ² := (-u 1) • EuclideanSpace.single 0 (1 : ℝ) +
    (u 0) • EuclideanSpace.single 1 (1 : ℝ)
  have ha0 : a 0 = u 0 / d := by simp [a, div_eq_inv_mul]
  have ha1 : a 1 = u 1 / d := by simp [a, div_eq_inv_mul]
  have hv0 : v 0 = -u 1 := by simp [v]
  have hv1 : v 1 = u 0 := by simp [v]
  let tOf : ℝ² → ℝ := fun x => ((-u 1) * x 0 + u 0 * x 1) / d
  have hparam : ∀ x : ℝ², u 0 * x 0 + u 1 * x 1 = 1 → x = a + tOf x • v := by
    intro x hx
    have ht_mul : tOf x * d = (-u 1) * x 0 + u 0 * x 1 := div_mul_cancel₀ _ hd_nz
    apply r2_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha0, hv0]
      apply eq_of_sub_eq_zero
      have hmul : (x 0 - (u 0 / d + tOf x * -u 1)) * d = 0 := by
        calc
          (x 0 - (u 0 / d + tOf x * -u 1)) * d
              = x 0 * d - u 0 / d * d + (tOf x * d) * u 1 := by ring
          _ = x 0 * d - u 0 + ((-u 1) * x 0 + u 0 * x 1) * u 1 := by
            rw [div_mul_cancel₀ _ hd_nz, ht_mul]
          _ = 0 := by dsimp only [d]; linear_combination u 0 * hx
      exact (mul_eq_zero.mp hmul).resolve_right hd_nz
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1, hv1]
      apply eq_of_sub_eq_zero
      have hmul : (x 1 - (u 1 / d + tOf x * u 0)) * d = 0 := by
        calc
          (x 1 - (u 1 / d + tOf x * u 0)) * d
              = x 1 * d - u 1 / d * d - (tOf x * d) * u 0 := by ring
          _ = x 1 * d - u 1 - ((-u 1) * x 0 + u 0 * x 1) * u 0 := by
            rw [div_mul_cancel₀ _ hd_nz, ht_mul]
          _ = 0 := by dsimp only [d]; linear_combination u 1 * hx
      exact (mul_eq_zero.mp hmul).resolve_right hd_nz
  let ι : ℝ² → ℝ² := fun q => ((q 0 ^ 2 + q 1 ^ 2)⁻¹) • q
  have hι_line : ∀ q ∈ C, u 0 * (ι q) 0 + u 1 * (ι q) 1 = 1 := by
    intro q hq
    have hq0 : q ≠ 0 := fun h => hC0 (h ▸ hq)
    have hq_nz : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := (sq_norm_pos_of_ne_zero hq0).ne'
    have hcir := hCu q hq
    simp only [ι, PiLp.smul_apply, smul_eq_mul]
    field_simp [hq_nz]
    linarith
  have hι_inj : Set.InjOn ι (C : Set ℝ²) := by
    intro q1 hq1 q2 hq2 heq
    have hq1_0 : q1 ≠ 0 := fun h => hC0 (h ▸ hq1)
    have hq2_0 : q2 ≠ 0 := fun h => hC0 (h ▸ hq2)
    have hinv1 := (inversion_involutive (o := (0 : ℝ²)) hq1_0).2
    have hinv2 := (inversion_involutive (o := (0 : ℝ²)) hq2_0).2
    simp only [PiLp.zero_apply, sub_zero, add_zero] at hinv1 hinv2
    change (((ι q1 0) ^ 2 + (ι q1 1) ^ 2)⁻¹) • ι q1 = q1 at hinv1
    change (((ι q2 0) ^ 2 + (ι q2 1) ^ 2)⁻¹) • ι q2 = q2 at hinv2
    rw [← hinv1, ← hinv2, heq]
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P
  have hg_zero : g = 0 := by
    by_contra hg0
    have hcomp_inj : Set.InjOn (fun q => tOf (ι q)) (C : Set ℝ²) := by
      intro q1 hq1 q2 hq2 heq
      dsimp only at heq
      apply hι_inj hq1 hq2
      have e1 := hparam (ι q1) (hι_line q1 hq1)
      have e2 := hparam (ι q2) (hι_line q2 hq2)
      rw [e1, e2, heq]
    let R : Finset ℝ := C.image (fun q => tOf (ι q))
    have hR_card : R.card = 4 := (Finset.card_image_of_injOn hcomp_inj).trans hC4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨q, hqC, rfl⟩ := Finset.mem_image.mp ht
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly,
        ← hparam (ι q) (hι_line q hqC)]
      simpa [ι, PiLp.smul_apply, smul_eq_mul] using hvan q hqC
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le P a v).trans hd
    omega
  intro x hx
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hx, ← eval_line_poly P a v (tOf x)]
  exact hev

/-- Inversive Bézout cubic exclusion: any nonzero bivariate polynomial `P ∈ ℝ[X, Y]` of total
degree `≤ 3` vanishes on the four inverted points of at most `3` circles in `U'`. -/
lemma inversive_cubic_exclusion {A B U' : Finset ℝ²}
    (hA0 : (0 : ℝ²) ∉ A) (hB0 : (0 : ℝ²) ∉ B) (hAB : Disjoint A B)
    (hU' : ∀ u ∈ U', u ≠ 0 ∧
      (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2 ∧
      (B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hd : P.totalDegree ≤ 3) :
    (U'.filter (fun u =>
      ∀ q ∈ (A ∪ B).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1),
        MvPolynomial.eval (fun i => ((q 0 ^ 2 + q 1 ^ 2)⁻¹) * q i) P = 0)).card ≤ 3 := by
  suffices hmain : ∀ UF : Finset ℝ²,
      (∀ u ∈ UF, u ∈ U' ∧
        ∀ q ∈ (A ∪ B).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1),
          MvPolynomial.eval (fun i => ((q 0 ^ 2 + q 1 ^ 2)⁻¹) * q i) P = 0) →
      UF.card ≤ 3 by
    have hgen : ∀ (inst : DecidablePred (fun u : ℝ² =>
        ∀ q ∈ (A ∪ B).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1),
          MvPolynomial.eval (fun i => ((q 0 ^ 2 + q 1 ^ 2)⁻¹) * q i) P = 0)),
        (@Finset.filter ℝ² _ inst U').card ≤ 3 :=
      fun inst => hmain _ (fun u hu => (@Finset.mem_filter ℝ² _ inst U' u).mp hu)
    exact hgen _
  intro UF hUF
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    let px : ℝ² := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
    have hpx : (fun i : Fin 2 => px i) = x := by
      ext i; fin_cases i <;> simp [px]
    rw [← hpx]
    exact hall px
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hline_van : ∀ u ∈ UF, ∀ x : ℝ², u 0 * x 0 + u 1 * x 1 = 1 →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro u hu x hx
    obtain ⟨huU', hvan⟩ := hUF u hu
    obtain ⟨hu_nz, hA2, hB2⟩ := hU' u huU'
    let Cu := (A ∪ B).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)
    have hCu_eq : Cu = (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)) ∪
        (B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)) :=
      Finset.filter_union _ _ _
    have hCu_disj : Disjoint
        (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1))
        (B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)) :=
      hAB.mono (Finset.filter_subset _ A) (Finset.filter_subset _ B)
    have hCu4 : Cu.card = 4 := by
      rw [hCu_eq, Finset.card_union_of_disjoint hCu_disj, hA2, hB2]
    have hCu0 : (0 : ℝ²) ∉ Cu := by
      intro h0
      rcases Finset.mem_union.mp (Finset.mem_filter.mp h0).1 with h0A | h0B
      · exact hA0 h0A
      · exact hB0 h0B
    exact vanish_on_inverted_circle_line hu_nz hCu0 hCu4
      (fun q hq => (Finset.mem_filter.mp hq).2) hd hvan x hx
  let r : ℝ² → ℝ := fun u => 1 - (u 0 * p0 0 + u 1 * p0 1)
  have hr_nz : ∀ u ∈ UF, r u ≠ 0 := by
    intro u hu hr0
    have hon : u 0 * p0 0 + u 1 * p0 1 = 1 := by dsimp [r] at hr0; linarith
    exact hp0P (hline_van u hu p0 hon)
  let bad1 : Finset ℝ := UF.image (fun u => -u 0 / u 1)
  let bad2 : Finset ℝ := (UF ×ˢ UF).image (fun uv =>
    (r uv.2 * uv.1 0 - r uv.1 * uv.2 0) / (r uv.1 * uv.2 1 - r uv.2 * uv.1 1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ u ∈ UF, u 0 + s * u 1 ≠ 0 := by
    intro u hu h0
    by_cases hu1_0 : u 1 = 0
    · rw [hu1_0, mul_zero, add_zero] at h0
      exact (hU' u (hUF u hu).1).1 (r2_ext h0 hu1_0)
    · apply hs1
      refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
      field_simp [hu1_0]; linarith
  let dir : ℝ² := EuclideanSpace.single 0 (1 : ℝ) + s • EuclideanSpace.single 1 (1 : ℝ)
  have hdir0 : dir 0 = 1 := by simp [dir]
  have hdir1 : dir 1 = s := by simp [dir]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly, zero_smul, add_zero] at hev
    exact hp0P hev
  let tval : ℝ² → ℝ := fun u => r u / (u 0 + s * u 1)
  have ht_inj : Set.InjOn tval (UF : Set ℝ²) := by
    intro u1 hu1 u2 hu2 hxy
    have hu1m : u1 ∈ UF := hu1
    have hu2m : u2 ∈ UF := hu2
    have hd1 := hden_nz u1 hu1m
    have hd2 := hden_nz u2 hu2m
    have hcross : r u1 * (u2 0 + s * u2 1) = r u2 * (u1 0 + s * u1 1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r u1 * u2 1 - r u2 * u1 1 = 0
    · have hnum : r u2 * u1 0 - r u1 * u2 0 = 0 := by
        linear_combination -hcross + s * hcoef
      have hr1_nz : r u1 ≠ 0 := hr_nz u1 hu1m
      have hreq : r u1 - r u2 = 0 := by
        dsimp only [r] at hcoef hnum ⊢
        linear_combination -(p0 0) * hnum + (p0 1) * hcoef
      have hr12 : r u2 = r u1 := by linarith
      rw [hr12] at hcoef hnum
      have h0_mul : r u1 * (u1 0 - u2 0) = 0 := by linarith
      have h1_mul : r u1 * (u2 1 - u1 1) = 0 := by linarith
      have h0 : u1 0 = u2 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0_mul).resolve_left hr1_nz)
      have h1 : u1 1 = u2 1 := (sub_eq_zero.mp ((mul_eq_zero.mp h1_mul).resolve_left hr1_nz)).symm
      exact r2_ext h0 h1
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(u1, u2), Finset.mem_product.mpr ⟨hu1m, hu2m⟩, ?_⟩
      dsimp
      field_simp [hcoef]
      linarith
  let rootsF : Finset ℝ := UF.image tval
  have hroots_card : rootsF.card = UF.card := Finset.card_image_of_injOn ht_inj
  have hroots_sub : rootsF.val ⊆ h.roots := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    apply hline_van u hu (p0 + tval u • dir)
    have hd_u := hden_nz u hu
    have ht_mul : tval u * (u 0 + s * u 1) = r u := div_mul_cancel₀ (r u) hd_u
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0, hdir1]
    have hexp : u 0 * (p0 0 + tval u * 1) + u 1 * (p0 1 + tval u * s) =
        u 0 * p0 0 + u 1 * p0 1 + tval u * (u 0 + s * u 1) := by ring
    rw [hexp, ht_mul]
    dsimp [r]
    ring
  have hle : rootsF.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_le P p0 dir).trans hd
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R8.H2 := by
  intro h1 h2 ε hε
  obtain ⟨δ, hδ_pos, hcore⟩ := h1 ε hε
  let δ' : ℝ := min δ (1 / 4)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hδ'_le : δ' ≤ 1 / 4 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  obtain ⟨N0, hsparse⟩ := h2 δ' hδ'_pos hδ'_le
  refine ⟨max 1 N0, fun Sstar U hN h0not hfive hU4 => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨A, B, U', hAS, hBS, hAB, hU'U, hU'card, hU'22, hmindeg⟩ :=
    hcore Sstar U hU4 hgt
  have hN1 : 1 ≤ Sstar.card := (le_max_left 1 N0).trans hN
  have hN0 : N0 ≤ Sstar.card := (le_max_right 1 N0).trans hN
  have hScard_pos : (0 : ℝ) < (Sstar.card : ℝ) := by exact_mod_cast hN1
  have hU'_pos : (0 : ℝ) < (U'.card : ℝ) :=
    (mul_pos hδ_pos (sq_pos_of_pos hScard_pos)).trans_le hU'card
  have hU'_nonempty : U'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hU'_pos)
  obtain ⟨u0, hu0⟩ := hU'_nonempty
  have hA_nonempty : A.Nonempty := by
    apply Finset.Nonempty.mono
      (Finset.filter_subset (fun q => q 0 ^ 2 + q 1 ^ 2 = u0 0 * q 0 + u0 1 * q 1) A)
    exact Finset.card_pos.mp (by rw [(hU'22 u0 hu0).1]; decide)
  have hB_nonempty : B.Nonempty := by
    apply Finset.Nonempty.mono
      (Finset.filter_subset (fun q => q 0 ^ 2 + q 1 ^ 2 = u0 0 * q 0 + u0 1 * q 1) B)
    exact Finset.card_pos.mp (by rw [(hU'22 u0 hu0).2]; decide)
  have hA0 : (0 : ℝ²) ∉ A := fun h => h0not (hAS h)
  have hB0 : (0 : ℝ²) ∉ B := fun h => h0not (hBS h)
  obtain ⟨a0, ha0⟩ := hA_nonempty
  obtain ⟨b0, hb0⟩ := hB_nonempty
  have hB_lb : 2 * δ' * (Sstar.card : ℝ) ≤ (B.card : ℝ) := by
    have hdeg_a0 := hmindeg a0 (Finset.mem_union_left _ ha0)
    have hstar : 2 * (U'.filter (fun u => a0 0 ^ 2 + a0 1 ^ 2 = u 0 * a0 0 + u 1 * a0 1)).card ≤
        B.card :=
      star_opposite_chord_bound hA0 hB0 hAB (fun u hu => (hU'22 u hu).2) ha0
    have hstar_r : 2 * ((U'.filter (fun u =>
        a0 0 ^ 2 + a0 1 ^ 2 = u 0 * a0 0 + u 1 * a0 1)).card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast hstar
    have hmon : δ' * (Sstar.card : ℝ) ≤ δ * (Sstar.card : ℝ) :=
      mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)
    linarith
  have hA_lb : 2 * δ' * (Sstar.card : ℝ) ≤ (A.card : ℝ) := by
    have hdeg_b0 := hmindeg b0 (Finset.mem_union_right _ hb0)
    have hstar : 2 * (U'.filter (fun u => b0 0 ^ 2 + b0 1 ^ 2 = u 0 * b0 0 + u 1 * b0 1)).card ≤
        A.card :=
      star_opposite_chord_bound hB0 hA0 hAB.symm (fun u hu => (hU'22 u hu).1) hb0
    have hstar_r : 2 * ((U'.filter (fun u =>
        b0 0 ^ 2 + b0 1 ^ 2 = u 0 * b0 0 + u 1 * b0 1)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast hstar
    have hmon : δ' * (Sstar.card : ℝ) ≤ δ * (Sstar.card : ℝ) :=
      mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)
    linarith
  have hA_chord : 2 * U'.card ≤ A.card * (A.card - 1) :=
    chord_matching_bound hA0 (fun u hu => (hU'22 u hu).1)
  have hB_chord : 2 * U'.card ≤ B.card * (B.card - 1) :=
    chord_matching_bound hB0 (fun u hu => (hU'22 u hu).2)
  have hU'_info : ∀ u ∈ U', u ≠ 0 ∧
      (A.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2 ∧
      (B.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2 :=
    fun u hu => ⟨(hU4 u (hU'U hu)).1, hU'22 u hu⟩
  have hmindeg' : ∀ q ∈ A ∪ B,
      δ' * (Sstar.card : ℝ) ≤
        ((U'.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card : ℝ) := by
    intro q hq
    exact (mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)).trans (hmindeg q hq)
  have hcub : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
      (U'.filter (fun u =>
        ∀ q ∈ (A ∪ B).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1),
          MvPolynomial.eval (fun i => ((q 0 ^ 2 + q 1 ^ 2)⁻¹) * q i) P = 0)).card ≤ 3 :=
    fun P hP hd => inversive_cubic_exclusion hA0 hB0 hAB hU'_info hP hd
  have hlt := hsparse Sstar A B U' hN0 h0not hAS hBS hAB hA_lb hB_lb hA_chord hB_chord
    hfive hU'_info hmindeg' hcub
  have hge : δ' * (Sstar.card : ℝ) ^ 2 ≤ (U'.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hδ'_le_δ (sq_nonneg _)).trans hU'card
  linarith

end OMA.R_Erdos101_erdos_101_R8_H2_R4
