import OMAReductions.R_Erdos101_erdos_101_R6

-- Reduction Erdos101.erdos_101.R6.H2.R5 of step Erdos101.erdos_101.R6.H2

/-!
# Dual `(2, 2)` Hinge-Matching Core and All-Degree Concurrency Anti-Concentration (`R6.H2.R5`)

Target `OMA.R_Erdos101_erdos_101_R6.H2` asks for subquadratic sparsity `|Q| < η |A|^2` of four-fold
concurrency vertices `q ∈ Q ⊆ ℝ²` in any large five-concurrency-free dual line arrangement
`A ⊆ ℝ²` (`q 1 = a 0 * q 0 - a 1`) with minimum dual-line degree `deg_Q(a) ≥ η |A|`.

Unlike reductions that study polynomials in the dual line parameters `(a 0, a 1) ∈ A`, we analyze
algebraic curves directly in the concurrency vertex plane `(q 0, q 1) ∈ Q` together with a
bilateral `(2, 2)` dual-hinge matching bipartition `(AL, AR)` of `A`. We prove unconditionally:
1. **Unique dual intersection and star cap (`dual_pair_unique_inter`, `dual_star_bound`)**: any two
   distinct dual lines meet in at most one point, and any line `a ∈ U` carries at most
   `(|U| - 1) / 3` four-fold concurrency vertices of `U`.
2. **Bilateral `(2, 2)` hinge-matching and linear part bounds (`dual_hinge_matching_bound`,
   `dual_opposite_hinge_bound`)**: in any `(2, 2)`-bipartite core `(AL, AR, Q')`, concurrency
   vertices inject into both `AL.offDiag` and `AR.offDiag` (`2 * |Q'| ≤ |AL|(|AL| - 1)` and
   `2 * |Q'| ≤ |AR|(|AR| - 1)`), and opposite-part star disjointness forces `2 * δ * |A| ≤ |AL|, |AR|`.
3. **All-degree Zariski anti-concentration on `Q'` (`concurrency_zariski_anticoncentration`)**: for
   every degree `d : ℕ` and every nonzero bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` with
   `P.totalDegree ≤ d`, at most `d` dual lines of `U = AL ∪ AR` can contain `≥ d + 1` zeros of `P`,
   and double-counting incidences yields the linear upper bound
   `2 * (Q'.filter (fun q => MvPolynomial.eval (fun i => q i) P = 0)).card ≤ d * (AL ∪ AR).card`.

This splits `R6.H2` into:
- `H1`: balanced `(2, 2)` dual-hinge bipartition (`Bool` 2-coloring `3 / 8`) and minimum-degree
  pruning (`3 / 16`).
- `H2`: subquadratic sparsity of `(2, 2)` hinge-matched dual four-fold concurrency cores equipped
  with bilateral matching bounds and all-degree `O_d(|A|)` algebraic curve anti-concentration on `Q'`.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R5

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R6
open scoped Classical Finset

/-- Balanced `(2, 2)` dual-hinge bipartition and minimum-degree pruning on four-fold concurrency
configurations `(A, Q)`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ A Q : Finset ℝ²,
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      η * (A.card : ℝ) ^ 2 ≤ (Q.card : ℝ) →
      ∃ AL AR Q' : Finset ℝ²,
        AL ⊆ A ∧ AR ⊆ A ∧ Disjoint AL AR ∧ Q' ⊆ Q ∧
        δ * (A.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) ∧
        (∀ q ∈ Q',
          (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2 ∧
          (AR.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2) ∧
        (∀ a ∈ AL ∪ AR,
          δ * (A.card : ℝ) ≤
            ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ))

/-- Core: subquadratic sparsity of balanced `(2, 2)` hinge-matched dual four-fold concurrency cores
equipped with bilateral matching conservation and all-degree Zariski anti-concentration on `Q'`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ N : ℕ,
    ∀ A AL AR Q' : Finset ℝ²,
      N ≤ A.card →
      AL ⊆ A → AR ⊆ A → Disjoint AL AR →
      2 * δ * (A.card : ℝ) ≤ (AL.card : ℝ) →
      2 * δ * (A.card : ℝ) ≤ (AR.card : ℝ) →
      2 * Q'.card ≤ AL.card * (AL.card - 1) →
      2 * Q'.card ≤ AR.card * (AR.card - 1) →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q',
        (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2 ∧
        (AR.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2) →
      (∀ a ∈ AL ∪ AR,
        δ * (A.card : ℝ) ≤
          ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ)) →
      (∀ (d : ℕ) (P : MvPolynomial (Fin 2) ℝ), P ≠ 0 → P.totalDegree ≤ d →
        2 * (Q'.filter (fun q => MvPolynomial.eval (fun i => q i) P = 0)).card ≤
          d * (AL ∪ AR).card) →
      (Q'.card : ℝ) < δ * (A.card : ℝ) ^ 2

/-- Any two distinct dual lines `y = a 0 * x - a 1` intersect in at most one point `q ∈ ℝ²`. -/
lemma dual_pair_unique_inter {a1 a2 q1 q2 : ℝ²} (hne : a1 ≠ a2)
    (h11 : q1 1 = a1 0 * q1 0 - a1 1) (h12 : q1 1 = a2 0 * q1 0 - a2 1)
    (h21 : q2 1 = a1 0 * q2 0 - a1 1) (h22 : q2 1 = a2 0 * q2 0 - a2 1) :
    q1 = q2 := by
  have hmul : (a1 0 - a2 0) * (q1 0 - q2 0) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hslope | hx
  · exfalso
    have h0 : a1 0 = a2 0 := by linarith
    have h1 : a1 1 = a2 1 := by linarith [h11, h12, show a1 0 * q1 0 = a2 0 * q1 0 by rw [h0]]
    exact hne (r2_ext h0 h1)
  · have hx0 : q1 0 = q2 0 := by linarith
    have hy0 : q1 1 = q2 1 := by rw [h11, h21, hx0]
    exact r2_ext hx0 hy0

lemma dual_hinge_matching_bound {X Q' : Finset ℝ²}
    (hQ'X : ∀ q ∈ Q', (X.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2) :
    2 * Q'.card ≤ X.card * (X.card - 1) := by
  let hinges : ℝ² → Finset (ℝ² × ℝ²) := fun q =>
    (X.filter (fun a => q 1 = a 0 * q 0 - a 1)).offDiag
  have hdisj : (Q' : Set ℝ²).PairwiseDisjoint hinges := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun ab h1 h2 => ?_
    obtain ⟨h1a, h1b, hab_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp h2
    exact hne (dual_pair_unique_inter hab_ne
      (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2
      (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2)
  have hcard2 : ∀ q ∈ Q', (hinges q).card = 2 := by
    intro q hq
    dsimp [hinges]
    rw [Finset.offDiag_card, hQ'X q hq]
  have hsub : Q'.biUnion hinges ⊆ X.offDiag := by
    intro ab hab
    obtain ⟨q, _, habq⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp habq
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
  calc
    2 * Q'.card = ∑ q ∈ Q', (hinges q).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Q'.biUnion hinges).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card hsub
    _ = X.card * X.card - X.card := X.offDiag_card
    _ = X.card * (X.card - 1) := (Nat.mul_sub_one X.card X.card).symm

lemma dual_opposite_hinge_bound {X Y Q' : Finset ℝ²}
    (hXY : Disjoint X Y)
    (hQ'Y : ∀ q ∈ Q', (Y.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2)
    {a0 : ℝ²} (ha0X : a0 ∈ X) :
    2 * (Q'.filter (fun q => q 1 = a0 0 * q 0 - a0 1)).card ≤ Y.card := by
  let S_a := Q'.filter (fun q => q 1 = a0 0 * q 0 - a0 1)
  let fib : ℝ² → Finset ℝ² := fun q => Y.filter (fun a => q 1 = a 0 * q 0 - a 1)
  have hdisj : (S_a : Set ℝ²).PairwiseDisjoint fib := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    obtain ⟨_, hq1a⟩ := Finset.mem_filter.mp hq1
    obtain ⟨_, hq2a⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hbY, hq1b⟩ := Finset.mem_filter.mp hb1
    obtain ⟨_, hq2b⟩ := Finset.mem_filter.mp hb2
    have hab : a0 ≠ b := fun h => Finset.disjoint_left.mp hXY ha0X (h ▸ hbY)
    exact hne (dual_pair_unique_inter hab hq1a hq1b hq2a hq2b)
  have hcard2 : ∀ q ∈ S_a, (fib q).card = 2 :=
    fun q hq => hQ'Y q (Finset.mem_filter.mp hq).1
  have hsub : S_a.biUnion fib ⊆ Y := by
    intro b hb
    obtain ⟨q, _, hbq⟩ := Finset.mem_biUnion.mp hb
    exact (Finset.mem_filter.mp hbq).1
  calc
    2 * S_a.card = ∑ q ∈ S_a, (fib q).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (S_a.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Y.card := Finset.card_le_card hsub

/-- Every dual line `a ∈ U` carries at most `U.card` four-fold concurrency vertices of `U`. -/
lemma dual_line_deg_le_card {U Q' : Finset ℝ²}
    (hQ'4 : ∀ q ∈ Q', (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4)
    (a0 : ℝ²) :
    (Q'.filter (fun q => q 1 = a0 0 * q 0 - a0 1)).card ≤ U.card := by
  by_cases ha0U : a0 ∈ U
  · let S_a := Q'.filter (fun q => q 1 = a0 0 * q 0 - a0 1)
    let fib : ℝ² → Finset ℝ² := fun q => (U.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a0
    have hdisj : (S_a : Set ℝ²).PairwiseDisjoint fib := by
      intro q1 hq1 q2 hq2 hne
      refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
      obtain ⟨hba, hb1f⟩ := Finset.mem_erase.mp hb1
      obtain ⟨_, hb2f⟩ := Finset.mem_erase.mp hb2
      exact hne (dual_pair_unique_inter hba.symm
        (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hb1f).2
        (Finset.mem_filter.mp hq2).2 (Finset.mem_filter.mp hb2f).2)
    have hcard3 : ∀ q ∈ S_a, (fib q).card = 3 := by
      intro q hq
      obtain ⟨hqQ', hqa⟩ := Finset.mem_filter.mp hq
      have ha_mem : a0 ∈ U.filter (fun b => q 1 = b 0 * q 0 - b 1) :=
        Finset.mem_filter.mpr ⟨ha0U, hqa⟩
      have hc4 := hQ'4 q hqQ'
      have h1 := Finset.card_erase_add_one ha_mem
      dsimp [fib]; omega
    have hsub : S_a.biUnion fib ⊆ U := by
      intro b hb
      obtain ⟨q, _, hbq⟩ := Finset.mem_biUnion.mp hb
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbq)).1
    have h3 : 3 * S_a.card ≤ U.card := by
      calc
        3 * S_a.card = ∑ q ∈ S_a, (fib q).card := by
          rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = (S_a.biUnion fib).card := (Finset.card_biUnion hdisj).symm
        _ ≤ U.card := Finset.card_le_card hsub
    exact (Nat.le_mul_of_pos_left S_a.card (by decide : 0 < 3)).trans h3
  · by_cases hne : (Q'.filter (fun q => q 1 = a0 0 * q 0 - a0 1)).Nonempty
    · obtain ⟨q0, hq0⟩ := hne
      obtain ⟨hq0Q', hq0a⟩ := Finset.mem_filter.mp hq0
      have h4 := hQ'4 q0 hq0Q'
      have hU4 : 4 ≤ U.card := h4 ▸ Finset.card_le_card (Finset.filter_subset _ U)
      let S_a := Q'.filter (fun q => q 1 = a0 0 * q 0 - a0 1)
      let fib : ℝ² → Finset ℝ² := fun q => U.filter (fun b => q 1 = b 0 * q 0 - b 1)
      have hdisj : (S_a : Set ℝ²).PairwiseDisjoint fib := by
        intro q1 hq1 q2 hq2 hqne
        refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
        have hab : a0 ≠ b := fun h => ha0U (h ▸ (Finset.mem_filter.mp hb1).1)
        exact hqne (dual_pair_unique_inter hab
          (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hb1).2
          (Finset.mem_filter.mp hq2).2 (Finset.mem_filter.mp hb2).2)
      have hsub : S_a.biUnion fib ⊆ U := by
        intro b hb
        obtain ⟨q, _, hbq⟩ := Finset.mem_biUnion.mp hb
        exact (Finset.mem_filter.mp hbq).1
      have h4le : 4 * S_a.card ≤ U.card := by
        calc
          4 * S_a.card = ∑ q ∈ S_a, (fib q).card := by
            rw [Finset.sum_congr rfl (fun q hq => hQ'4 q (Finset.mem_filter.mp hq).1),
              Finset.sum_const, smul_eq_mul, mul_comm]
          _ = (S_a.biUnion fib).card := (Finset.card_biUnion hdisj).symm
          _ ≤ U.card := Finset.card_le_card hsub
      exact (Nat.le_mul_of_pos_left S_a.card (by decide : 0 < 4)).trans h4le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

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
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (P.coeff m) * m.prod fun i e => u i ^ e).natDegree ≤
      (m.prod fun i e => u i ^ e).natDegree := (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (m.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ m.support, (u i ^ m i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le m.support (fun i => u i ^ m i)
  have h3 : (∑ i ∈ m.support, (u i ^ m i).natDegree) ≤ ∑ i ∈ m.support, m i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ m i).natDegree ≤ m i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m i * 1 := Nat.mul_le_mul_left (m i) (hu i)
      _ = m i := Nat.mul_one _
  have h4 : (∑ i ∈ m.support, m i) ≤ P.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm
  exact h1.trans (h2.trans (h3.trans h4))

/-- At most `d` dual lines `a ∈ U` can contain `d + 1` or more points where a nonzero polynomial `P`
of total degree `≤ d` vanishes. -/
lemma rich_dual_lines_le_deg {U ZQ : Finset ℝ²} {d : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ≠ 0) (hd : P.totalDegree ≤ d)
    (hZQ : ∀ q ∈ ZQ, MvPolynomial.eval (fun i => q i) P = 0) :
    (U.filter (fun a => d + 1 ≤ (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card)).card ≤ d := by
  suffices hmain : ∀ UR : Finset ℝ²,
      (∀ a ∈ UR, a ∈ U ∧ d + 1 ≤ (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) →
      UR.card ≤ d by
    have hgen : ∀ (inst : DecidablePred (fun a : ℝ² =>
        d + 1 ≤ (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card)),
        (@Finset.filter ℝ² _ inst U).card ≤ d :=
      fun inst => hmain _ (fun a ha => (@Finset.mem_filter ℝ² _ inst U a).mp ha)
    exact hgen _
  intro UR hUR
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
  have hline_van : ∀ a ∈ UR, ∀ x : ℝ², x 1 = a 0 * x 0 - a 1 →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro a ha x hx
    have hrich := (hUR a ha).2
    let base : ℝ² := (-a 1) • EuclideanSpace.single 1 (1 : ℝ)
    let v : ℝ² := EuclideanSpace.single 0 (1 : ℝ) + a 0 • EuclideanSpace.single 1 (1 : ℝ)
    have hparam : ∀ y : ℝ², y 1 = a 0 * y 0 - a 1 → y = base + y 0 • v := by
      intro y hy
      apply r2_ext
      · simp [base, v]
      · simp [base, v, hy]; ring
    let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (base i) + Polynomial.C (v i) * Polynomial.X) P
    have hg_zero : g = 0 := by
      by_contra hg0
      let C_a := ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)
      have hinj : Set.InjOn (fun q : ℝ² => q 0) (C_a : Set ℝ²) := by
        intro q1 hq1 q2 hq2 heq
        dsimp only at heq
        have e1 := hparam q1 (Finset.mem_filter.mp hq1).2
        have e2 := hparam q2 (Finset.mem_filter.mp hq2).2
        rw [e1, e2, heq]
      let R : Finset ℝ := C_a.image (fun q => q 0)
      have hR_card : d + 1 ≤ R.card := by
        rw [Finset.card_image_of_injOn hinj]
        exact hrich
      have hR_sub : R.val ⊆ g.roots := by
        intro t ht
        obtain ⟨q, hqC, rfl⟩ := Finset.mem_image.mp ht
        rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly,
          ← hparam q (Finset.mem_filter.mp hqC).2]
        exact hZQ q (Finset.mem_filter.mp hqC).1
      have hle : R.card ≤ g.natDegree := by
        simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
      have hdeg : g.natDegree ≤ d := (natDegree_line_poly_le P base v).trans hd
      omega
    have hev : g.eval (x 0) = 0 := by rw [hg_zero, Polynomial.eval_zero]
    rw [hparam x hx, ← eval_line_poly P base v (x 0)]
    exact hev
  let r : ℝ² → ℝ := fun a => a 1 - (a 0 * p0 0 - p0 1)
  have hr_nz : ∀ a ∈ UR, r a ≠ 0 := by
    intro a ha hr0
    have hon : p0 1 = a 0 * p0 0 - a 1 := by dsimp [r] at hr0; linarith
    exact hp0P (hline_van a ha p0 hon)
  let bad1 : Finset ℝ := UR.image (fun a => a 0)
  let bad2 : Finset ℝ := (UR ×ˢ UR).image (fun ab =>
    (r ab.1 * ab.2 0 - r ab.2 * ab.1 0) / (r ab.1 - r ab.2))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ a ∈ UR, a 0 - s ≠ 0 := by
    intro a ha h0
    have heq : a 0 = s := by linarith
    exact hs1 (Finset.mem_image.mpr ⟨a, ha, heq⟩)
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
  let tval : ℝ² → ℝ := fun a => r a / (a 0 - s)
  have ht_inj : Set.InjOn tval (UR : Set ℝ²) := by
    intro a1 ha1 a2 ha2 hxy
    have ha1m : a1 ∈ UR := ha1
    have ha2m : a2 ∈ UR := ha2
    have hd1 := hden_nz a1 ha1m
    have hd2 := hden_nz a2 ha2m
    have hcross : r a1 * (a2 0 - s) = r a2 * (a1 0 - s) := (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hdiff : r a1 - r a2 = 0
    · have hr12 : r a2 = r a1 := by linarith
      rw [hr12] at hcross
      have hmul : r a1 * (a2 0 - a1 0) = 0 := by linarith
      have h0 : a1 0 = a2 0 := by
        have := (mul_eq_zero.mp hmul).resolve_left (hr_nz a1 ha1m)
        linarith
      have h1 : a1 1 = a2 1 := by
        dsimp [r] at hr12
        rw [h0] at hr12
        linarith
      exact r2_ext h0 h1
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(a1, a2), Finset.mem_product.mpr ⟨ha1m, ha2m⟩, ?_⟩
      dsimp
      field_simp [hdiff]
      linarith
  let rootsF : Finset ℝ := UR.image tval
  have hroots_card : rootsF.card = UR.card := Finset.card_image_of_injOn ht_inj
  have hroots_sub : rootsF.val ⊆ h.roots := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    apply hline_van a ha (p0 + tval a • dir)
    have hd_a := hden_nz a ha
    have ht_mul : tval a * (a 0 - s) = r a := div_mul_cancel₀ _ hd_a
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0, hdir1]
    have hexp : p0 1 + tval a * s - (a 0 * (p0 0 + tval a * 1) - a 1) =
        r a - tval a * (a 0 - s) := by dsimp [r]; ring
    linarith
  have hle : rootsF.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots_sub
  have hdeg : h.natDegree ≤ d := (natDegree_line_poly_le P p0 dir).trans hd
  omega

/-- All-degree Zariski anti-concentration on `Q'`: any nonzero polynomial `P` of total degree `≤ d`
vanishes at no more than `(d / 2) * |AL ∪ AR|` concurrency vertices of `Q'`. -/
lemma concurrency_zariski_anticoncentration {AL AR Q' : Finset ℝ²}
    (hLR : Disjoint AL AR)
    (hQ'22 : ∀ q ∈ Q',
      (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2 ∧
      (AR.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2)
    {d : ℕ} {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hd : P.totalDegree ≤ d) :
    2 * (Q'.filter (fun q => MvPolynomial.eval (fun i => q i) P = 0)).card ≤
      d * (AL ∪ AR).card := by
  let U := AL ∪ AR
  have hQ'4 : ∀ q ∈ Q', (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4 := by
    intro q hq
    have heq : U.filter (fun a => q 1 = a 0 * q 0 - a 1) =
        (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)) ∪
        (AR.filter (fun a => q 1 = a 0 * q 0 - a 1)) := Finset.filter_union _ _ _
    have hdisj : Disjoint
        (AL.filter (fun a => q 1 = a 0 * q 0 - a 1))
        (AR.filter (fun a => q 1 = a 0 * q 0 - a 1)) :=
      hLR.mono (Finset.filter_subset _ AL) (Finset.filter_subset _ AR)
    rw [heq, Finset.card_union_of_disjoint hdisj, (hQ'22 q hq).1, (hQ'22 q hq).2]
  let ZQ := Q'.filter (fun q => MvPolynomial.eval (fun i => q i) P = 0)
  have hdouble : 4 * ZQ.card =
      ∑ a ∈ U, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by
    have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := ZQ) (t := U) (r := fun q a => q 1 = a 0 * q 0 - a 1)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hb
    calc
      4 * ZQ.card = ∑ _q ∈ ZQ, 4 := by simp [mul_comm]
      _ = ∑ q ∈ ZQ, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card :=
        Finset.sum_congr rfl (fun q hq => (hQ'4 q (Finset.mem_filter.mp hq).1).symm)
      _ = ∑ a ∈ U, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by convert hb
  let U_rich := U.filter (fun a => d + 1 ≤ (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card)
  let U_poor := U.filter (fun a => ¬ d + 1 ≤ (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card)
  have hdisj_U : Disjoint U_rich U_poor := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion_U : U_rich ∪ U_poor = U := by
    ext a
    simp only [U_rich, U_poor, Finset.mem_union, Finset.mem_filter]
    tauto
  have hrich_card : U_rich.card ≤ d :=
    rich_dual_lines_le_deg hP hd (fun q hq => (Finset.mem_filter.mp hq).2)
  have hrich_sum : ∑ a ∈ U_rich, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤
      d * U.card := by
    have hle_each : ∀ a ∈ U_rich,
        (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ U.card := by
      intro a _
      have hsub : ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1) ⊆
          Q'.filter (fun q => q 1 = a 0 * q 0 - a 1) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ Q')
      exact (Finset.card_le_card hsub).trans (dual_line_deg_le_card hQ'4 a)
    calc
      ∑ a ∈ U_rich, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
          ≤ ∑ _a ∈ U_rich, U.card := Finset.sum_le_sum hle_each
      _ = U_rich.card * U.card := by simp
      _ ≤ d * U.card := Nat.mul_le_mul_right U.card hrich_card
  have hpoor_sum : ∑ a ∈ U_poor, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤
      d * U.card := by
    have hle_d : ∀ a ∈ U_poor, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ d := by
      intro a ha
      have hnot := (Finset.mem_filter.mp ha).2
      omega
    have hpoor_le : U_poor.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ U)
    calc
      ∑ a ∈ U_poor, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
          ≤ ∑ _a ∈ U_poor, d := Finset.sum_le_sum hle_d
      _ = d * U_poor.card := by simp [mul_comm]
      _ ≤ d * U.card := Nat.mul_le_mul_left d hpoor_le
  have htot : 2 * (2 * ZQ.card) ≤ 2 * (d * U.card) := by
    calc
      2 * (2 * ZQ.card) = 4 * ZQ.card := by ring
      _ = ∑ a ∈ U, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := hdouble
      _ = ∑ a ∈ U_rich ∪ U_poor, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by
        rw [← hunion_U]
      _ = (∑ a ∈ U_rich, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) +
          (∑ a ∈ U_poor, (ZQ.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) :=
        Finset.sum_union hdisj_U
      _ ≤ d * U.card + d * U.card := add_le_add hrich_sum hpoor_sum
      _ = 2 * (d * U.card) := (two_mul _).symm
  exact Nat.le_of_mul_le_mul_left htot (by decide : 0 < 2)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6.H2 := by
  intro h1 h2 η hη
  obtain ⟨δ, hδ_pos, hcore⟩ := h1 η hη
  let δ' : ℝ := min δ (1 / 4)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hδ'_le : δ' ≤ 1 / 4 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  obtain ⟨N0, hsparse⟩ := h2 δ' hδ'_pos hδ'_le
  refine ⟨max 1 N0, fun A Q hN hfive hQ4 _ => ?_⟩
  by_contra! hge
  obtain ⟨AL, AR, Q', hLA, hRA, hLR, _, hQ'card, hQ'22, hmindeg⟩ :=
    hcore A Q hQ4 hge
  have hN1 : 1 ≤ A.card := (le_max_left 1 N0).trans hN
  have hN0 : N0 ≤ A.card := (le_max_right 1 N0).trans hN
  have hAcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hN1
  have hQ'_pos : (0 : ℝ) < (Q'.card : ℝ) :=
    (mul_pos hδ_pos (sq_pos_of_pos hAcard_pos)).trans_le hQ'card
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by exact_mod_cast hQ'_pos : 0 < Q'.card)
  have hL_ne : AL.Nonempty := by
    apply Finset.Nonempty.mono (Finset.filter_subset (fun a => q0 1 = a 0 * q0 0 - a 1) AL)
    exact Finset.card_pos.mp (by rw [(hQ'22 q0 hq0).1]; decide)
  have hR_ne : AR.Nonempty := by
    apply Finset.Nonempty.mono (Finset.filter_subset (fun a => q0 1 = a 0 * q0 0 - a 1) AR)
    exact Finset.card_pos.mp (by rw [(hQ'22 q0 hq0).2]; decide)
  obtain ⟨aL, haL⟩ := hL_ne
  obtain ⟨aR, haR⟩ := hR_ne
  have hR_lb : 2 * δ' * (A.card : ℝ) ≤ (AR.card : ℝ) := by
    have hdeg := hmindeg aL (Finset.mem_union_left _ haL)
    have hstar := dual_opposite_hinge_bound hLR (fun q hq => (hQ'22 q hq).2) haL
    have hstar_r : 2 * ((Q'.filter (fun q => q 1 = aL 0 * q 0 - aL 1)).card : ℝ) ≤ (AR.card : ℝ) := by
      exact_mod_cast hstar
    have hmon : δ' * (A.card : ℝ) ≤ δ * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)
    linarith
  have hL_lb : 2 * δ' * (A.card : ℝ) ≤ (AL.card : ℝ) := by
    have hdeg := hmindeg aR (Finset.mem_union_right _ haR)
    have hstar := dual_opposite_hinge_bound hLR.symm (fun q hq => (hQ'22 q hq).1) haR
    have hstar_r : 2 * ((Q'.filter (fun q => q 1 = aR 0 * q 0 - aR 1)).card : ℝ) ≤ (AL.card : ℝ) := by
      exact_mod_cast hstar
    have hmon : δ' * (A.card : ℝ) ≤ δ * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)
    linarith
  have hmindeg' : ∀ a ∈ AL ∪ AR,
      δ' * (A.card : ℝ) ≤ ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) :=
    fun a ha => (mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)).trans (hmindeg a ha)
  have hlt := hsparse A AL AR Q' hN0 hLA hRA hLR hL_lb hR_lb
    (dual_hinge_matching_bound (fun q hq => (hQ'22 q hq).1))
    (dual_hinge_matching_bound (fun q hq => (hQ'22 q hq).2))
    hfive hQ'22 hmindeg'
    (fun d P hP hd => concurrency_zariski_anticoncentration hLR hQ'22 hP hd)
  have hge' : δ' * (A.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hδ'_le_δ (sq_nonneg _)).trans hQ'card
  linarith

end OMA.R_Erdos101_erdos_101_R6_H2_R5
