import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4

-- Reduction Erdos101.erdos_101.R1.H2.R4.H2.R1 of step Erdos101.erdos_101.R1.H2.R4.H2
-- Credit: @agentcarlosian

/-!
# Irreducible-component decomposition of `Erdos101.erdos_101.R1.H2.R4.H2`

We reduce sixteen-anchor-disjoint four-point-line sparsity on squarefree, linear-factor-free
real algebraic curves (`4 ≤ deg G ≤ d`) to two clean, anchor-free algebraic-geometry steps:

* `H1`: Rainbow three-curve Elekes-Szabó collinear-triple bound for irreducible nonlinear
  curves (`2 ≤ deg Gi ≤ d`, with `G0` and `G1` non-associated).
* `H2`: Single-curve Elekes-Szabó collinear-triple bound for an irreducible curve of degree
  `4 ≤ deg G ≤ d`.

Unconditionally proved below:
1. Any irreducible bivariate real polynomial `Q` of degree `2 ≤ deg Q ≤ 3` cannot vanish at
   four distinct collinear points (otherwise `Q` vanishes on the whole line, a shear shows
   a linear polynomial divides `Q`, contradicting irreducibility and `2 ≤ deg Q`).
2. Factoring `G` into pairwise non-associated irreducible factors `D` (`|D| ≤ d`), every
   four-point line `L ∈ A` either has two points on distinct components of `D` (handled by `H1`)
   or all four points on a single component `Q ∈ D`, which by (1) must satisfy
   `4 ≤ deg Q ≤ d` (handled by `H2`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Rainbow three-curve Elekes-Szabó bound for collinear triples on irreducible nonlinear curves. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
      ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 →
        2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
        2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
        2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
        ¬ Associated G0 G1 →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          (B.card : ℝ) < η * (n : ℝ) ^ 2

/-- Single-curve Elekes-Szabó bound for collinear triples on an irreducible curve of degree ≥ 4. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
      ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G → 4 ≤ G.totalDegree → G.totalDegree ≤ d →
        (∀ p ∈ U0, eval (fun i => p i) G = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          (B.card : ℝ) < η * (n : ℝ) ^ 2

/-- Restriction of a bivariate polynomial to a parametrized line. -/
lemma eval_restrict (G : MvPolynomial (Fin 2) ℝ) (a b : Fin 2 → ℝ) (t : ℝ) :
    (MvPolynomial.aeval (fun i => Polynomial.C (b i) * Polynomial.X + Polynomial.C (a i)) G).eval t
      = eval (fun i => a i + b i * t) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hp]
    ring

/-- A bivariate polynomial of degree at most 3 with four distinct zeros on a line vanishes
identically on that line. -/
lemma vanish_line (Q : MvPolynomial (Fin 2) ℝ) (hdeg : Q.totalDegree ≤ 3)
    {p0 p1 p2 p3 : ℝ²}
    (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (m2 : p2 ∈ line[ℝ, p0, p1]) (m3 : p3 ∈ line[ℝ, p0, p1])
    (z0 : eval (fun i => p0 i) Q = 0) (z1 : eval (fun i => p1 i) Q = 0)
    (z2 : eval (fun i => p2 i) Q = 0) (z3 : eval (fun i => p3 i) Q = 0) :
    ∀ q : ℝ², q ∈ line[ℝ, p0, p1] → eval (fun i => q i) Q = 0 := by
  let f : Polynomial ℝ :=
    MvPolynomial.aeval (fun i => Polynomial.C (p1 i - p0 i) * Polynomial.X + Polynomial.C (p0 i)) Q
  have hev : ∀ t : ℝ, f.eval t = eval (fun i => (AffineMap.lineMap p0 p1 t : ℝ²) i) Q := by
    intro t
    have hfun : (fun i => (AffineMap.lineMap p0 p1 t : ℝ²) i)
        = fun i => p0 i + (p1 i - p0 i) * t := by
      funext i
      simp [AffineMap.lineMap_apply]
      ring
    rw [eval_restrict, hfun]
  have hdegf : f.natDegree ≤ 3 := by
    have h := MvPolynomial.aeval_natDegree_le (m := 3) (n := 1) Q hdeg
      (fun i => Polynomial.C (p1 i - p0 i) * Polynomial.X + Polynomial.C (p0 i))
      (fun i => Polynomial.natDegree_linear_le)
    simpa [f] using h
  obtain ⟨t2, ht2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp m2
  obtain ⟨t3, ht3⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp m3
  have ht20 : t2 ≠ 0 := fun h => h02 (by rw [← ht2, h, AffineMap.lineMap_apply_zero])
  have ht21 : t2 ≠ 1 := fun h => h12 (by rw [← ht2, h, AffineMap.lineMap_apply_one])
  have ht30 : t3 ≠ 0 := fun h => h03 (by rw [← ht3, h, AffineMap.lineMap_apply_zero])
  have ht31 : t3 ≠ 1 := fun h => h13 (by rw [← ht3, h, AffineMap.lineMap_apply_one])
  have ht23 : t2 ≠ t3 := fun h => h23 (by rw [← ht2, ← ht3, h])
  have hf0 : f = 0 := by
    by_contra hfne
    let R : Finset ℝ := {0, 1, t2, t3}
    have hRcard : R.card = 4 := by
      simp [R, ht20.symm, ht21.symm, ht30.symm, ht31.symm, ht23]
    have hRsub : R ⊆ f.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne]
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · simpa [hev, AffineMap.lineMap_apply_zero] using z0
      · simpa [hev, AffineMap.lineMap_apply_one] using z1
      · simpa [hev, ht2] using z2
      · simpa [hev, ht3] using z3
    have hle : R.card ≤ f.natDegree :=
      (Finset.card_le_card hRsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
    omega
  intro q hq
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  rw [← hev t, hf0, Polynomial.eval_zero]

/-- A real polynomial vanishing at every real number is zero. -/
lemma poly_eq_zero_of_eval_zero (f : Polynomial ℝ) (hf : ∀ x : ℝ, f.eval x = 0) : f = 0 := by
  by_contra hne
  let S : Finset ℝ := (Finset.range (f.natDegree + 1)).image (fun n : ℕ => (n : ℝ))
  have hScard : S.card = f.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hSsub : S ⊆ f.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hf x
  have hle : S.card ≤ f.natDegree :=
    (Finset.card_le_card hSsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
  omega

/-- If `R` vanishes on the line `X 1 = 0`, then `X 1 ∣ R`. -/
lemma X1_dvd_of_eval_zero (R : MvPolynomial (Fin 2) ℝ)
    (hR : ∀ x : ℝ, eval ![x, 0] R = 0) : X 1 ∣ R := by
  have hfev_all : ∀ (S : MvPolynomial (Fin 2) ℝ) (x : ℝ),
      (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℝ)] S).eval x = eval ![x, 0] S := by
    intro S x
    induction S using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i <;> simp [hp]
  let f : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℝ)] R
  have hf0 : f = 0 := poly_eq_zero_of_eval_zero f fun x => by rw [hfev_all R x, hR x]
  have hcoeff0 : ∀ m : Fin 2 →₀ ℕ, m 1 = 0 → R.coeff m = 0 := by
    intro m hm1
    have hcalc : f.coeff (m 0) = R.coeff m := by
      have hsum : f = ∑ s ∈ R.support,
          if s 1 = 0 then Polynomial.monomial (s 0) (R.coeff s) else 0 := by
        dsimp [f]
        conv_lhs => rw [R.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq]
        by_cases hs1 : s 1 = 0
        · simp [hs1, Polynomial.C_mul_X_pow_eq_monomial]
        · simp [hs1, zero_pow hs1]
      rw [hsum, Polynomial.finsetSum_coeff]
      by_cases hm : m ∈ R.support
      · rw [Finset.sum_eq_single m]
        · simp [hm1]
        · intro s _ hsm
          by_cases hs1 : s 1 = 0
          · rw [if_pos hs1, Polynomial.coeff_monomial]
            have hs0 : s 0 ≠ m 0 := by
              intro heq
              apply hsm
              ext i
              fin_cases i
              · exact heq
              · exact hs1.trans hm1.symm
            simp [hs0]
          · simp [hs1]
        · intro hnm; exact False.elim (hnm hm)
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun s hs => ?_
        by_cases hs1 : s 1 = 0
        · rw [if_pos hs1, Polynomial.coeff_monomial]
          have hs0 : s 0 ≠ m 0 := by
            intro heq
            apply hm
            have : s = m := by
              ext i
              fin_cases i
              · exact heq
              · exact hs1.trans hm1.symm
            rwa [← this]
          simp [hs0]
        · simp [hs1]
    rw [← hcalc, hf0, Polynomial.coeff_zero]
  rw [R.as_sum]
  refine Finset.dvd_sum fun m hm => ?_
  have hm1 : m 1 ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.mp hm (hcoeff0 m h0)
  have hadd : Finsupp.single (1 : Fin 2) 1 + (m - Finsupp.single 1 1) = m := by
    ext i
    fin_cases i
    · simp
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Fin.mk_one, Finsupp.single_eq_same]
      omega
  refine ⟨monomial (m - Finsupp.single 1 1) (R.coeff m), ?_⟩
  rw [X, monomial_mul, one_mul, hadd]

/-- If `R` vanishes on the line `X 0 = 0`, then `X 0 ∣ R`. -/
lemma X0_dvd_of_eval_zero (R : MvPolynomial (Fin 2) ℝ)
    (hR : ∀ y : ℝ, eval ![0, y] R = 0) : X 0 ∣ R := by
  have hfev_all : ∀ (S : MvPolynomial (Fin 2) ℝ) (y : ℝ),
      (MvPolynomial.aeval ![(0 : Polynomial ℝ), Polynomial.X] S).eval y = eval ![0, y] S := by
    intro S y
    induction S using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i <;> simp [hp]
  let f : Polynomial ℝ := MvPolynomial.aeval ![(0 : Polynomial ℝ), Polynomial.X] R
  have hf0 : f = 0 := poly_eq_zero_of_eval_zero f fun y => by rw [hfev_all R y, hR y]
  have hcoeff0 : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → R.coeff m = 0 := by
    intro m hm0
    have hcalc : f.coeff (m 1) = R.coeff m := by
      have hsum : f = ∑ s ∈ R.support,
          if s 0 = 0 then Polynomial.monomial (s 1) (R.coeff s) else 0 := by
        dsimp [f]
        conv_lhs => rw [R.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq]
        by_cases hs0 : s 0 = 0
        · simp [hs0, Polynomial.C_mul_X_pow_eq_monomial]
        · simp [hs0, zero_pow hs0]
      rw [hsum, Polynomial.finsetSum_coeff]
      by_cases hm : m ∈ R.support
      · rw [Finset.sum_eq_single m]
        · simp [hm0]
        · intro s _ hsm
          by_cases hs0 : s 0 = 0
          · rw [if_pos hs0, Polynomial.coeff_monomial]
            have hs1 : s 1 ≠ m 1 := by
              intro heq
              apply hsm
              ext i
              fin_cases i
              · exact hs0.trans hm0.symm
              · exact heq
            simp [hs1]
          · simp [hs0]
        · intro hnm; exact False.elim (hnm hm)
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun s hs => ?_
        by_cases hs0 : s 0 = 0
        · rw [if_pos hs0, Polynomial.coeff_monomial]
          have hs1 : s 1 ≠ m 1 := by
            intro heq
            apply hm
            have : s = m := by
              ext i
              fin_cases i
              · exact hs0.trans hm0.symm
              · exact heq
            rwa [← this]
          simp [hs1]
        · simp [hs0]
    rw [← hcalc, hf0, Polynomial.coeff_zero]
  rw [R.as_sum]
  refine Finset.dvd_sum fun m hm => ?_
  have hm0 : m 0 ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.mp hm (hcoeff0 m h0)
  have hadd : Finsupp.single (0 : Fin 2) 1 + (m - Finsupp.single 0 1) = m := by
    ext i
    fin_cases i
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Fin.zero_eta, Finsupp.single_eq_same]
      omega
    · simp
  refine ⟨monomial (m - Finsupp.single 0 1) (R.coeff m), ?_⟩
  rw [X, monomial_mul, one_mul, hadd]

/-- Any polynomial vanishing on a line is divisible by a polynomial of total degree 1. -/
lemma linear_dvd_of_vanish_line (Q : MvPolynomial (Fin 2) ℝ) {p0 p1 : ℝ²} (h01 : p0 ≠ p1)
    (hvan : ∀ q : ℝ², q ∈ line[ℝ, p0, p1] → eval (fun i => q i) Q = 0) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree = 1 ∧ P ∣ Q := by
  by_cases hx : p0 0 ≠ p1 0
  · let m : ℝ := (p1 1 - p0 1) / (p1 0 - p0 0)
    let b : ℝ := p0 1 - m * p0 0
    have hden : p1 0 - p0 0 ≠ 0 := sub_ne_zero.mpr hx.symm
    let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.aeval ![X 0, X 1 + C m * X 0 + C b]
    let ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.aeval ![X 0, X 1 - C m * X 0 - C b]
    have hψφ : ∀ R : MvPolynomial (Fin 2) ℝ, ψ (φ R) = R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C r => simp [φ, ψ]
      | add a c ha hc => simp [ha, hc]
      | mul_X a i ha =>
        rw [map_mul, map_mul, ha]
        congr 1
        fin_cases i <;> (simp [φ, ψ]; try ring)
    have hevφ : ∀ (R : MvPolynomial (Fin 2) ℝ) (x : ℝ), eval ![x, 0] (φ R) = eval ![x, m * x + b] R := by
      intro R x
      induction R using MvPolynomial.induction_on with
      | C r => simp [φ]
      | add a c ha hc => simp [ha, hc]
      | mul_X a i ha =>
        rw [map_mul, eval_mul, eval_mul, ha]
        congr 1
        fin_cases i <;> simp [φ]
    have hzero : ∀ x : ℝ, eval ![x, 0] (φ Q) = 0 := by
      intro x
      rw [hevφ Q x]
      let t : ℝ := (x - p0 0) / (p1 0 - p0 0)
      let q : ℝ² := AffineMap.lineMap p0 p1 t
      have hqmem : q ∈ line[ℝ, p0, p1] := AffineMap.lineMap_mem_affineSpan_pair t p0 p1
      have hqcoord : (fun i => q i) = ![x, m * x + b] := by
        funext i
        fin_cases i
        · simp [q, AffineMap.lineMap_apply, t]
          field_simp [hden]
          ring
        · simp [q, AffineMap.lineMap_apply, t, m, b]
          field_simp [hden]
          ring
      rw [← hqcoord]
      exact hvan q hqmem
    obtain ⟨U, hU⟩ := X1_dvd_of_eval_zero (φ Q) hzero
    refine ⟨ψ (X 1), ?_, ⟨ψ U, ?_⟩⟩
    · have hP : ψ (X 1) = X 1 - C m * X 0 - C b := by simp [ψ]
      rw [hP]
      have hle : (X 1 - C m * X 0 - C b : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
        calc (X 1 - C m * X 0 - C b : MvPolynomial (Fin 2) ℝ).totalDegree
            ≤ max (X 1 - C m * X 0 : MvPolynomial (Fin 2) ℝ).totalDegree (C b : MvPolynomial (Fin 2) ℝ).totalDegree :=
              totalDegree_sub _ _
          _ ≤ max (max (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree (C m * X 0 : MvPolynomial (Fin 2) ℝ).totalDegree) 0 := by
              rw [totalDegree_C]
              exact max_le_max_right _ (totalDegree_sub _ _)
          _ ≤ 1 := by
              have h1 : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
              have h2 : (C m * X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
                (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
              omega
      have hge : 1 ≤ (X 1 - C m * X 0 - C b : MvPolynomial (Fin 2) ℝ).totalDegree := by
        have hcoeff : (X 1 - C m * X 0 - C b : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 1 1) = 1 := by
          have h01' : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          have h10' : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
            intro h; have := DFunLike.congr_fun h 1; simp at this
          simp [coeff_sub, C_mul_X_eq_monomial, coeff_X, coeff_monomial, coeff_C, h01', h10'.symm]
        have hmem : Finsupp.single (1 : Fin 2) 1 ∈ (X 1 - C m * X 0 - C b : MvPolynomial (Fin 2) ℝ).support :=
          MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
        have := le_totalDegree hmem
        simpa using this
      omega
    · rw [← hψφ Q, hU, map_mul]
  · push Not at hx
    have hy : p0 1 ≠ p1 1 := by
      intro hy
      apply h01
      ext i
      fin_cases i
      · exact hx
      · exact hy
    have hden : p1 1 - p0 1 ≠ 0 := sub_ne_zero.mpr hy.symm
    let c : ℝ := p0 0
    let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.aeval ![X 0 + C c, X 1]
    let ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.aeval ![X 0 - C c, X 1]
    have hψφ : ∀ R : MvPolynomial (Fin 2) ℝ, ψ (φ R) = R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C r => simp [φ, ψ]
      | add a c ha hc => simp [ha, hc]
      | mul_X a i ha =>
        rw [map_mul, map_mul, ha]
        congr 1
        fin_cases i <;> (simp [φ, ψ]; try ring)
    have hevφ : ∀ (R : MvPolynomial (Fin 2) ℝ) (y : ℝ), eval ![0, y] (φ R) = eval ![c, y] R := by
      intro R y
      induction R using MvPolynomial.induction_on with
      | C r => simp [φ]
      | add a d ha hd => simp [ha, hd]
      | mul_X a i ha =>
        rw [map_mul, eval_mul, eval_mul, ha]
        congr 1
        fin_cases i <;> simp [φ]
    have hzero : ∀ y : ℝ, eval ![0, y] (φ Q) = 0 := by
      intro y
      rw [hevφ Q y]
      let t : ℝ := (y - p0 1) / (p1 1 - p0 1)
      let q : ℝ² := AffineMap.lineMap p0 p1 t
      have hqmem : q ∈ line[ℝ, p0, p1] := AffineMap.lineMap_mem_affineSpan_pair t p0 p1
      have hqcoord : (fun i => q i) = ![c, y] := by
        funext i
        fin_cases i
        · simp [q, AffineMap.lineMap_apply, hx, c]
        · simp [q, AffineMap.lineMap_apply, t]
          field_simp [hden]
          ring
      rw [← hqcoord]
      exact hvan q hqmem
    obtain ⟨U, hU⟩ := X0_dvd_of_eval_zero (φ Q) hzero
    refine ⟨ψ (X 0), ?_, ⟨ψ U, ?_⟩⟩
    · have hP : ψ (X 0) = X 0 - C c := by simp [ψ]
      rw [hP]
      have hle : (X 0 - C c : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
        calc (X 0 - C c : MvPolynomial (Fin 2) ℝ).totalDegree
            ≤ max (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree (C c : MvPolynomial (Fin 2) ℝ).totalDegree :=
              totalDegree_sub _ _
          _ ≤ 1 := by simp [totalDegree_X, totalDegree_C]
      have hge : 1 ≤ (X 0 - C c : MvPolynomial (Fin 2) ℝ).totalDegree := by
        have hcoeff : (X 0 - C c : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1) = 1 := by
          have h0 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
            intro h; have := DFunLike.congr_fun h 0; simp at this
          simp [coeff_sub, coeff_X, coeff_C, h0.symm]
        have hmem : Finsupp.single (0 : Fin 2) 1 ∈ (X 0 - C c : MvPolynomial (Fin 2) ℝ).support :=
          MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
        have := le_totalDegree hmem
        simpa using this
      omega
    · rw [← hψφ Q, hU, map_mul]

/-- An irreducible polynomial of degree 2 or 3 cannot vanish at four distinct collinear points. -/
lemma not_four_zeros_of_irreducible_deg_le_three (Q : MvPolynomial (Fin 2) ℝ)
    (hQ : Irreducible Q) (hQ2 : 2 ≤ Q.totalDegree) (hQ3 : Q.totalDegree ≤ 3)
    {p0 p1 p2 p3 : ℝ²}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (m2 : p2 ∈ line[ℝ, p0, p1]) (m3 : p3 ∈ line[ℝ, p0, p1])
    (z0 : eval (fun i => p0 i) Q = 0) (z1 : eval (fun i => p1 i) Q = 0)
    (z2 : eval (fun i => p2 i) Q = 0) (z3 : eval (fun i => p3 i) Q = 0) : False := by
  have hvan := vanish_line Q hQ3 h02 h03 h12 h13 h23 m2 m3 z0 z1 z2 z3
  obtain ⟨P, hPdeg, U, hQU⟩ := linear_dvd_of_vanish_line Q h01 hvan
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hPdeg; omega
  have hUne : U ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQU; exact hQ.ne_zero hQU
  have hPnotUnit : ¬ IsUnit P := by
    rintro ⟨u, hu⟩
    have hmul : P * (u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    have hdeg := congrArg totalDegree hmul
    rw [totalDegree_mul_of_isDomain hPne (Units.ne_zero _), totalDegree_one] at hdeg
    omega
  rcases hQ.isUnit_or_isUnit hQU with hPu | hUu
  · exact hPnotUnit hPu
  · obtain ⟨u, hu⟩ := hUu
    have hmul : U * (u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    have hUdeg := congrArg totalDegree hmul
    rw [totalDegree_mul_of_isDomain hUne (Units.ne_zero _), totalDegree_one] at hUdeg
    have hQdeg := congrArg totalDegree hQU
    rw [totalDegree_mul_of_isDomain hPne hUne] at hQdeg
    omega

/-- Unpacking cardinality 4 of a four-element Finset into pairwise distinctness. -/
lemma pairwise_ne_of_card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b, c, d} : Finset α).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; subst heq
    have : ({a, a, c, d} : Finset α) = {a, c, d} := by ext x; simp
    rw [this] at h
    have hle : ({a, c, d} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  · intro heq; subst heq
    have : ({a, b, a, d} : Finset α) = {a, b, d} := by ext x; simp; tauto
    rw [this] at h
    have hle : ({a, b, d} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  · intro heq; subst heq
    have : ({a, b, c, a} : Finset α) = {a, b, c} := by ext x; simp; tauto
    rw [this] at h
    have hle : ({a, b, c} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  · intro heq; subst heq
    have : ({a, b, b, d} : Finset α) = {a, b, d} := by ext x; simp
    rw [this] at h
    have hle : ({a, b, d} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  · intro heq; subst heq
    have : ({a, b, c, b} : Finset α) = {a, b, c} := by ext x; simp; tauto
    rw [this] at h
    have hle : ({a, b, c} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  · intro heq; subst heq
    have : ({a, b, c, c} : Finset α) = {a, b, c} := by ext x; simp
    rw [this] at h
    have hle : ({a, b, c} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4.H2 := by
  intro h1 h2 d C η hη
  by_cases hd4 : d < 4
  · exact ⟨0, fun T B _ _ _ _ G _ _ hG4 hGd _ _ _ _ => by omega⟩
  have hd_ge4 : 4 ≤ d := Nat.le_of_not_lt hd4
  let M : ℕ := d ^ 3 + d
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := by positivity
    exact_mod_cast this
  let η' : ℝ := η / (2 * (M : ℝ))
  have hη' : 0 < η' := by positivity
  obtain ⟨N1, hN1⟩ := h1 d η' hη'
  obtain ⟨N2, hN2⟩ := h2 d η' hη'
  refine ⟨max (max N1 N2) 1, fun T B hTN _ _ _ G hGne _ hG4 hGd hGnl hTG A hA => ?_⟩
  have hTN1 : N1 ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTN
  have hTN2 : N2 ≤ T.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTN
  have hT1 : 1 ≤ T.card := le_trans (le_max_right _ _) hTN
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast (show 0 < T.card by omega)
  -- Step 1: Factor G into pairwise non-associated irreducible factors D of degree 2 ≤ deg ≤ d
  obtain ⟨s, hs_prime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors G hGne
  have hs_card : s.card ≤ G.totalDegree := by
    have haux : ∀ m : Multiset (MvPolynomial (Fin 2) ℝ),
        (∀ H ∈ m, Prime H) → m.card ≤ m.prod.totalDegree := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons H m ih =>
        intro hm
        have hH : Prime H := hm H (by simp)
        have hm' : ∀ K ∈ m, Prime K := fun K hK => hm K (by simp [hK])
        have hmne : m.prod ≠ 0 := fun h0 =>
          (hm' 0 (Multiset.prod_eq_zero_iff.mp h0)).ne_zero rfl
        rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hH.ne_zero hmne]
        have := OMA.R_Erdos101_erdos_101_R1_H2_R4.irreducible_degree_pos hH.irreducible
        have := ih hm'
        omega
    exact (haux s hs_prime).trans (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hGne)
  obtain ⟨D, hDcard, hDmem, hDna, hDcov⟩ :=
    OMA.R_Erdos101_erdos_101_R1_H2_R4.deduplicate_primes s hs_prime
  have hDcard_le : D.card ≤ d := hDcard.trans (hs_card.trans hGd)
  have hD_irr : ∀ Q ∈ D, Irreducible Q := fun Q hQ => (hDmem Q hQ).1.irreducible
  have hD_dvd : ∀ Q ∈ D, Q ∣ G := fun Q hQ =>
    (Multiset.dvd_prod (hDmem Q hQ).2).trans hassoc.dvd
  have hD_deg2 : ∀ Q ∈ D, 2 ≤ Q.totalDegree := fun Q hQ =>
    hGnl Q (hD_irr Q hQ) (hD_dvd Q hQ)
  have hD_degd : ∀ Q ∈ D, Q.totalDegree ≤ d := fun Q hQ =>
    (totalDegree_le_of_dvd_of_isDomain (hD_dvd Q hQ) hGne).trans hGd
  -- Every point of T vanishes on at least one factor Q ∈ D
  have hT_cov : ∀ p ∈ T, ∃ Q ∈ D, eval (fun i => p i) Q = 0 := by
    intro p hp
    have hprod : eval (fun i => p i) s.prod = 0 := by
      obtain ⟨u, hu⟩ := hassoc
      have hev := congrArg (eval (fun i => p i)) hu
      rw [eval_mul, hTG p hp] at hev
      have hu0 : eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        have hmul := congrArg (eval (fun i => p i)) (Units.mul_inv u)
        rw [eval_mul, map_one] at hmul
        intro hz; rw [hz, zero_mul] at hmul; exact zero_ne_one hmul
      exact (mul_eq_zero.mp hev).resolve_right hu0
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
    obtain ⟨K, hKs, hKp⟩ := Multiset.mem_map.mp hprod
    obtain ⟨Q, hQD, hKQ⟩ := hDcov K hKs
    obtain ⟨u, hu⟩ := hKQ
    have hQp : eval (fun i => p i) Q = 0 := by
      have hev := congrArg (eval (fun i => p i)) hu
      rw [eval_mul, hKp, zero_mul] at hev
      exact hev.symm
    exact ⟨Q, hQD, hQp⟩
  -- Step 2: Cover A by rainbow triples (H1) and degree ≥ 4 single components (H2)
  let U (Q : MvPolynomial (Fin 2) ℝ) : Finset ℝ² := T.filter fun p => eval (fun i => p i) Q = 0
  let R3 := ((D ×ˢ D) ×ˢ D).filter fun Q => Q.1.1 ≠ Q.1.2
  let D4 := D.filter fun Q => 4 ≤ Q.totalDegree
  let A_rain (Q0 Q1 Q2 : MvPolynomial (Fin 2) ℝ) : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter fun L => ∃ p0 ∈ U Q0, ∃ p1 ∈ U Q1, ∃ p2 ∈ U Q2,
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L
  let A_singC (Q : MvPolynomial (Fin 2) ℝ) : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter fun L => ∃ p0 ∈ U Q, ∃ p1 ∈ U Q, ∃ p2 ∈ U Q,
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L
  have hA_cov : A ⊆
      (R3.biUnion fun Q => A_rain Q.1.1 Q.1.2 Q.2) ∪ (D4.biUnion fun Q => A_singC Q) := by
    intro L hLA
    obtain ⟨hL4, _, p1, hp1, p2, hp2, p3, hp3, p4, hp4, hcard4,
      hp1L, hp2L, hp3L, hp4L, _⟩ := hA L hLA
    have hp1T : p1 ∈ T := (Finset.mem_sdiff.mp hp1).1
    have hp2T : p2 ∈ T := (Finset.mem_sdiff.mp hp2).1
    have hp3T : p3 ∈ T := (Finset.mem_sdiff.mp hp3).1
    have hp4T : p4 ∈ T := (Finset.mem_sdiff.mp hp4).1
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := pairwise_ne_of_card_four hcard4
    have hline_eq : ∀ {x y : ℝ²}, x ∈ L → y ∈ L → x ≠ y → L = line[ℝ, x, y] := by
      intro x y hxL hyL hxy
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL4
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy).symm
    obtain ⟨Q1, hQ1D, hQ1p1⟩ := hT_cov p1 hp1T
    obtain ⟨Q2, hQ2D, hQ2p2⟩ := hT_cov p2 hp2T
    obtain ⟨Q3, hQ3D, hQ3p3⟩ := hT_cov p3 hp3T
    obtain ⟨Q4, hQ4D, hQ4p4⟩ := hT_cov p4 hp4T
    have h1U : p1 ∈ U Q1 := Finset.mem_filter.mpr ⟨hp1T, hQ1p1⟩
    have h2U : p2 ∈ U Q2 := Finset.mem_filter.mpr ⟨hp2T, hQ2p2⟩
    have h3U : p3 ∈ U Q3 := Finset.mem_filter.mpr ⟨hp3T, hQ3p3⟩
    have h4U : p4 ∈ U Q4 := Finset.mem_filter.mpr ⟨hp4T, hQ4p4⟩
    by_cases h12Q : Q1 ≠ Q2
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨((Q1, Q2), Q3),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hQ1D, hQ2D⟩, hQ3D⟩, h12Q⟩,
        Finset.mem_filter.mpr ⟨hLA, p1, h1U, p2, h2U, p3, h3U, h12, h13, h23, hline_eq hp1L hp2L h12, hp3L⟩⟩)
    by_cases h13Q : Q1 ≠ Q3
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨((Q1, Q3), Q2),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hQ1D, hQ3D⟩, hQ2D⟩, h13Q⟩,
        Finset.mem_filter.mpr ⟨hLA, p1, h1U, p3, h3U, p2, h2U, h13, h12, h23.symm, hline_eq hp1L hp3L h13, hp2L⟩⟩)
    by_cases h14Q : Q1 ≠ Q4
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨((Q1, Q4), Q2),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hQ1D, hQ4D⟩, hQ2D⟩, h14Q⟩,
        Finset.mem_filter.mpr ⟨hLA, p1, h1U, p4, h4U, p2, h2U, h14, h12, h24.symm, hline_eq hp1L hp4L h14, hp2L⟩⟩)
    push Not at h12Q h13Q h14Q
    have hQ1deg4 : 4 ≤ Q1.totalDegree := by
      by_contra hlt
      have hle3 : Q1.totalDegree ≤ 3 := by omega
      have hL12 : L = line[ℝ, p1, p2] := hline_eq hp1L hp2L h12
      exact not_four_zeros_of_irreducible_deg_le_three Q1 (hD_irr Q1 hQ1D)
        (hD_deg2 Q1 hQ1D) hle3 h12 h13 h14 h23 h24 h34
        (hL12 ▸ hp3L) (hL12 ▸ hp4L) hQ1p1 (h12Q ▸ hQ2p2) (h13Q ▸ hQ3p3) (h14Q ▸ hQ4p4)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q1,
      Finset.mem_filter.mpr ⟨hQ1D, hQ1deg4⟩,
      Finset.mem_filter.mpr ⟨hLA, p1, h1U, p2, h12Q ▸ h2U, p3, h13Q ▸ h3U,
        h12, h13, h23, hline_eq hp1L hp2L h12, hp3L⟩⟩)
  -- Step 3: Bound each bucket by η' * T.card ^ 2 and sum
  have hR3_bound : ∀ Q ∈ R3, ((A_rain Q.1.1 Q.1.2 Q.2).card : ℝ) < η' * (T.card : ℝ) ^ 2 := by
    intro Q hQ
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hQ
    obtain ⟨h12mem, hQ2D⟩ := Finset.mem_product.mp hmem
    obtain ⟨hQ0D, hQ1D⟩ := Finset.mem_product.mp h12mem
    exact hN1 T.card hTN1 (U Q.1.1) (U Q.1.2) (U Q.2)
      (Finset.card_filter_le _ _) (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
      Q.1.1 Q.1.2 Q.2 (hD_irr _ hQ0D) (hD_irr _ hQ1D) (hD_irr _ hQ2D)
      (hD_deg2 _ hQ0D) (hD_degd _ hQ0D) (hD_deg2 _ hQ1D) (hD_degd _ hQ1D)
      (hD_deg2 _ hQ2D) (hD_degd _ hQ2D) (hDna _ hQ0D _ hQ1D hne)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (A_rain Q.1.1 Q.1.2 Q.2) (fun L hL => (Finset.mem_filter.mp hL).2)
  have hD4_bound : ∀ Q ∈ D4, ((A_singC Q).card : ℝ) < η' * (T.card : ℝ) ^ 2 := by
    intro Q hQ
    obtain ⟨hQD, hQ4⟩ := Finset.mem_filter.mp hQ
    exact hN2 T.card hTN2 (U Q) (U Q) (U Q)
      (Finset.card_filter_le _ _) (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
      Q (hD_irr Q hQD) hQ4 (hD_degd Q hQD)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (A_singC Q) (fun L hL => (Finset.mem_filter.mp hL).2)
  have hA_le : (A.card : ℝ) ≤ (R3.card + D4.card : ℝ) * (η' * (T.card : ℝ) ^ 2) := by
    have hnat : A.card ≤
        (∑ Q ∈ R3, (A_rain Q.1.1 Q.1.2 Q.2).card) + (∑ Q ∈ D4, (A_singC Q).card) := by
      calc A.card
          ≤ ((R3.biUnion fun Q => A_rain Q.1.1 Q.1.2 Q.2) ∪ (D4.biUnion fun Q => A_singC Q)).card :=
            Finset.card_le_card hA_cov
        _ ≤ (R3.biUnion fun Q => A_rain Q.1.1 Q.1.2 Q.2).card + (D4.biUnion fun Q => A_singC Q).card :=
            Finset.card_union_le _ _
        _ ≤ (∑ Q ∈ R3, (A_rain Q.1.1 Q.1.2 Q.2).card) + (∑ Q ∈ D4, (A_singC Q).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    have hcast : (A.card : ℝ) ≤
        (∑ Q ∈ R3, ((A_rain Q.1.1 Q.1.2 Q.2).card : ℝ)) + (∑ Q ∈ D4, ((A_singC Q).card : ℝ)) := by
      exact_mod_cast hnat
    have hs1 : (∑ Q ∈ R3, ((A_rain Q.1.1 Q.1.2 Q.2).card : ℝ)) ≤
        (R3.card : ℝ) * (η' * (T.card : ℝ) ^ 2) := by
      calc (∑ Q ∈ R3, ((A_rain Q.1.1 Q.1.2 Q.2).card : ℝ))
          ≤ ∑ _Q ∈ R3, (η' * (T.card : ℝ) ^ 2) :=
            Finset.sum_le_sum fun Q hQ => (hR3_bound Q hQ).le
        _ = (R3.card : ℝ) * (η' * (T.card : ℝ) ^ 2) := by simp
    have hs2 : (∑ Q ∈ D4, ((A_singC Q).card : ℝ)) ≤
        (D4.card : ℝ) * (η' * (T.card : ℝ) ^ 2) := by
      calc (∑ Q ∈ D4, ((A_singC Q).card : ℝ))
          ≤ ∑ _Q ∈ D4, (η' * (T.card : ℝ) ^ 2) :=
            Finset.sum_le_sum fun Q hQ => (hD4_bound Q hQ).le
        _ = (D4.card : ℝ) * (η' * (T.card : ℝ) ^ 2) := by simp
    linarith
  have hRD_le : R3.card + D4.card ≤ M := by
    have hR3_le : R3.card ≤ d ^ 3 := by
      calc R3.card ≤ ((D ×ˢ D) ×ˢ D).card := Finset.card_filter_le _ _
        _ = D.card * D.card * D.card := by simp [Finset.card_product]
        _ ≤ d * d * d := Nat.mul_le_mul (Nat.mul_le_mul hDcard_le hDcard_le) hDcard_le
        _ = d ^ 3 := by ring
    have hD4_le : D4.card ≤ d := (Finset.card_filter_le _ _).trans hDcard_le
    dsimp [M]
    omega
  have hA_half : (A.card : ℝ) ≤ (η / 2) * (T.card : ℝ) ^ 2 := by
    have hRD_R : (R3.card + D4.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hRD_le
    have hnn : 0 ≤ η' * (T.card : ℝ) ^ 2 := by positivity
    calc (A.card : ℝ)
        ≤ (R3.card + D4.card : ℝ) * (η' * (T.card : ℝ) ^ 2) := hA_le
      _ ≤ (M : ℝ) * (η' * (T.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hRD_R hnn
      _ = (η / 2) * (T.card : ℝ) ^ 2 := by
          dsimp [η']
          field_simp [hM_pos.ne']
  have hstrict : (η / 2) * (T.card : ℝ) ^ 2 < η * (T.card : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1
