import OMAReductions.R_Erdos101_erdos_101_R9

-- Reduction Erdos101.erdos_101.R9.H2.R5 of step Erdos101.erdos_101.R9.H2

/-!
# Projective `(2, 2)` Great-Chord Matching and Homogeneous Cubic Cone Exclusion in `ℝ³` (`R9.H2.R5`)

Target `OMA.R_Erdos101_erdos_101_R9.H2` asks for subquadratic sparsity `|W| ≤ ε |V|^2` of pairwise
linearly independent four-vector central planes `w⊥ = {v ∈ ℝ³ | w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0}`
in any large pairwise linearly independent five-plane-free vector set `V ⊆ Fin 3 → ℝ`.

We prove unconditionally:
1. **3D cross-product central-plane uniqueness (`central_plane_unique_of_pair`)**: any two distinct
   vectors `u ≠ v` in `V` have nonzero cross product `u × v ≠ 0` (by Lagrange's identity) and
   determine at most one normal `w ∈ W` among pairwise linearly independent normals.
2. **Bilateral projective `(2, 2)` chord-matching and part-size bounds
   (`projective_chord_matching_bound`, `projective_star_chord_bound`)**: in any `(2, 2)`-bipartite
   minimum-degree central-plane core `(A, B, W')`, normals in `W'` inject into both `A.offDiag` and
   `B.offDiag` (`2 * |W'| ≤ |A|(|A| - 1)` and `2 * |W'| ≤ |B|(|B| - 1)`), and opposite-side star
   disjointness forces `2 * δ * |V| ≤ |A|` and `2 * δ * |V| ≤ |B|`.
3. **Homogeneous projective Bézout cubic cone exclusion (`projective_cubic_cone_exclusion`)**:
   for any nonzero homogeneous trivariate polynomial `P : MvPolynomial (Fin 3) ℝ` of degree
   `d ≤ 3` (`∀ m ∈ P.support, m 0 + m 1 + m 2 = d`), at most `3` central planes `w ∈ W'` can have
   `P` vanish on all four of their points in `A ∪ B` (proved via cross-product basis expansion in
   `w⊥` and transversal intersection along the moment direction `(1, s, s^2)`).

This splits `R9.H2` into:
- `H1`: balanced `(2, 2)` projective chord-bipartition (`Bool` 2-coloring first moment `3 / 8`) and
  minimum-degree pruning (`3 / 16`) on four-vector central planes in `ℝ³`.
- `H2`: subquadratic sparsity of balanced `(2, 2)` chord-matched central-plane cores in `ℝ³`
  equipped with linear part bounds, bilateral chord-matching bounds, and homogeneous degree-`≤ 3`
  algebraic cone exclusion (`deg P ≤ 3 → ≤ 3` central planes).
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R5

open scoped Classical Finset

/-- Balanced `(2, 2)` projective chord-bipartition and minimum-degree pruning on four-vector
central planes in `ℝ³`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ V W : Finset (Fin 3 → ℝ),
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
      ε * (V.card : ℝ) ^ 2 < (W.card : ℝ) →
      ∃ A B W' : Finset (Fin 3 → ℝ),
        A ⊆ V ∧ B ⊆ V ∧ Disjoint A B ∧ W' ⊆ W ∧
        δ * (V.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ∧
        (∀ w ∈ W',
          (A.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2 ∧
          (B.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2) ∧
        (∀ v ∈ A ∪ B,
          δ * (V.card : ℝ) ≤
            ((W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ))

/-- Core: subquadratic sparsity of balanced `(2, 2)` chord-matched central-plane cores in `ℝ³`
equipped with bilateral chord-matching conservation and homogeneous cubic cone exclusion. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ N : ℕ,
    ∀ V A B W' : Finset (Fin 3 → ℝ),
      N ≤ V.card →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      A ⊆ V → B ⊆ V → Disjoint A B →
      2 * δ * (V.card : ℝ) ≤ (A.card : ℝ) →
      2 * δ * (V.card : ℝ) ≤ (B.card : ℝ) →
      2 * W'.card ≤ A.card * (A.card - 1) →
      2 * W'.card ≤ B.card * (B.card - 1) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 →
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
      (∀ w ∈ W', w ≠ 0 ∧
        (A.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2 ∧
        (B.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2) →
      (∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
      (∀ v ∈ A ∪ B,
        δ * (V.card : ℝ) ≤
          ((W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ)) →
      (∀ (P : MvPolynomial (Fin 3) ℝ) (d : ℕ), P ≠ 0 → d ≤ 3 →
        (∀ m ∈ P.support, m 0 + m 1 + m 2 = d) →
        (W'.filter (fun w =>
          ∀ v ∈ (A ∪ B).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0),
            MvPolynomial.eval v P = 0)).card ≤ 3) →
      (W'.card : ℝ) < δ * (V.card : ℝ) ^ 2

lemma r3_ext {x y : Fin 3 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

lemma sq_norm_r3_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  by_contra! hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact hv (r3_ext h0 h1 h2)

/-- Cross product of two linearly independent vectors in `ℝ³` has strictly positive squared norm. -/
lemma cross_sq_norm_pos {u v : Fin 3 → ℝ}
    (hv : v ≠ 0) (hind : ∀ t : ℝ, u ≠ t • v) :
    0 < (u 1 * v 2 - u 2 * v 1) ^ 2 +
        (u 2 * v 0 - u 0 * v 2) ^ 2 +
        (u 0 * v 1 - u 1 * v 0) ^ 2 := by
  by_contra! hle
  have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 2 * v 0 - u 0 * v 2), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 2 * v 0 - u 0 * v 2), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 2 * v 0 - u 0 * v 2), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  let nv := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  have hnv_nz : nv ≠ 0 := (sq_norm_r3_pos hv).ne'
  let t : ℝ := (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / nv
  apply hind t
  apply r3_ext
  · simp only [Pi.smul_apply, smul_eq_mul, t]
    field_simp [hnv_nz]
    dsimp only [nv]
    linear_combination -v 2 * hc1 + v 1 * hc2
  · simp only [Pi.smul_apply, smul_eq_mul, t]
    field_simp [hnv_nz]
    dsimp only [nv]
    linear_combination v 2 * hc0 - v 0 * hc2
  · simp only [Pi.smul_apply, smul_eq_mul, t]
    field_simp [hnv_nz]
    dsimp only [nv]
    linear_combination -v 1 * hc0 + v 0 * hc1

/-- Any two linearly independent vectors in `ℝ³` determine at most one normal up to scaling. -/
lemma central_plane_unique_of_pair {u v w1 w2 : Fin 3 → ℝ}
    (hv : v ≠ 0) (hind : ∀ t : ℝ, u ≠ t • v)
    (hw2 : w2 ≠ 0) (hwind : w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    (h1u : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h1v : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0)
    (h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0) :
    w1 = w2 := by
  by_contra hne
  let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hc_pos : 0 < c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
    simpa [c] using cross_sq_norm_pos hv hind
  have hc_nz : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≠ 0 := hc_pos.ne'
  have hprop : ∀ w : Fin 3 → ℝ,
      w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 →
      w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 →
      w = ((w 0 * c 0 + w 1 * c 1 + w 2 * c 2) / (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)) • c := by
    intro w hwu hwv
    have hx0 : w 1 * c 2 - w 2 * c 1 = 0 := by
      dsimp [c]; linear_combination u 0 * hwv - v 0 * hwu
    have hx1 : w 2 * c 0 - w 0 * c 2 = 0 := by
      dsimp [c]; linear_combination u 1 * hwv - v 1 * hwu
    have hx2 : w 0 * c 1 - w 1 * c 0 = 0 := by
      dsimp [c]; linear_combination u 2 * hwv - v 2 * hwu
    apply r3_ext
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc_nz]
      linear_combination -c 2 * hx1 + c 1 * hx2
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc_nz]
      linear_combination c 2 * hx0 - c 0 * hx2
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc_nz]
      linear_combination -c 1 * hx0 + c 0 * hx1
  let t1 : ℝ := (w1 0 * c 0 + w1 1 * c 1 + w1 2 * c 2) / (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
  let t2 : ℝ := (w2 0 * c 0 + w2 1 * c 1 + w2 2 * c 2) / (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
  have hw1_eq : w1 = t1 • c := hprop w1 h1u h1v
  have hw2_eq : w2 = t2 • c := hprop w2 h2u h2v
  have ht2_nz : t2 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hw2_eq; exact hw2 hw2_eq
  apply hwind hne (t1 / t2)
  rw [hw1_eq, hw2_eq, smul_smul, div_mul_cancel₀ _ ht2_nz]

lemma projective_chord_matching_bound {X W' : Finset (Fin 3 → ℝ)}
    (hX0 : ∀ x ∈ X, x ≠ 0)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW'0 : ∀ w ∈ W', w ≠ 0)
    (hW'ind : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    (hW'X : ∀ w ∈ W',
      (X.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2) :
    2 * W'.card ≤ X.card * (X.card - 1) := by
  let chords : (Fin 3 → ℝ) → Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := fun w =>
    (X.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).offDiag
  have hdisj : (W' : Set (Fin 3 → ℝ)).PairwiseDisjoint chords := by
    intro w1 hw1 w2 hw2 hne
    refine Finset.disjoint_left.mpr fun uv h1 h2 => ?_
    obtain ⟨h1a, h1b, huv_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp h2
    obtain ⟨huX, huw1⟩ := Finset.mem_filter.mp h1a
    obtain ⟨hvX, hvw1⟩ := Finset.mem_filter.mp h1b
    obtain ⟨_, huw2⟩ := Finset.mem_filter.mp h2a
    obtain ⟨_, hvw2⟩ := Finset.mem_filter.mp h2b
    exact hne (central_plane_unique_of_pair (hX0 _ hvX) (hXind _ huX _ hvX huv_ne)
      (hW'0 _ hw2) (hW'ind _ hw1 _ hw2) huw1 hvw1 huw2 hvw2)
  have hcard2 : ∀ w ∈ W', (chords w).card = 2 := by
    intro w hw
    dsimp [chords]
    rw [Finset.offDiag_card, hW'X w hw]
  have hsub : W'.biUnion chords ⊆ X.offDiag := by
    intro uv huv
    obtain ⟨w, _, huvw⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp huvw
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
  calc
    2 * W'.card = ∑ w ∈ W', (chords w).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (W'.biUnion chords).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card hsub
    _ = X.card * X.card - X.card := X.offDiag_card
    _ = X.card * (X.card - 1) := (Nat.mul_sub_one X.card X.card).symm

lemma projective_star_chord_bound {V X Y W' : Finset (Fin 3 → ℝ)}
    (hXV : X ⊆ V) (hYV : Y ⊆ V) (hXY : Disjoint X Y)
    (hV0 : ∀ v ∈ V, v ≠ 0)
    (hVind : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW'0 : ∀ w ∈ W', w ≠ 0)
    (hW'ind : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    (hW'Y : ∀ w ∈ W',
      (Y.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2)
    {a : Fin 3 → ℝ} (haX : a ∈ X) :
    2 * (W'.filter (fun w => w 0 * a 0 + w 1 * a 1 + w 2 * a 2 = 0)).card ≤ Y.card := by
  let S_a := W'.filter (fun w => w 0 * a 0 + w 1 * a 1 + w 2 * a 2 = 0)
  let fib : (Fin 3 → ℝ) → Finset (Fin 3 → ℝ) := fun w =>
    Y.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
  have hdisj : (S_a : Set (Fin 3 → ℝ)).PairwiseDisjoint fib := by
    intro w1 hw1 w2 hw2 hne
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    obtain ⟨hw1W', haw1⟩ := Finset.mem_filter.mp hw1
    obtain ⟨hw2W', haw2⟩ := Finset.mem_filter.mp hw2
    obtain ⟨hbY, hbw1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨_, hbw2⟩ := Finset.mem_filter.mp hb2
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hXY haX (h ▸ hbY)
    exact hne (central_plane_unique_of_pair (hV0 _ (hYV hbY))
      (hVind _ (hXV haX) _ (hYV hbY) hab) (hW'0 _ hw2W') (hW'ind _ hw1W' _ hw2W')
      haw1 hbw1 haw2 hbw2)
  have hcard2 : ∀ w ∈ S_a, (fib w).card = 2 :=
    fun w hw => hW'Y w (Finset.mem_filter.mp hw).1
  have hsub : S_a.biUnion fib ⊆ Y := by
    intro b hb
    obtain ⟨w, _, hbw⟩ := Finset.mem_biUnion.mp hb
    exact (Finset.mem_filter.mp hbw).1
  calc
    2 * S_a.card = ∑ w ∈ S_a, (fib w).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (S_a.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Y.card := Finset.card_le_card hsub

lemma homog_scaling_and_deg {P : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hsupp : ∀ m ∈ P.support, m 0 + m 1 + m 2 = d) :
    P.totalDegree ≤ d ∧
    ∀ (t : ℝ) (x : Fin 3 → ℝ), MvPolynomial.eval (t • x) P = t ^ d * MvPolynomial.eval x P := by
  constructor
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three, hsupp m hm]
  · intro t x
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three, ← hsupp m hm]
    rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add]
    ring

lemma eval_line_poly_r3 (P : MvPolynomial (Fin 3) ℝ) (a v : Fin 3 → ℝ) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 3 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (a + t • v) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_r3_le (P : MvPolynomial (Fin 3) ℝ) (a v : Fin 3 → ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 3 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  let u : Fin 3 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 3, (u i).natDegree ≤ 1 := by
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

/-- If a homogeneous polynomial `P` of degree `d ≤ 3` vanishes on `4` pairwise linearly independent
vectors in a central plane `w⊥` (`w ≠ 0`), then `P` vanishes identically on `w⊥`. -/
lemma vanish_on_central_plane {C : Finset (Fin 3 → ℝ)} {w : Fin 3 → ℝ}
    (hw : w ≠ 0) (hC4 : C.card = 4)
    (hC0 : ∀ q ∈ C, q ≠ 0)
    (hCind : ∀ q1 ∈ C, ∀ q2 ∈ C, q1 ≠ q2 → ∀ t : ℝ, q1 ≠ t • q2)
    (hCw : ∀ q ∈ C, w 0 * q 0 + w 1 * q 1 + w 2 * q 2 = 0)
    {P : MvPolynomial (Fin 3) ℝ} {d : ℕ} (hd : d ≤ 3)
    (hPdeg : P.totalDegree ≤ d)
    (hPhom : ∀ (t : ℝ) (x : Fin 3 → ℝ), MvPolynomial.eval (t • x) P = t ^ d * MvPolynomial.eval x P)
    (hvan : ∀ q ∈ C, MvPolynomial.eval q P = 0) :
    ∀ x : Fin 3 → ℝ, w 0 * x 0 + w 1 * x 1 + w 2 * x 2 = 0 → MvPolynomial.eval x P = 0 := by
  have h1lt : 1 < C.card := by rw [hC4]; decide
  obtain ⟨u, huC, v, hvC, huv_ne⟩ := Finset.one_lt_card.mp h1lt
  let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  let D : ℝ := c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2
  have hD_pos : 0 < D := by
    simpa [D, c] using cross_sq_norm_pos (hC0 v hvC) (hCind u huC v hvC huv_ne)
  have hD_nz : D ≠ 0 := hD_pos.ne'
  let α : (Fin 3 → ℝ) → ℝ := fun x =>
    ((x 1 * v 2 - x 2 * v 1) * c 0 + (x 2 * v 0 - x 0 * v 2) * c 1 +
      (x 0 * v 1 - x 1 * v 0) * c 2) / D
  let β : (Fin 3 → ℝ) → ℝ := fun x =>
    ((u 1 * x 2 - u 2 * x 1) * c 0 + (u 2 * x 0 - u 0 * x 2) * c 1 +
      (u 0 * x 1 - u 1 * x 0) * c 2) / D
  have hwu : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 := hCw u huC
  have hwv : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := hCw v hvC
  have hspan : ∀ x : Fin 3 → ℝ, w 0 * x 0 + w 1 * x 1 + w 2 * x 2 = 0 →
      x = α x • u + β x • v := by
    intro x hwx
    have hxc : x 0 * c 0 + x 1 * c 1 + x 2 * c 2 = 0 := by
      have hc0_def : c 0 = u 1 * v 2 - u 2 * v 1 := rfl
      have hc1_def : c 1 = u 2 * v 0 - u 0 * v 2 := rfl
      have hc2_def : c 2 = u 0 * v 1 - u 1 * v 0 := rfl
      have hm0 : w 0 * (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) = 0 := by
        rw [hc0_def, hc1_def, hc2_def]
        linear_combination (u 1 * v 2 - u 2 * v 1) * hwx - (x 1 * v 2 - x 2 * v 1) * hwu -
          (u 1 * x 2 - u 2 * x 1) * hwv
      have hm1 : w 1 * (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) = 0 := by
        rw [hc0_def, hc1_def, hc2_def]
        linear_combination (u 2 * v 0 - u 0 * v 2) * hwx - (x 2 * v 0 - x 0 * v 2) * hwu -
          (u 2 * x 0 - u 0 * x 2) * hwv
      have hm2 : w 2 * (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) = 0 := by
        rw [hc0_def, hc1_def, hc2_def]
        linear_combination (u 0 * v 1 - u 1 * v 0) * hwx - (x 0 * v 1 - x 1 * v 0) * hwu -
          (u 0 * x 1 - u 1 * x 0) * hwv
      have hsq : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) = 0 := by
        linear_combination w 0 * hm0 + w 1 * hm1 + w 2 * hm2
      exact (mul_eq_zero.mp hsq).resolve_left (sq_norm_r3_pos hw).ne'
    have ha_mul : α x * D =
        (x 1 * v 2 - x 2 * v 1) * c 0 + (x 2 * v 0 - x 0 * v 2) * c 1 +
          (x 0 * v 1 - x 1 * v 0) * c 2 := div_mul_cancel₀ _ hD_nz
    have hb_mul : β x * D =
        (u 1 * x 2 - u 2 * x 1) * c 0 + (u 2 * x 0 - u 0 * x 2) * c 1 +
          (u 0 * x 1 - u 1 * x 0) * c 2 := div_mul_cancel₀ _ hD_nz
    apply r3_ext
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply eq_of_sub_eq_zero
      have hid : (x 0 - (α x * u 0 + β x * v 0)) * D = 0 := by
        calc
          (x 0 - (α x * u 0 + β x * v 0)) * D
              = x 0 * D - (α x * D) * u 0 - (β x * D) * v 0 := by ring
          _ = x 0 * D -
              ((x 1 * v 2 - x 2 * v 1) * c 0 + (x 2 * v 0 - x 0 * v 2) * c 1 +
                (x 0 * v 1 - x 1 * v 0) * c 2) * u 0 -
              ((u 1 * x 2 - u 2 * x 1) * c 0 + (u 2 * x 0 - u 0 * x 2) * c 1 +
                (u 0 * x 1 - u 1 * x 0) * c 2) * v 0 := by rw [ha_mul, hb_mul]
          _ = (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) * c 0 := by dsimp [D, c]; ring
          _ = 0 := by rw [hxc, zero_mul]
      exact (mul_eq_zero.mp hid).resolve_right hD_nz
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply eq_of_sub_eq_zero
      have hid : (x 1 - (α x * u 1 + β x * v 1)) * D = 0 := by
        calc
          (x 1 - (α x * u 1 + β x * v 1)) * D
              = x 1 * D - (α x * D) * u 1 - (β x * D) * v 1 := by ring
          _ = x 1 * D -
              ((x 1 * v 2 - x 2 * v 1) * c 0 + (x 2 * v 0 - x 0 * v 2) * c 1 +
                (x 0 * v 1 - x 1 * v 0) * c 2) * u 1 -
              ((u 1 * x 2 - u 2 * x 1) * c 0 + (u 2 * x 0 - u 0 * x 2) * c 1 +
                (u 0 * x 1 - u 1 * x 0) * c 2) * v 1 := by rw [ha_mul, hb_mul]
          _ = (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) * c 1 := by dsimp [D, c]; ring
          _ = 0 := by rw [hxc, zero_mul]
      exact (mul_eq_zero.mp hid).resolve_right hD_nz
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply eq_of_sub_eq_zero
      have hid : (x 2 - (α x * u 2 + β x * v 2)) * D = 0 := by
        calc
          (x 2 - (α x * u 2 + β x * v 2)) * D
              = x 2 * D - (α x * D) * u 2 - (β x * D) * v 2 := by ring
          _ = x 2 * D -
              ((x 1 * v 2 - x 2 * v 1) * c 0 + (x 2 * v 0 - x 0 * v 2) * c 1 +
                (x 0 * v 1 - x 1 * v 0) * c 2) * u 2 -
              ((u 1 * x 2 - u 2 * x 1) * c 0 + (u 2 * x 0 - u 0 * x 2) * c 1 +
                (u 0 * x 1 - u 1 * x 0) * c 2) * v 2 := by rw [ha_mul, hb_mul]
          _ = (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) * c 2 := by dsimp [D, c]; ring
          _ = 0 := by rw [hxc, zero_mul]
      exact (mul_eq_zero.mp hid).resolve_right hD_nz
  intro x hwx
  by_cases hx0 : x = 0
  · subst hx0
    have h0_eq : (0 : Fin 3 → ℝ) = (0 : ℝ) • u := (zero_smul ℝ u).symm
    rw [h0_eq, hPhom 0 u, hvan u huC, mul_zero]
  · let bad : Finset ℝ := insert (α x / β x) (C.image (fun q => α q / β q))
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
    have hs_x : s ≠ α x / β x := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    have hs_C : ∀ q ∈ C, s ≠ α q / β q :=
      fun q hq h => hs (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, h.symm⟩))
    have hlam_nz : ∀ y : Fin 3 → ℝ, y ≠ 0 → w 0 * y 0 + w 1 * y 1 + w 2 * y 2 = 0 →
        s ≠ α y / β y → α y - s * β y ≠ 0 := by
      intro y hy0 hwy hsy h0
      by_cases hb0 : β y = 0
      · have ha0 : α y = 0 := by rw [hb0, mul_zero, sub_zero] at h0; exact h0
        have hy_eq := hspan y hwy
        rw [ha0, hb0, zero_smul, zero_smul, add_zero] at hy_eq
        exact hy0 hy_eq
      · apply hsy
        field_simp [hb0]
        linarith
    let e2 : Fin 3 → ℝ := v + s • u
    let tOf : (Fin 3 → ℝ) → ℝ := fun y => β y / (α y - s * β y)
    have hdecomp : ∀ y : Fin 3 → ℝ, w 0 * y 0 + w 1 * y 1 + w 2 * y 2 = 0 →
        α y - s * β y ≠ 0 → y = (α y - s * β y) • (u + tOf y • e2) := by
      intro y hwy hlnz
      have hy_eq := hspan y hwy
      have ht_mul : tOf y * (α y - s * β y) = β y := div_mul_cancel₀ _ hlnz
      ext i
      have hi := congrFun hy_eq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e2] at hi ⊢
      have hβ : β y * (v i + s * u i) = (tOf y * (α y - s * β y)) * (v i + s * u i) := by
        rw [ht_mul]
      calc
        y i = (α y - s * β y) * u i + β y * (v i + s * u i) := by rw [hi]; ring
        _ = (α y - s * β y) * u i + (tOf y * (α y - s * β y)) * (v i + s * u i) := by rw [hβ]
        _ = (α y - s * β y) * (u i + tOf y * (v i + s * u i)) := by ring
    let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 3 => Polynomial.C (u i) + Polynomial.C (e2 i) * Polynomial.X) P
    have hg_zero : g = 0 := by
      by_contra hg0
      have htinj : Set.InjOn tOf (C : Set (Fin 3 → ℝ)) := by
        intro q1 hq1 q2 hq2 heq
        by_contra hne
        have hl1 := hlam_nz q1 (hC0 q1 hq1) (hCw q1 hq1) (hs_C q1 hq1)
        have hl2 := hlam_nz q2 (hC0 q2 hq2) (hCw q2 hq2) (hs_C q2 hq2)
        have hd1 := hdecomp q1 (hCw q1 hq1) hl1
        have hd2 := hdecomp q2 (hCw q2 hq2) hl2
        let r12 : ℝ := (α q1 - s * β q1) / (α q2 - s * β q2)
        have hr12 : r12 * (α q2 - s * β q2) = α q1 - s * β q1 := div_mul_cancel₀ _ hl2
        apply hCind q1 hq1 q2 hq2 hne r12
        calc
          q1 = (α q1 - s * β q1) • (u + tOf q1 • e2) := hd1
          _ = (r12 * (α q2 - s * β q2)) • (u + tOf q2 • e2) := by rw [hr12, heq]
          _ = r12 • q2 := by rw [← smul_smul, ← hd2]
      let R : Finset ℝ := C.image tOf
      have hR_card : R.card = 4 := (Finset.card_image_of_injOn htinj).trans hC4
      have hR_sub : R.val ⊆ g.roots := by
        intro t ht
        obtain ⟨q, hqC, rfl⟩ := Finset.mem_image.mp ht
        rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly_r3]
        have hl := hlam_nz q (hC0 q hqC) (hCw q hqC) (hs_C q hqC)
        have hdq := hdecomp q (hCw q hqC) hl
        have hzero : (α q - s * β q) ^ d * MvPolynomial.eval (u + tOf q • e2) P = 0 := by
          rw [← hPhom, ← hdq, hvan q hqC]
        exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero d hl)
      have hle : R.card ≤ g.natDegree := by
        simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
      have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_r3_le P u e2).trans (hPdeg.trans hd)
      omega
    have hlx := hlam_nz x hx0 hwx hs_x
    have hdx := hdecomp x hwx hlx
    have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
    rw [eval_line_poly_r3] at hev
    rw [hdx, hPhom, hev, mul_zero]

/-- Homogeneous projective Bézout cubic cone exclusion: any nonzero homogeneous polynomial
`P ∈ ℝ[X, Y, Z]` of degree `d ≤ 3` vanishes on all four vectors of at most `3` central planes in `W'`. -/
lemma projective_cubic_cone_exclusion {V A B W' : Finset (Fin 3 → ℝ)}
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hAB : Disjoint A B)
    (hV0 : ∀ v ∈ V, v ≠ 0)
    (hVind : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hW' : ∀ w ∈ W', w ≠ 0 ∧
      (A.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2 ∧
      (B.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2)
    (hW'ind : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    {P : MvPolynomial (Fin 3) ℝ} {d : ℕ} (hP : P ≠ 0) (hd : d ≤ 3)
    (hsupp : ∀ m ∈ P.support, m 0 + m 1 + m 2 = d) :
    (W'.filter (fun w =>
      ∀ v ∈ (A ∪ B).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0),
        MvPolynomial.eval v P = 0)).card ≤ 3 := by
  obtain ⟨hPdeg, hPhom⟩ := homog_scaling_and_deg hsupp
  suffices hmain : ∀ WF : Finset (Fin 3 → ℝ),
      (∀ w ∈ WF, w ∈ W' ∧
        ∀ v ∈ (A ∪ B).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0),
          MvPolynomial.eval v P = 0) →
      WF.card ≤ 3 by
    have hgen : ∀ (inst : DecidablePred (fun w : Fin 3 → ℝ =>
        ∀ v ∈ (A ∪ B).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0),
          MvPolynomial.eval v P = 0)),
        (@Finset.filter (Fin 3 → ℝ) _ inst W').card ≤ 3 :=
      fun inst => hmain _ (fun w hw => (@Finset.mem_filter (Fin 3 → ℝ) _ inst W' w).mp hw)
    exact hgen _
  intro WF hWF
  have hp0_ex : ∃ p0 : Fin 3 → ℝ, MvPolynomial.eval p0 P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall x
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hplane_van : ∀ w ∈ WF, ∀ x : Fin 3 → ℝ,
      w 0 * x 0 + w 1 * x 1 + w 2 * x 2 = 0 → MvPolynomial.eval x P = 0 := by
    intro w hw x hx
    obtain ⟨hwW', hvan⟩ := hWF w hw
    obtain ⟨hw_nz, hA2, hB2⟩ := hW' w hwW'
    let Cw := (A ∪ B).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    have hCw_eq : Cw =
        (A.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)) ∪
        (B.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)) :=
      Finset.filter_union _ _ _
    have hCw_disj : Disjoint
        (A.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0))
        (B.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)) :=
      hAB.mono (Finset.filter_subset _ A) (Finset.filter_subset _ B)
    have hCw4 : Cw.card = 4 := by
      rw [hCw_eq, Finset.card_union_of_disjoint hCw_disj, hA2, hB2]
    have hCwV : Cw ⊆ V := by
      intro q hq
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hq).1 with hqA | hqB
      · exact hAV hqA
      · exact hBV hqB
    exact vanish_on_central_plane hw_nz hCw4
      (fun q hq => hV0 q (hCwV hq))
      (fun q1 hq1 q2 hq2 => hVind q1 (hCwV hq1) q2 (hCwV hq2))
      (fun q hq => (Finset.mem_filter.mp hq).2) hd hPdeg hPhom hvan x hx
  let rw : (Fin 3 → ℝ) → ℝ := fun w => -(w 0 * p0 0 + w 1 * p0 1 + w 2 * p0 2)
  have hrw_nz : ∀ w ∈ WF, rw w ≠ 0 := by
    intro w hw h0
    have hon : w 0 * p0 0 + w 1 * p0 1 + w 2 * p0 2 = 0 := by dsimp [rw] at h0; linarith
    exact hp0P (hplane_van w hw p0 hon)
  let Lw : (Fin 3 → ℝ) → Polynomial ℝ := fun w =>
    Polynomial.C (w 0) + Polynomial.C (w 1) * Polynomial.X + Polynomial.C (w 2) * Polynomial.X ^ 2
  have hLw_nz : ∀ w ∈ WF, Lw w ≠ 0 := by
    intro w hw h0
    have hc0 : w 0 = 0 := by simpa [Lw] using congrArg (fun p => p.coeff 0) h0
    have hc1 : w 1 = 0 := by simpa [Lw] using congrArg (fun p => p.coeff 1) h0
    have hc2 : w 2 = 0 := by simpa [Lw] using congrArg (fun p => p.coeff 2) h0
    exact (hW' w (hWF w hw).1).1 (r3_ext hc0 hc1 hc2)
  let Qww : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Polynomial ℝ := fun ww =>
    Polynomial.C (rw ww.1) * Lw ww.2 - Polynomial.C (rw ww.2) * Lw ww.1
  have hQww_nz : ∀ ww ∈ WF.offDiag, Qww ww ≠ 0 := by
    intro ww hww h0
    obtain ⟨hw1, hw2, hne⟩ := Finset.mem_offDiag.mp hww
    have hc0 : rw ww.1 * ww.2 0 - rw ww.2 * ww.1 0 = 0 := by
      simpa [Qww, Lw] using congrArg (fun p => p.coeff 0) h0
    have hc1 : rw ww.1 * ww.2 1 - rw ww.2 * ww.1 1 = 0 := by
      simpa [Qww, Lw] using congrArg (fun p => p.coeff 1) h0
    have hc2 : rw ww.1 * ww.2 2 - rw ww.2 * ww.1 2 = 0 := by
      simpa [Qww, Lw] using congrArg (fun p => p.coeff 2) h0
    have hr2 : rw ww.2 ≠ 0 := hrw_nz ww.2 hw2
    apply hW'ind ww.1 (hWF ww.1 hw1).1 ww.2 (hWF ww.2 hw2).1 hne (rw ww.1 / rw ww.2)
    apply r3_ext
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hr2]; linarith
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hr2]; linarith
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hr2]; linarith
  let bad1 : Finset ℝ := WF.biUnion (fun w => (Lw w).roots.toFinset)
  let bad2 : Finset ℝ := WF.offDiag.biUnion (fun ww => (Qww ww).roots.toFinset)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ w ∈ WF, w 0 + w 1 * s + w 2 * s ^ 2 ≠ 0 := by
    intro w hw h0
    apply hs1
    refine Finset.mem_biUnion.mpr ⟨w, hw, Multiset.mem_toFinset.mpr ?_⟩
    rw [Polynomial.mem_roots (hLw_nz w hw), Polynomial.IsRoot]
    simpa [Lw] using h0
  let dir : Fin 3 → ℝ := ![1, s, s ^ 2]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 3 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly_r3, zero_smul, add_zero] at hev
    exact hp0P hev
  let tval : (Fin 3 → ℝ) → ℝ := fun w => rw w / (w 0 + w 1 * s + w 2 * s ^ 2)
  have ht_inj : Set.InjOn tval (WF : Set (Fin 3 → ℝ)) := by
    intro w1 hw1 w2 hw2 heq
    by_contra hne
    have hd1 := hden_nz w1 hw1
    have hd2 := hden_nz w2 hw2
    have hcross : rw w1 * (w2 0 + w2 1 * s + w2 2 * s ^ 2) =
        rw w2 * (w1 0 + w1 1 * s + w1 2 * s ^ 2) := (div_eq_div_iff hd1 hd2).mp heq
    apply hs2
    refine Finset.mem_biUnion.mpr ⟨(w1, w2), Finset.mem_offDiag.mpr ⟨hw1, hw2, hne⟩,
      Multiset.mem_toFinset.mpr ?_⟩
    rw [Polynomial.mem_roots (hQww_nz (w1, w2) (Finset.mem_offDiag.mpr ⟨hw1, hw2, hne⟩)),
      Polynomial.IsRoot]
    simp only [Qww, Lw, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    linarith
  let rootsF : Finset ℝ := WF.image tval
  have hroots_card : rootsF.card = WF.card := Finset.card_image_of_injOn ht_inj
  have hroots_sub : rootsF.val ⊆ h.roots := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly_r3]
    apply hplane_van w hw (p0 + tval w • dir)
    have hd_w := hden_nz w hw
    have ht_mul : tval w * (w 0 + w 1 * s + w 2 * s ^ 2) = rw w := div_mul_cancel₀ _ hd_w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hexp : w 0 * (p0 0 + tval w * 1) + w 1 * (p0 1 + tval w * s) +
        w 2 * (p0 2 + tval w * s ^ 2) =
        (w 0 * p0 0 + w 1 * p0 1 + w 2 * p0 2) +
          tval w * (w 0 + w 1 * s + w 2 * s ^ 2) := by ring
    rw [hexp, ht_mul]
    dsimp [rw]
    ring
  have hle : rootsF.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_r3_le P p0 dir).trans (hPdeg.trans hd)
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9.H2 := by
  intro h1 h2 ε hε
  obtain ⟨δ, hδ_pos, hcore⟩ := h1 ε hε
  let δ' : ℝ := min δ (1 / 4)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hδ'_le : δ' ≤ 1 / 4 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  obtain ⟨N0, hsparse⟩ := h2 δ' hδ'_pos hδ'_le
  refine ⟨max 1 N0, fun V W hN hV0 hVind hfive hW4 hWind => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨A, B, W', hAV, hBV, hAB, hW'W, hW'card, hW'22, hmindeg⟩ :=
    hcore V W hW4 hgt
  have hN1 : 1 ≤ V.card := (le_max_left 1 N0).trans hN
  have hN0 : N0 ≤ V.card := (le_max_right 1 N0).trans hN
  have hVcard_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hN1
  have hW'_pos : (0 : ℝ) < (W'.card : ℝ) :=
    (mul_pos hδ_pos (sq_pos_of_pos hVcard_pos)).trans_le hW'card
  have hW'_nonempty : W'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hW'_pos)
  obtain ⟨w0, hw0⟩ := hW'_nonempty
  have hA_nonempty : A.Nonempty := by
    apply Finset.Nonempty.mono
      (Finset.filter_subset (fun v => w0 0 * v 0 + w0 1 * v 1 + w0 2 * v 2 = 0) A)
    exact Finset.card_pos.mp (by rw [(hW'22 w0 hw0).1]; decide)
  have hB_nonempty : B.Nonempty := by
    apply Finset.Nonempty.mono
      (Finset.filter_subset (fun v => w0 0 * v 0 + w0 1 * v 1 + w0 2 * v 2 = 0) B)
    exact Finset.card_pos.mp (by rw [(hW'22 w0 hw0).2]; decide)
  obtain ⟨a0, ha0⟩ := hA_nonempty
  obtain ⟨b0, hb0⟩ := hB_nonempty
  have hW'0 : ∀ w ∈ W', w ≠ 0 := fun w hw => (hW4 w (hW'W hw)).1
  have hW'ind : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2 :=
    fun w1 hw1 w2 hw2 => hWind w1 (hW'W hw1) w2 (hW'W hw2)
  have hB_lb : 2 * δ' * (V.card : ℝ) ≤ (B.card : ℝ) := by
    have hdeg_a0 := hmindeg a0 (Finset.mem_union_left _ ha0)
    have hstar : 2 * (W'.filter (fun w => w 0 * a0 0 + w 1 * a0 1 + w 2 * a0 2 = 0)).card ≤
        B.card :=
      projective_star_chord_bound hAV hBV hAB hV0 hVind hW'0 hW'ind
        (fun w hw => (hW'22 w hw).2) ha0
    have hstar_r : 2 * ((W'.filter (fun w =>
        w 0 * a0 0 + w 1 * a0 1 + w 2 * a0 2 = 0)).card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast hstar
    have hmon : δ' * (V.card : ℝ) ≤ δ * (V.card : ℝ) :=
      mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)
    linarith
  have hA_lb : 2 * δ' * (V.card : ℝ) ≤ (A.card : ℝ) := by
    have hdeg_b0 := hmindeg b0 (Finset.mem_union_right _ hb0)
    have hstar : 2 * (W'.filter (fun w => w 0 * b0 0 + w 1 * b0 1 + w 2 * b0 2 = 0)).card ≤
        A.card :=
      projective_star_chord_bound hBV hAV hAB.symm hV0 hVind hW'0 hW'ind
        (fun w hw => (hW'22 w hw).1) hb0
    have hstar_r : 2 * ((W'.filter (fun w =>
        w 0 * b0 0 + w 1 * b0 1 + w 2 * b0 2 = 0)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast hstar
    have hmon : δ' * (V.card : ℝ) ≤ δ * (V.card : ℝ) :=
      mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)
    linarith
  have hA_chord : 2 * W'.card ≤ A.card * (A.card - 1) :=
    projective_chord_matching_bound (fun x hx => hV0 x (hAV hx))
      (fun u hu v hv => hVind u (hAV hu) v (hAV hv)) hW'0 hW'ind (fun w hw => (hW'22 w hw).1)
  have hB_chord : 2 * W'.card ≤ B.card * (B.card - 1) :=
    projective_chord_matching_bound (fun x hx => hV0 x (hBV hx))
      (fun u hu v hv => hVind u (hBV hu) v (hBV hv)) hW'0 hW'ind (fun w hw => (hW'22 w hw).2)
  have hW'_info : ∀ w ∈ W', w ≠ 0 ∧
      (A.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2 ∧
      (B.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 2 :=
    fun w hw => ⟨hW'0 w hw, hW'22 w hw⟩
  have hmindeg' : ∀ v ∈ A ∪ B,
      δ' * (V.card : ℝ) ≤
        ((W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ) := by
    intro v hv
    exact (mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)).trans (hmindeg v hv)
  have hcub : ∀ (P : MvPolynomial (Fin 3) ℝ) (d : ℕ), P ≠ 0 → d ≤ 3 →
      (∀ m ∈ P.support, m 0 + m 1 + m 2 = d) →
      (W'.filter (fun w =>
        ∀ v ∈ (A ∪ B).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0),
          MvPolynomial.eval v P = 0)).card ≤ 3 :=
    fun P d hP hd hsupp =>
      projective_cubic_cone_exclusion hAV hBV hAB hV0 hVind hW'_info hW'ind hP hd hsupp
  have hlt := hsparse V A B W' hN0 hV0 hVind hAV hBV hAB hA_lb hB_lb hA_chord hB_chord
    hfive hW'_info hW'ind hmindeg' hcub
  have hge : δ' * (V.card : ℝ) ^ 2 ≤ (W'.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hδ'_le_δ (sq_nonneg _)).trans hW'card
  linarith

end OMA.R_Erdos101_erdos_101_R9_H2_R5
