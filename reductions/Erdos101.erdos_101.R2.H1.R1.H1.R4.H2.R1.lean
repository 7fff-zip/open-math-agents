import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4
import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# Univariate Bézout pruning, low-degree curve elimination, and cubic-vs-higher split

Reduction `Erdos101.erdos_101.R2.H1.R1.H1.R4.H2.R1` of
`Erdos101.erdos_101.R2.H1.R1.H1.R4.H2` (extracting a projective chart `φ` and a dense
line-injective family of collinear triples with center-dependent homogeneous division
ratios from a dense family `B` of four-point lines each meeting a bounded-degree plane
curve `Z(F)` in at least three points).

Unconditionally proved inside this reduction:
1. **Univariate Bézout bound on proper lines (`proper_line_zeros_card_le_totalDegree`):**
   Restricting `F : MvPolynomial (Fin 2) ℝ` along any line `L` not contained in `Z(F)`
   produces a nonzero univariate polynomial of degree at most `F.totalDegree`, proving
   `(W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card ≤ F.totalDegree`.
2. **Contained-line bound for arbitrary degree (`contained_lines_card_le_totalDegree`):**
   Using a non-zero point `q` of `F` and a generic transversal line avoiding all parallel
   and pairwise-intersection slopes, any family `C` of four-point lines contained in
   `Z(F)` has cardinality `C.card ≤ F.totalDegree`.
3. **Complete unconditional elimination of `F.totalDegree ≤ 2` and proper-line pruning:**
   Discarding at most `d` contained lines leaves a subfamily `B' ⊆ B` of size at least
   `(η / 2) * |W| ^ 2` of proper lines (`∃ x ∈ L, eval (fun i => x i) F ≠ 0`). On any
   `L₀ ∈ B'`, `3 ≤ |(W ∩ L₀) ∩ Z(F)| ≤ F.totalDegree` refutes `F.totalDegree ≤ 2` outright.
   Moreover, when `F.totalDegree = 3`, every `L ∈ B'` meets `W ∩ Z(F)` in *exactly* `3`
   points and `W \ Z(F)` in *exactly* `1` point.

This splits `R4.H2` into two sharp geometric regimes:
- `H1`: cubic curves (`F.totalDegree = 3`, the classical Orchard / elliptic-curve regime)
  with proper lines and exact `3`-on-curve / `1`-off-curve partition on every `L ∈ B'`;
- `H2`: higher-degree curves (`4 ≤ F.totalDegree ≤ d`) on proper-intersection four-point
  lines.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4 (four_points_card)

lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma mem_line_iff_exists_param {a b p : ℝ²} :
    p ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, p = a + t • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    simp [AffineMap.lineMap_apply_module]
    module
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    simp [AffineMap.lineMap_apply_module]
    module

lemma eval_line_poly (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_le (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).natDegree ≤
      F.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u F).natDegree ≤ F.totalDegree
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (F.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ F.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma proper_line_zeros_card_le_totalDegree {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) (F : MvPolynomial (Fin 2) ℝ)
    (hproper : ∃ x ∈ L, MvPolynomial.eval (fun i => x i) F ≠ 0) :
    (W.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) F = 0)).card ≤
      F.totalDegree := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  obtain ⟨x₀, hx₀L, hx₀F⟩ := hproper
  obtain ⟨t₀, rfl⟩ := mem_line_iff_exists_param.mp hx₀L
  let v : ℝ² := b - a
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F
  have hg0 : g ≠ 0 := by
    intro hz
    apply hx₀F
    rw [← eval_line_poly F a v t₀]
    change g.eval t₀ = 0
    rw [hz, Polynomial.eval_zero]
  let U : Finset ℝ² := W.filter
    (fun p => p ∈ line[ℝ, a, b] ∧ MvPolynomial.eval (fun i => p i) F = 0)
  have hparam : ∀ p ∈ U, ∃ t : ℝ, p = a + t • v := fun p hp =>
    mem_line_iff_exists_param.mp (Finset.mem_filter.mp hp).2.1
  choose τ hτ using hparam
  let R : Finset ℝ := U.attach.image (fun x => τ x.1 x.2)
  have hinj : Function.Injective (fun x : {p // p ∈ U} => τ x.1 x.2) := by
    intro x y hxy
    dsimp only at hxy
    apply Subtype.ext
    rw [hτ x.1 x.2, hτ y.1 y.2, hxy]
  have hR_card : R.card = U.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hR_sub : R.val ⊆ g.roots := by
    intro t ht
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly, ← hτ p hp]
    exact (Finset.mem_filter.mp hp).2.2
  have hle : R.card ≤ g.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  exact hR_card ▸ hle.trans (natDegree_line_poly_le F a v)

lemma line_linear_form {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    ∃ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ p : ℝ², p ∈ L ↔ α * p 0 + β * p 1 = γ := by
  obtain ⟨⟨a, _, b, _, hne, rfl⟩, _⟩ := hL
  let α : ℝ := b 1 - a 1
  let β : ℝ := -(b 0 - a 0)
  let γ : ℝ := α * a 0 + β * a 1
  have hnz : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hne
    apply coords_eq
    · linarith [hboth.2]
    · linarith [hboth.1]
  refine ⟨α, β, γ, hnz, fun p => ?_⟩
  rw [mem_line_iff_exists_param]
  constructor
  · rintro ⟨t, rfl⟩
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β, γ]
    ring
  · intro heq
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := hnz.resolve_left (not_not.mpr hα)
      have hba0 : b 0 - a 0 ≠ 0 := by
        intro h0
        apply hβ
        dsimp [β]
        linarith
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      apply coords_eq
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hba0]
        ring
      · have hp1 : p 1 = a 1 := by
          dsimp [γ] at heq
          simp [hα] at heq
          exact heq.resolve_right hβ
        have hb1 : b 1 = a 1 := by dsimp [α] at hα; linarith
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1, hb1]
    · have hba1 : b 1 - a 1 ≠ 0 := hα
      refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
      apply coords_eq
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hrel : α * (p 0 - a 0) = (b 0 - a 0) * (p 1 - a 1) := by
          dsimp [α, β, γ] at heq ⊢
          linarith
        have hdiv : (p 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) = p 0 - a 0 := by
          field_simp [hba1]
          dsimp [α] at hrel
          linarith
        rw [hdiv]
        ring
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hba1]
        ring

lemma contained_lines_card_le_totalDegree {W : Finset ℝ²} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) {C : Finset (AffineSubspace ℝ ℝ²)}
    (hC4 : ∀ L ∈ C, L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (hCvan : ∀ L ∈ C, ∀ x ∈ L, MvPolynomial.eval (fun i => x i) F = 0) :
    C.card ≤ F.totalDegree := by
  have hq_ex : ∃ q : ℝ², MvPolynomial.eval (fun i => q i) F ≠ 0 := by
    by_contra! hall
    apply hF
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall (WithLp.toLp 2 x)
  obtain ⟨q, hqF⟩ := hq_ex
  have hform : ∀ L ∈ C, ∃ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ p : ℝ², p ∈ L ↔ α * p 0 + β * p 1 = γ :=
    fun L hL => line_linear_form (hC4 L hL)
  choose α β γ hnz hdesc using hform
  let r : ∀ L ∈ C, ℝ := fun L hL => γ L hL - α L hL * q 0 - β L hL * q 1
  have hr_nz : ∀ L (hL : L ∈ C), r L hL ≠ 0 := by
    intro L hL hr0
    have hqL : q ∈ L := (hdesc L hL q).mpr (by dsimp [r] at hr0; linarith)
    exact hqF (hCvan L hL q hqL)
  let bad1 : Finset ℝ := C.attach.image (fun x => -α x.1 x.2 / β x.1 x.2)
  let bad2 : Finset ℝ := (C.attach ×ˢ C.attach).image (fun xy =>
    -(r xy.1.1 xy.1.2 * α xy.2.1 xy.2.2 - r xy.2.1 xy.2.2 * α xy.1.1 xy.1.2) /
     (r xy.1.1 xy.1.2 * β xy.2.1 xy.2.2 - r xy.2.1 xy.2.2 * β xy.1.1 xy.1.2))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ L (hL : L ∈ C), α L hL + β L hL * s ≠ 0 := by
    intro L hL h0
    by_cases hβ : β L hL = 0
    · rw [hβ, zero_mul, add_zero] at h0
      exact (hnz L hL).elim (fun hα => hα h0) (fun h => h hβ)
    · apply hs1
      refine Finset.mem_image.mpr ⟨⟨L, hL⟩, Finset.mem_attach _ _, ?_⟩
      field_simp [hβ]
      linarith
  let v : ℝ² := WithLp.toLp 2 ![1, s]
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (q i) + Polynomial.C (v i) * Polynomial.X) F
  have hg_nz : g ≠ 0 := by
    intro hg0
    have hev : g.eval 0 = 0 := by rw [hg0, Polynomial.eval_zero]
    rw [eval_line_poly] at hev
    simp only [zero_smul, add_zero] at hev
    exact hqF hev
  let tval : {L // L ∈ C} → ℝ := fun x => r x.1 x.2 / (α x.1 x.2 + β x.1 x.2 * s)
  have ht_inj : Function.Injective tval := by
    intro x y hxy
    by_contra hne
    have hden1 := hden_nz x.1 x.2
    have hden2 := hden_nz y.1 y.2
    have hcross :
        r x.1 x.2 * (α y.1 y.2 + β y.1 y.2 * s) = r y.1 y.2 * (α x.1 x.2 + β x.1 x.2 * s) :=
      (div_eq_div_iff hden1 hden2).mp hxy
    let C1 : ℝ := r x.1 x.2 * β y.1 y.2 - r y.1 y.2 * β x.1 x.2
    let C0 : ℝ := r x.1 x.2 * α y.1 y.2 - r y.1 y.2 * α x.1 x.2
    have hlin : C1 * s + C0 = 0 := by
      dsimp [C1, C0]
      linarith
    by_cases hC1 : C1 = 0
    · have hC0 : C0 = 0 := by rw [hC1, zero_mul, zero_add] at hlin; exact hlin
      apply hne
      apply Subtype.ext
      ext p
      rw [hdesc x.1 x.2 p, hdesc y.1 y.2 p]
      have hrx := hr_nz x.1 x.2
      have hry := hr_nz y.1 y.2
      have hαeq : r x.1 x.2 * α y.1 y.2 = r y.1 y.2 * α x.1 x.2 := by dsimp [C0] at hC0; linarith
      have hβeq : r x.1 x.2 * β y.1 y.2 = r y.1 y.2 * β x.1 x.2 := by dsimp [C1] at hC1; linarith
      have hγeq : r x.1 x.2 * γ y.1 y.2 = r y.1 y.2 * γ x.1 x.2 := by
        have h1 : γ x.1 x.2 = r x.1 x.2 + α x.1 x.2 * q 0 + β x.1 x.2 * q 1 := by dsimp [r]; ring
        have h2 : γ y.1 y.2 = r y.1 y.2 + α y.1 y.2 * q 0 + β y.1 y.2 * q 1 := by dsimp [r]; ring
        rw [h1, h2]
        linear_combination q 0 * hαeq + q 1 * hβeq
      constructor
      · intro hp
        apply mul_left_cancel₀ hrx
        linear_combination r y.1 y.2 * hp + p 0 * hαeq + p 1 * hβeq - hγeq
      · intro hp
        apply mul_left_cancel₀ hry
        linear_combination r x.1 x.2 * hp - p 0 * hαeq - p 1 * hβeq + hγeq
    · apply hs2
      refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
        ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
      change -C0 / C1 = s
      field_simp [hC1]
      linarith
  let R : Finset ℝ := C.attach.image tval
  have hR_card : R.card = C.card := by
    rw [Finset.card_image_of_injective _ ht_inj, Finset.card_attach]
  have hR_sub : R.val ⊆ g.roots := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hg_nz, Polynomial.IsRoot, eval_line_poly]
    have hmem : q + tval x • v ∈ x.1 := by
      rw [hdesc x.1 x.2]
      have hden := hden_nz x.1 x.2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, tval, r]
      have hmul : (γ x.1 x.2 - α x.1 x.2 * q 0 - β x.1 x.2 * q 1) /
          (α x.1 x.2 + β x.1 x.2 * s) * (α x.1 x.2 + β x.1 x.2 * s) =
          γ x.1 x.2 - α x.1 x.2 * q 0 - β x.1 x.2 * q 1 := div_mul_cancel₀ _ hden
      linear_combination hmul
    exact hCvan x.1 x.2 _ hmem
  have hle : R.card ≤ g.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  exact hR_card ▸ hle.trans (natDegree_line_poly_le F q v)

lemma four_line_zero_nonzero_split {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) (F : MvPolynomial (Fin 2) ℝ) :
    (W.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) F = 0)).card +
      (W.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) F ≠ 0)).card = 4 := by
  let Z := W.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) F = 0)
  let NZ := W.filter (fun p => p ∈ L ∧ MvPolynomial.eval (fun i => p i) F ≠ 0)
  have hdisj : Disjoint Z NZ := by
    refine Finset.disjoint_left.mpr fun p hpZ hpNZ => ?_
    exact (Finset.mem_filter.mp hpNZ).2.2 (Finset.mem_filter.mp hpZ).2.2
  have hunion : Z ∪ NZ = W.filter (fun p => p ∈ L) := by
    ext p
    simp only [Z, NZ, Finset.mem_union, Finset.mem_filter]
    by_cases hp : MvPolynomial.eval (fun i => p i) F = 0 <;> tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, four_points_card hL]

/-- Cubic plane curve regime (`F.totalDegree = 3`), where every line in `B` is proper
(`∃ x ∈ L, eval x F ≠ 0`) and meets `W ∩ Z(F)` in *exactly* `3` points and `W \ Z(F)`
in *exactly* `1` point. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree = 3 →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ B.card →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        (∃ x ∈ L, MvPolynomial.eval (fun i => x i) F ≠ 0) ∧
        (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card = 3 ∧
        (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F ≠ 0)).card = 1) →
      ∃ φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²), (∀ x ∈ W, (φ (1, x)).1 ≠ 0) ∧
        let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
        ∃ T : Finset (W × W × W), ρ * (W.card : ℝ) ^ 2 ≤ T.card ∧
          (T : Set (W × W × W)).InjOn (fun e => line[ℝ, ψ (e.1 : ℝ²), ψ (e.2.1 : ℝ²)]) ∧
          (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ B ∧
            (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          ∃ h s : ℝ² → ℝˣ, (∀ x ∈ W, s (ψ x) ≠ 1) ∧
            let X (x : W) : ℝ × ℝ² := ((h (ψ x) : ℝ), (h (ψ x) : ℝ) • ψ x)
            ∀ e ∈ T, X e.2.2 = (1 - (s (ψ e.1) : ℝ)) • X e.1 + (s (ψ e.1) : ℝ) • X e.2.1

/-- Higher-degree plane curve regime (`4 ≤ F.totalDegree ≤ d`) on proper-intersection
four-point lines (`∃ x ∈ L, eval x F ≠ 0`). -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ B.card →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        (∃ x ∈ L, MvPolynomial.eval (fun i => x i) F ≠ 0) ∧
        3 ≤ (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card ∧
        (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card ≤ F.totalDegree) →
      ∃ φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²), (∀ x ∈ W, (φ (1, x)).1 ≠ 0) ∧
        let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
        ∃ T : Finset (W × W × W), ρ * (W.card : ℝ) ^ 2 ≤ T.card ∧
          (T : Set (W × W × W)).InjOn (fun e => line[ℝ, ψ (e.1 : ℝ²), ψ (e.2.1 : ℝ²)]) ∧
          (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ B ∧
            (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          ∃ h s : ℝ² → ℝˣ, (∀ x ∈ W, s (ψ x) ≠ 1) ∧
            let X (x : W) : ℝ × ℝ² := ((h (ψ x) : ℝ), (h (ψ x) : ℝ) • ψ x)
            ∀ e ∈ T, X e.2.2 = (1 - (s (ψ e.1) : ℝ)) • X e.1 + (s (ψ e.1) : ℝ) • X e.2.1

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.H2 := by
  intro hCubic hHigh d η hη
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨ρ₁, hρ₁, N₁, hN₁⟩ := hCubic (η / 2) hη2
  obtain ⟨ρ₂, hρ₂, N₂, hN₂⟩ := hHigh d (η / 2) hη2
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (2 * (d : ℝ) / η)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, max (max 1 N₃) (max N₁ N₂), ?_⟩
  intro W hWN hcap F hFne hFdeg B hB_card hB_mem
  have hW1 : (1 : ℝ) ≤ (W.card : ℝ) := by
    exact_mod_cast ((le_max_left 1 N₃).trans ((le_max_left _ _).trans hWN))
  have hWN₃ : (N₃ : ℝ) ≤ (W.card : ℝ) := by
    exact_mod_cast ((le_max_right 1 N₃).trans ((le_max_left _ _).trans hWN))
  have hWN₁ : N₁ ≤ W.card := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hWN)
  have hWN₂ : N₂ ≤ W.card := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hWN)
  have hd_lt : (d : ℝ) < (η / 2) * (W.card : ℝ) ^ 2 := by
    have hdiv : 2 * (d : ℝ) / η < (W.card : ℝ) := lt_of_lt_of_le hN₃ hWN₃
    have hmul : 2 * (d : ℝ) < (W.card : ℝ) * η := (div_lt_iff₀ hη).mp hdiv
    have hsq : (W.card : ℝ) ≤ (W.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  let B_proper := B.filter (fun L => ∃ x ∈ L, MvPolynomial.eval (fun i => x i) F ≠ 0)
  let B_cont := B.filter (fun L => ¬ ∃ x ∈ L, MvPolynomial.eval (fun i => x i) F ≠ 0)
  have hsplit : B_proper.card + B_cont.card = B.card := by
    have hdisj : Disjoint B_proper B_cont :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext L
    simp only [B_proper, B_cont, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hL, _⟩ | ⟨hL, _⟩) <;> exact hL
    · intro hL
      by_cases hp : ∃ x ∈ L, MvPolynomial.eval (fun i => x i) F ≠ 0
      · exact Or.inl ⟨hL, hp⟩
      · exact Or.inr ⟨hL, hp⟩
  have hcont_le : B_cont.card ≤ d := by
    refine (contained_lines_card_le_totalDegree hFne
      (fun L hL => (hB_mem L (Finset.mem_filter.mp hL).1).1)
      (fun L hL x hx => ?_)).trans hFdeg
    by_contra hnz
    exact (Finset.mem_filter.mp hL).2 ⟨x, hx, hnz⟩
  have hsplitR : (B_proper.card : ℝ) + (B_cont.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast hsplit
  have hcontR : (B_cont.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcont_le
  have hBp_lt : (η / 2) * (W.card : ℝ) ^ 2 < (B_proper.card : ℝ) := by
    linarith [hB_card, hsplitR, hcontR, hd_lt]
  have hBp_pos : 0 < B_proper.card := by
    have hposR : (0 : ℝ) < (B_proper.card : ℝ) := lt_trans (by positivity) hBp_lt
    exact_mod_cast hposR
  obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hBp_pos
  have hdeg_ge3 : 3 ≤ F.totalDegree := by
    obtain ⟨hL₀B, hL₀prop⟩ := Finset.mem_filter.mp hL₀
    exact (hB_mem L₀ hL₀B).2.trans
      (proper_line_zeros_card_le_totalDegree (hB_mem L₀ hL₀B).1 F hL₀prop)
  by_cases hdeg3 : F.totalDegree = 3
  · obtain ⟨φ, hw, T, hT_card, hT_inj, hT_mem, h, s, hs, hT_eq⟩ :=
      hN₁ W hWN₁ hcap F hFne hdeg3 B_proper hBp_lt.le fun L hL => by
        obtain ⟨hLB, hLprop⟩ := Finset.mem_filter.mp hL
        obtain ⟨hL4, hge3⟩ := hB_mem L hLB
        have hle3 : (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card ≤ 3 :=
          (proper_line_zeros_card_le_totalDegree hL4 F hLprop).trans hdeg3.le
        have heq3 : (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card = 3 := by
          omega
        have htot := four_line_zero_nonzero_split hL4 F
        exact ⟨hL4, hLprop, heq3, by omega⟩
    refine ⟨φ, hw, T, ?_, hT_inj, fun e he => ?_, h, s, hs, hT_eq⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left ρ₁ ρ₂) (sq_nonneg _)).trans hT_card
    · obtain ⟨h12, h13, h23, hBp, hcol⟩ := hT_mem e he
      exact ⟨h12, h13, h23, (Finset.mem_filter.mp hBp).1, hcol⟩
  · have hdeg4 : 4 ≤ F.totalDegree := by omega
    obtain ⟨φ, hw, T, hT_card, hT_inj, hT_mem, h, s, hs, hT_eq⟩ :=
      hN₂ W hWN₂ hcap F hFne hdeg4 hFdeg B_proper hBp_lt.le fun L hL => by
        obtain ⟨hLB, hLprop⟩ := Finset.mem_filter.mp hL
        obtain ⟨hL4, hge3⟩ := hB_mem L hLB
        exact ⟨hL4, hLprop, hge3, proper_line_zeros_card_le_totalDegree hL4 F hLprop⟩
    refine ⟨φ, hw, T, ?_, hT_inj, fun e he => ?_, h, s, hs, hT_eq⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_right ρ₁ ρ₂) (sq_nonneg _)).trans hT_card
    · obtain ⟨h12, h13, h23, hBp, hcol⟩ := hT_mem e he
      exact ⟨h12, h13, h23, (Finset.mem_filter.mp hBp).1, hcol⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R1
