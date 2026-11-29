import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Unimodular shear `x`-separation, explicit point-line duality, and parallel-slope dichotomy

Reduction `Erdos101.erdos_101.R2.H1.R1.H1.R4.H1.R1` of
`Erdos101.erdos_101.R2.H1.R1.H1.R4.H1` (extracting a nonzero bounded-degree plane curve
`F : MvPolynomial (Fin 2) ℝ` capturing `≥ 3` points on a positive-density subfamily of a
uniform linear-degree four-point-line core `(W, A)`).

Unconditionally proved inside this reduction:
1. **Unimodular shear `x`-general-position normalization (`exists_shear_x_sep`):**
   Choosing a shear parameter `c ∈ ℝ` outside the finite secant-slope set of `W × W`,
   the linear automorphism `p ↦ (p 0 + c * p 1, p 1)` maps `(W, A)` bijectively onto an
   `x`-separated five-free core `(W', A')` (`∀ p ∈ W', ∀ q ∈ W', p ≠ q → p 0 ≠ q 0`)
   preserving incidences, four-point-line membership, and minimum degree `τ * |W'|`.
2. **Explicit point-line duality (`dual_slope_intercept_of_x_sep`):**
   Because distinct points of `W'` have distinct `x`-coordinates, no four-point line of `W'`
   is vertical; every `L ∈ A'` is uniquely represented by a dual point `u = (m, b) ∈ ℝ²`
   via `p ∈ L ↔ p 1 = u 0 * p 0 + u 1`, producing a dual family `D : Finset ℝ²` with
   `D.card = A.card` and `(W'.filter (fun p => p 1 = u 0 * p 0 + u 1)).card = 4`.
3. **Parallel four-point-line packing cap (`parallel_class_card_le`):**
   Parallel lines `u 0 = m` partition their incident quadruples in `W'`, proving
   `4 * (D.filter (fun v => v 0 = m)).card ≤ W'.card` for every slope `m : ℝ`.
4. **Degree-preserving `MvPolynomial` shear pullback (`mvPoly_shear_pullback`):**
   Any nonzero curve `F'` of total degree `≤ d` on `W'` pulls back via
   `X 0 ↦ X 0 + C c * X 1` to a nonzero curve `F` of total degree `≤ d` on `W`.

Splitting the dual set `D` at slope-multiplicity threshold `(τ / 2) * |W'|` yields two
genuinely distinct dual-incidence regimes:
- `H1`: parallel-rich / grid-like dual configurations (`(τ / 2) * |W'| ≤ mult(u 0) ≤ |W'| / 4`,
  spanning at most `⌊2 / τ⌋` rich parallel pencils);
- `H2`: slope-dispersed Guth-Katz dual configurations (`mult(u 0) < (τ / 2) * |W'|` on every
  slope).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4
  (four_points_card line_through mem_line_iff_exists_comb)

lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma shear_inv_left (c : ℝ) (p : ℝ²) :
    (WithLp.toLp 2
      ![(WithLp.toLp 2 ![p 0 + c * p 1, p 1] : ℝ²) 0 + (-c) *
          (WithLp.toLp 2 ![p 0 + c * p 1, p 1] : ℝ²) 1,
        (WithLp.toLp 2 ![p 0 + c * p 1, p 1] : ℝ²) 1] : ℝ²) = p := by
  apply coords_eq <;> simp

lemma shear_injective (c : ℝ) :
    Function.Injective (fun p : ℝ² => (WithLp.toLp 2 ![p 0 + c * p 1, p 1] : ℝ²)) := by
  intro p q hpq
  have h := congrArg
    (fun z : ℝ² => (WithLp.toLp 2 ![z 0 + (-c) * z 1, z 1] : ℝ²)) hpq
  dsimp only at h
  rwa [shear_inv_left c p, shear_inv_left c q] at h

lemma shear_mem_line_iff (c : ℝ) {a b p : ℝ²} :
    let sh (x : ℝ²) : ℝ² := WithLp.toLp 2 ![x 0 + c * x 1, x 1]
    p ∈ line[ℝ, a, b] ↔ sh p ∈ line[ℝ, sh a, sh b] := by
  intro sh
  rw [mem_line_iff_exists_comb, mem_line_iff_exists_comb]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    (apply coords_eq <;> simp [sh, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
  · rintro ⟨t, ht⟩
    refine ⟨t, shear_injective c ?_⟩
    change sh p = sh ((1 - t) • a + t • b)
    rw [ht]
    (apply coords_eq <;> simp [sh, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring

lemma shear_nonCollinearFor (c : ℝ) {W : Finset ℝ²}
    (hcap : NonCollinearFor 5 (W : Set ℝ²)) :
    let sh (x : ℝ²) : ℝ² := WithLp.toLp 2 ![x 0 + c * x 1, x 1]
    NonCollinearFor 5 ((W.image sh : Finset ℝ²) : Set ℝ²) := by
  intro sh t ht hfin hcard hcol
  let unsh (x : ℝ²) : ℝ² := WithLp.toLp 2 ![x 0 + (-c) * x 1, x 1]
  let t' : Set ℝ² := unsh '' t
  have ht'_sub : t' ⊆ (W : Set ℝ²) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyW := ht hy
    rw [Finset.coe_image] at hyW
    obtain ⟨x, hxW, rfl⟩ := hyW
    dsimp only [sh, unsh]
    rw [shear_inv_left c x]
    exact hxW
  have ht'_fin : t'.Finite := hfin.image unsh
  have ht'_card : t'.ncard = 5 := by
    rw [Set.ncard_image_of_injective t (shear_injective (-c)), hcard]
  have ht'_col : Collinear ℝ t' := by
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
    obtain ⟨p0, v, hv⟩ := hcol
    refine ⟨unsh p0, unsh v, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := hv y hy
    refine ⟨r, ?_⟩
    apply coords_eq <;>
      simp [unsh, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  exact hcap t' ht'_sub ht'_fin ht'_card ht'_col

lemma exists_shear_x_sep (W : Finset ℝ²) :
    ∃ c : ℝ,
      let sh (x : ℝ²) : ℝ² := WithLp.toLp 2 ![x 0 + c * x 1, x 1]
      ∀ p ∈ W.image sh, ∀ q ∈ W.image sh, p ≠ q → p 0 ≠ q 0 := by
  let bad : Finset ℝ :=
    (W ×ˢ W).image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c, ?_⟩
  intro sh p' hp' q' hq' hne h0eq
  obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hp'
  obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp hq'
  have hpq_ne : p ≠ q := fun h => hne (congrArg sh h)
  simp only [sh, Matrix.cons_val_zero] at h0eq
  by_cases h1 : p 1 = q 1
  · apply hpq_ne
    apply coords_eq
    · rw [h1] at h0eq
      linarith
    · exact h1
  · have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    apply hc
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hpW, hqW⟩, ?_⟩
    field_simp [hsub]
    linarith

lemma parallel_class_card_le {W' D : Finset ℝ²}
    (hD4 : ∀ u ∈ D, (W'.filter (fun p => p 1 = u 0 * p 0 + u 1)).card = 4)
    (m : ℝ) :
    4 * (D.filter (fun v => v 0 = m)).card ≤ W'.card := by
  let Dm := D.filter (fun v => v 0 = m)
  let fib (u : ℝ²) : Finset ℝ² := W'.filter (fun p => p 1 = u 0 * p 0 + u 1)
  have hdisj : (Dm : Set ℝ²).PairwiseDisjoint fib := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
    have hm₁ : u₁ 0 = m := (Finset.mem_filter.mp hu₁).2
    have hm₂ : u₂ 0 = m := (Finset.mem_filter.mp hu₂).2
    have he₁ : p 1 = u₁ 0 * p 0 + u₁ 1 := (Finset.mem_filter.mp hp₁).2
    have he₂ : p 1 = u₂ 0 * p 0 + u₂ 1 := (Finset.mem_filter.mp hp₂).2
    apply coords_eq
    · exact hm₁.trans hm₂.symm
    · rw [hm₁] at he₁
      rw [hm₂] at he₂
      linarith
  have hsub : Dm.biUnion fib ⊆ W' := by
    intro p hp
    obtain ⟨u, _, hpu⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpu).1
  calc
    4 * Dm.card = ∑ _u ∈ Dm, 4 := by simp [Nat.mul_comm]
    _ = ∑ u ∈ Dm, (fib u).card :=
        Finset.sum_congr rfl fun u hu => (hD4 u (Finset.mem_filter.mp hu).1).symm
    _ = (Dm.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W'.card := Finset.card_le_card hsub

lemma totalDegree_pow_le_mul (g : MvPolynomial (Fin 2) ℝ) :
    ∀ k : ℕ, (g ^ k).totalDegree ≤ k * g.totalDegree
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, Nat.succ_mul]
      exact (MvPolynomial.totalDegree_mul (g ^ k) g).trans
        (Nat.add_le_add_right (totalDegree_pow_le_mul g k) _)

lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ)
    (d : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_cons_self a s)
    · exact ih fun i hi => hf i (Finset.mem_cons_of_mem hi)

lemma totalDegree_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

lemma mvPoly_shear_pullback (c : ℝ) {d : ℕ} {F' : MvPolynomial (Fin 2) ℝ}
    (hF' : F' ≠ 0) (hd : F'.totalDegree ≤ d) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ p : ℝ², MvPolynomial.eval (fun i => p i) F =
        MvPolynomial.eval
          (fun i => (WithLp.toLp 2 ![p 0 + c * p 1, p 1] : ℝ²) i) F' := by
  let u : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1]
  have heval_gen : ∀ (G : MvPolynomial (Fin 2) ℝ) (p : ℝ²),
      MvPolynomial.eval (fun i => p i) (MvPolynomial.eval₂Hom MvPolynomial.C u G) =
        MvPolynomial.eval
          (fun i => (WithLp.toLp 2 ![p 0 + c * p 1, p 1] : ℝ²) i) G := by
    intro G p
    induction G using MvPolynomial.induction_on with
    | C r => simp
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [map_add]
      rw [ih₁, ih₂]
    | mul_X g i ih =>
      simp only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      rw [ih]
      congr 1
      fin_cases i <;> simp [u]
  let F : MvPolynomial (Fin 2) ℝ := MvPolynomial.eval₂Hom MvPolynomial.C u F'
  have heval : ∀ p : ℝ², MvPolynomial.eval (fun i => p i) F =
      MvPolynomial.eval
        (fun i => (WithLp.toLp 2 ![p 0 + c * p 1, p 1] : ℝ²) i) F' :=
    heval_gen F'
  have hFne : F ≠ 0 := by
    have hy_ex : ∃ y : Fin 2 → ℝ, MvPolynomial.eval y F' ≠ 0 := by
      by_contra! hall
      apply hF'
      apply MvPolynomial.funext
      intro y
      rw [map_zero]
      exact hall y
    obtain ⟨y, hy⟩ := hy_ex
    let p : ℝ² := WithLp.toLp 2 ![y 0 - c * y 1, y 1]
    have hp_sh : (fun i => (WithLp.toLp 2 ![p 0 + c * p 1, p 1] : ℝ²) i) = y := by
      ext i
      fin_cases i <;> simp [p]
    intro h0
    apply hy
    rw [← hp_sh, ← heval p, h0, map_zero]
  have hu_deg : ∀ i : Fin 2, (u i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · dsimp [u]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp [MvPolynomial.totalDegree_X]
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · dsimp [u]
      simp [MvPolynomial.totalDegree_X]
  have hFdeg : F.totalDegree ≤ F'.totalDegree := by
    dsimp only [F]
    conv_lhs => rw [F'.as_sum]
    rw [map_sum]
    refine totalDegree_finset_sum_le F'.support _ F'.totalDegree fun m hm => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    have h1 : (MvPolynomial.C (F'.coeff m) * m.prod fun i e => u i ^ e).totalDegree ≤
        (m.prod fun i e => u i ^ e).totalDegree := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_C]
    have h2 : (m.prod fun i e => u i ^ e).totalDegree ≤
        ∑ i ∈ m.support, (u i ^ m i).totalDegree := by
      simpa [Finsupp.prod] using totalDegree_finset_prod_le m.support (fun i => u i ^ m i)
    have h3 : (∑ i ∈ m.support, (u i ^ m i).totalDegree) ≤ ∑ i ∈ m.support, m i := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        (u i ^ m i).totalDegree ≤ m i * (u i).totalDegree := totalDegree_pow_le_mul (u i) (m i)
        _ ≤ m i * 1 := Nat.mul_le_mul_left (m i) (hu_deg i)
        _ = m i := Nat.mul_one _
    have h4 : (∑ i ∈ m.support, m i) ≤ F'.totalDegree := by
      simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm
    exact h1.trans (h2.trans (h3.trans h4))
  exact ⟨F, hFne, hFdeg.trans hd, heval⟩

lemma dual_lines_of_x_sep {W' : Finset ℝ²}
    (hxsep : ∀ p ∈ W', ∀ q ∈ W', p ≠ q → p 0 ≠ q 0)
    {A' : Finset (AffineSubspace ℝ ℝ²)}
    (hA'4 : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (W' : Set ℝ²)) :
    ∃ D : Finset ℝ², D.card = A'.card ∧
      (∀ u ∈ D, (W'.filter (fun p => p 1 = u 0 * p 0 + u 1)).card = 4) ∧
      ∃ f : ℝ² → AffineSubspace ℝ ℝ²,
        (∀ u ∈ D, f u ∈ A' ∧
          ∀ p : ℝ², p ∈ f u ↔ p 1 = u 0 * p 0 + u 1) ∧
        Set.InjOn f (D : Set ℝ²) := by
  have hline_param : ∀ L ∈ A', ∃ u : ℝ²,
      ∀ p : ℝ², p ∈ L ↔ p 1 = u 0 * p 0 + u 1 := by
    intro L hLA'
    obtain ⟨⟨a, haW, b, hbW, hab, rfl⟩, _⟩ := hA'4 L hLA'
    have hxne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr (hxsep b hbW a haW hab.symm)
    let m : ℝ := (b 1 - a 1) / (b 0 - a 0)
    let k : ℝ := a 1 - m * a 0
    refine ⟨WithLp.toLp 2 ![m, k], fun p => ?_⟩
    rw [mem_line_iff_exists_comb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, k, m]
      field_simp [hxne]
      ring
    · intro hp
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      apply coords_eq
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hxne]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hm_def : (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) = m * (p 0 - a 0) := by
          dsimp [m]
          ring
        have hp_eq : p 1 = m * (p 0 - a 0) + a 1 := by
          dsimp [k] at hp
          linarith
        field_simp [hxne]
        dsimp [m] at hp_eq
        field_simp [hxne] at hp_eq
        linarith
  choose uOf huOf using hline_param
  let g : {L // L ∈ A'} → ℝ² := fun x => uOf x.1 x.2
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    ext p
    rw [huOf x.1 x.2 p, huOf y.1 y.2 p]
    change p 1 = (g x) 0 * p 0 + (g x) 1 ↔ p 1 = (g y) 0 * p 0 + (g y) 1
    rw [hxy]
  let D : Finset ℝ² := A'.attach.image g
  have hD_card : D.card = A'.card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach]
  have hpre : ∀ u ∈ D, ∃ x : {L // L ∈ A'}, g x = u := fun u hu => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨x, rfl⟩
  let f (u : ℝ²) : AffineSubspace ℝ ℝ² :=
    if hu : u ∈ D then (hpre u hu).choose.1 else ⊥
  have hf_spec : ∀ u ∈ D, f u ∈ A' ∧
      ∀ p : ℝ², p ∈ f u ↔ p 1 = u 0 * p 0 + u 1 := by
    intro u hu
    dsimp only [f]
    rw [dif_pos hu]
    let x := (hpre u hu).choose
    have hx : g x = u := (hpre u hu).choose_spec
    refine ⟨x.2, fun p => ?_⟩
    rw [huOf x.1 x.2 p]
    change p 1 = (g x) 0 * p 0 + (g x) 1 ↔ p 1 = u 0 * p 0 + u 1
    rw [hx]
  have hf_inj : Set.InjOn f (D : Set ℝ²) := by
    intro u₁ hu₁ u₂ hu₂ hfeq
    have s₁ := (hf_spec u₁ hu₁).2
    have s₂ := (hf_spec u₂ hu₂).2
    have h1 : (WithLp.toLp 2 ![1, u₁ 0 + u₁ 1] : ℝ²) ∈ f u₁ := by
      rw [s₁]; simp
    have h1' : (WithLp.toLp 2 ![1, u₁ 0 + u₁ 1] : ℝ²) ∈ f u₂ := hfeq ▸ h1
    have h0' : (WithLp.toLp 2 ![0, u₁ 1] : ℝ²) ∈ f u₁ := by
      rw [s₁]; simp
    have h0'' : (WithLp.toLp 2 ![0, u₁ 1] : ℝ²) ∈ f u₂ := hfeq ▸ h0'
    rw [s₂] at h1' h0''
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, mul_one] at h1' h0''
    apply coords_eq
    · linarith
    · exact h0''
  refine ⟨D, hD_card, ?_, f, hf_spec, hf_inj⟩
  intro u hu
  have hfilter : W'.filter (fun p => p 1 = u 0 * p 0 + u 1) =
      W'.filter (fun p => p ∈ f u) := by
    ext p
    simp only [Finset.mem_filter, (hf_spec u hu).2]
  rw [hfilter]
  exact four_points_card (hA'4 (f u) (hf_spec u hu).1)

/-- Curve concentration on `x`-separated dual four-point-line families whose slopes all lie
in parallel classes of size at least `(τ / 2) * |W|` (and at most `|W| / 4`). -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ W D : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q → p 0 ≠ q 0) →
      (τ / 2) * (W.card : ℝ) ^ 2 ≤ D.card →
      (∀ u ∈ D, (W.filter (fun p => p 1 = u 0 * p 0 + u 1)).card = 4) →
      (∀ m : ℝ, 4 * (D.filter (fun v => v 0 = m)).card ≤ W.card) →
      (∀ u ∈ D, (τ / 2) * (W.card : ℝ) ≤ (D.filter (fun v => v 0 = u 0)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∃ B ⊆ D, η * (W.card : ℝ) ^ 2 ≤ B.card ∧
          ∀ u ∈ B, 3 ≤ (W.filter
            (fun p => p 1 = u 0 * p 0 + u 1 ∧ eval (fun i => p i) F = 0)).card

/-- Curve concentration on `x`-separated slope-dispersed dual four-point-line families where
every parallel class has size strictly below `(τ / 2) * |W|`. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ W D : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q → p 0 ≠ q 0) →
      (τ / 2) * (W.card : ℝ) ^ 2 ≤ D.card →
      (∀ u ∈ D, (W.filter (fun p => p 1 = u 0 * p 0 + u 1)).card = 4) →
      (∀ u ∈ D, ((D.filter (fun v => v 0 = u 0)).card : ℝ) < (τ / 2) * (W.card : ℝ)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∃ B ⊆ D, η * (W.card : ℝ) ^ 2 ≤ B.card ∧
          ∀ u ∈ B, 3 ≤ (W.filter
            (fun p => p 1 = u 0 * p 0 + u 1 ∧ eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.H1 := by
  intro hRich hDisp τ hτ
  obtain ⟨d₁, η₁, hη₁, N₁, hN₁⟩ := hRich τ hτ
  obtain ⟨d₂, η₂, hη₂, N₂, hN₂⟩ := hDisp τ hτ
  refine ⟨max d₁ d₂, min η₁ η₂, lt_min hη₁ hη₂, max N₁ N₂, ?_⟩
  intro W hWN hcap A hA_card hA4 _hdeg
  obtain ⟨c, hxsep⟩ := exists_shear_x_sep W
  let sh (x : ℝ²) : ℝ² := WithLp.toLp 2 ![x 0 + c * x 1, x 1]
  let unsh (x : ℝ²) : ℝ² := WithLp.toLp 2 ![x 0 + (-c) * x 1, x 1]
  let W' : Finset ℝ² := W.image sh
  have hW'_card : W'.card = W.card := Finset.card_image_of_injective W (shear_injective c)
  have hcap' : NonCollinearFor 5 (W' : Set ℝ²) := shear_nonCollinearFor c hcap
  -- Map each 4-point line L ∈ A via chosen pair in W
  have hpairA : ∀ L ∈ A, ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ L = line[ℝ, a, b] := by
    intro L hLA
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := hA4 L hLA
    exact ⟨a, ha, b, hb, hab, rfl⟩
  choose aL haL bL hbL habL hLeq using hpairA
  let gL : {L // L ∈ A} → AffineSubspace ℝ ℝ² :=
    fun x => line[ℝ, sh (aL x.1 x.2), sh (bL x.1 x.2)]
  have hgL_mem_iff : ∀ (x : {L // L ∈ A}) (p : ℝ²), p ∈ x.1 ↔ sh p ∈ gL x := by
    intro x p
    conv_lhs => rw [hLeq x.1 x.2]
    exact shear_mem_line_iff c
  have hgL_inj : Function.Injective gL := by
    intro x y hxy
    apply Subtype.ext
    have ha_in : aL x.1 x.2 ∈ y.1 := by
      rw [hgL_mem_iff y, ← hxy]
      exact left_mem_affineSpan_pair ℝ _ _
    have hb_in : bL x.1 x.2 ∈ y.1 := by
      rw [hgL_mem_iff y, ← hxy]
      exact right_mem_affineSpan_pair ℝ _ _
    rw [hLeq x.1 x.2]
    exact line_through (hA4 y.1 y.2) ha_in hb_in (habL x.1 x.2)
  let A' : Finset (AffineSubspace ℝ ℝ²) := A.attach.image gL
  have hA'_card : A'.card = A.card := by
    rw [Finset.card_image_of_injective _ hgL_inj, Finset.card_attach]
  have hA'4 : ∀ L' ∈ A', L' ∈ linesWithPointsFor 4 (W' : Set ℝ²) := by
    intro L' hL'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hL'
    refine ⟨⟨sh (aL x.1 x.2), Finset.mem_image_of_mem sh (haL x.1 x.2),
      sh (bL x.1 x.2), Finset.mem_image_of_mem sh (hbL x.1 x.2),
      fun h => habL x.1 x.2 (shear_injective c h), rfl⟩, ?_⟩
    have hfilt : W'.filter (fun q => q ∈ gL x) = (W.filter (fun p => p ∈ x.1)).image sh := by
      ext q
      simp only [W', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hpW, rfl⟩, hpL⟩
        exact ⟨p, ⟨hpW, (hgL_mem_iff x p).mpr hpL⟩, rfl⟩
      · rintro ⟨p, ⟨hpW, hpL⟩, rfl⟩
        exact ⟨⟨p, hpW, rfl⟩, (hgL_mem_iff x p).mp hpL⟩
    have hset : ((W'.filter (fun q => q ∈ gL x) : Finset ℝ²) : Set ℝ²) =
        (gL x : Set ℝ²) ∩ (W' : Set ℝ²) := by
      ext q; simp [and_comm]
    rw [← hset, Set.ncard_coe_finset, hfilt,
      Finset.card_image_of_injective _ (shear_injective c)]
    exact four_points_card (hA4 x.1 x.2)
  obtain ⟨D, hD_card, hD4, fLine, hfLine_spec, hfLine_inj⟩ :=
    dual_lines_of_x_sep hxsep hA'4
  let D_rich := D.filter
    (fun u => (τ / 2) * (W'.card : ℝ) ≤ (D.filter (fun v => v 0 = u 0)).card)
  let D_disp := D.filter
    (fun u => ¬ ((τ / 2) * (W'.card : ℝ) ≤ (D.filter (fun v => v 0 = u 0)).card))
  have hD_split : D_rich.card + D_disp.card = D.card := by
    have hdisj : Disjoint D_rich D_disp :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext u
    simp only [D_rich, D_disp, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      by_cases hp : (τ / 2) * (W'.card : ℝ) ≤ (D.filter (fun v => v 0 = u 0)).card
      · exact Or.inl ⟨hu, hp⟩
      · exact Or.inr ⟨hu, hp⟩
  have hD_splitR : (D_rich.card : ℝ) + (D_disp.card : ℝ) = (A.card : ℝ) := by
    rw [← hA'_card, ← hD_card]
    exact_mod_cast hD_split
  -- Helper converting a curve F' and dual subset B0 ⊆ D back to (W, A)
  have finish : ∀ (d₀ : ℕ) (η₀ : ℝ), η₀ ≥ min η₁ η₂ → d₀ ≤ max d₁ d₂ →
      ∀ (F' : MvPolynomial (Fin 2) ℝ), F' ≠ 0 → F'.totalDegree ≤ d₀ →
      ∀ (B₀ : Finset ℝ²), B₀ ⊆ D → η₀ * (W'.card : ℝ) ^ 2 ≤ B₀.card →
      (∀ u ∈ B₀, 3 ≤ (W'.filter
        (fun q => q 1 = u 0 * q 0 + u 1 ∧ eval (fun i => q i) F' = 0)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ max d₁ d₂ ∧
        ∃ B ⊆ A, min η₁ η₂ * (W.card : ℝ) ^ 2 ≤ B.card ∧
          ∀ L ∈ B, 3 ≤ (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card := by
    intro d₀ η₀ hη₀ hd₀ F' hF'ne hF'deg B₀ hB₀D hB₀card hB₀tri
    obtain ⟨F, hFne, hFdeg, heval⟩ := mvPoly_shear_pullback c hF'ne (hF'deg.trans hd₀)
    have hbackA : ∀ u ∈ B₀, ∃ L ∈ A, ∀ p : ℝ², p ∈ L ↔ sh p ∈ fLine u := by
      intro u hu
      have hfA' : fLine u ∈ A' := (hfLine_spec u (hB₀D hu)).1
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hfA'
      refine ⟨x.1, x.2, fun p => ?_⟩
      rw [← hx]
      exact hgL_mem_iff x p
    choose Lback hLbackA hLback_mem using hbackA
    let bMap : {u // u ∈ B₀} → AffineSubspace ℝ ℝ² := fun z => Lback z.1 z.2
    have hbMap_inj : Function.Injective bMap := by
      intro z₁ z₂ hz
      apply Subtype.ext
      apply hfLine_inj (hB₀D z₁.2) (hB₀D z₂.2)
      ext q
      have hq : q = sh (unsh q) := by
        apply coords_eq <;> simp [sh, unsh]
      rw [hq, ← hLback_mem z₁.1 z₁.2 (unsh q), ← hLback_mem z₂.1 z₂.2 (unsh q)]
      change unsh q ∈ bMap z₁ ↔ unsh q ∈ bMap z₂
      rw [hz]
    let B : Finset (AffineSubspace ℝ ℝ²) := B₀.attach.image bMap
    have hB_sub : B ⊆ A := by
      intro L hL
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hL
      exact hLbackA z.1 z.2
    have hB_card : min η₁ η₂ * (W.card : ℝ) ^ 2 ≤ B.card := by
      rw [Finset.card_image_of_injective _ hbMap_inj, Finset.card_attach, ← hW'_card]
      exact (mul_le_mul_of_nonneg_right hη₀ (sq_nonneg _)).trans hB₀card
    refine ⟨F, hFne, hFdeg, B, hB_sub, hB_card, ?_⟩
    intro L hLB
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hLB
    have himg : (W.filter (fun p => p ∈ bMap z ∧ eval (fun i => p i) F = 0)).image sh =
        W'.filter (fun q => q 1 = z.1 0 * q 0 + z.1 1 ∧ eval (fun i => q i) F' = 0) := by
      ext q
      simp only [W', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hpW, hpL, hpF⟩, rfl⟩
        refine ⟨⟨p, hpW, rfl⟩, ?_, ?_⟩
        · rwa [← (hfLine_spec z.1 (hB₀D z.2)).2 (sh p), ← hLback_mem z.1 z.2 p]
        · rwa [← heval p]
      · rintro ⟨⟨p, hpW, rfl⟩, hqL, hqF⟩
        refine ⟨p, ⟨hpW, ?_, ?_⟩, rfl⟩
        · rwa [hLback_mem z.1 z.2 p, (hfLine_spec z.1 (hB₀D z.2)).2 (sh p)]
        · rwa [heval p]
    have hcard_eq : (W.filter (fun p => p ∈ bMap z ∧ eval (fun i => p i) F = 0)).card =
        (W'.filter (fun q => q 1 = z.1 0 * q 0 + z.1 1 ∧ eval (fun i => q i) F' = 0)).card := by
      rw [← himg, Finset.card_image_of_injective _ (shear_injective c)]
    rw [hcard_eq]
    exact hB₀tri z.1 z.2
  by_cases hrich_big : (τ / 2) * (W.card : ℝ) ^ 2 ≤ (D_rich.card : ℝ)
  · have hDrich_card : (τ / 2) * (W'.card : ℝ) ^ 2 ≤ (D_rich.card : ℝ) := by
      rwa [hW'_card]
    have hDrich_mult : ∀ u ∈ D_rich,
        (τ / 2) * (W'.card : ℝ) ≤ (D_rich.filter (fun v => v 0 = u 0)).card := by
      intro u hu
      have hu_in := (Finset.mem_filter.mp hu).2
      have hsame : D_rich.filter (fun v => v 0 = u 0) = D.filter (fun v => v 0 = u 0) := by
        ext v
        simp only [D_rich, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hvD, _⟩, hvu⟩; exact ⟨hvD, hvu⟩
        · rintro ⟨hvD, hvu⟩
          refine ⟨⟨hvD, ?_⟩, hvu⟩
          have hset : D.filter (fun w => w 0 = v 0) = D.filter (fun w => w 0 = u 0) := by
            ext w; simp [hvu]
          rwa [hset]
      rwa [hsame]
    obtain ⟨F', hF'ne, hF'deg, B₀, hB₀sub, hB₀card, hB₀tri⟩ :=
      hN₁ W' D_rich (hW'_card.symm ▸ (le_max_left N₁ N₂).trans hWN) hcap' hxsep
        hDrich_card
        (fun u hu => hD4 u (Finset.mem_filter.mp hu).1)
        (fun m => (Nat.mul_le_mul_left 4 (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ D)))).trans
          (parallel_class_card_le hD4 m))
        hDrich_mult
    exact finish d₁ η₁ (min_le_left η₁ η₂) (le_max_left d₁ d₂) F' hF'ne hF'deg
      B₀ (hB₀sub.trans (Finset.filter_subset _ D)) hB₀card hB₀tri
  · have hdisp_big : (τ / 2) * (W'.card : ℝ) ^ 2 ≤ (D_disp.card : ℝ) := by
      rw [hW'_card]
      linarith [hA_card, hD_splitR]
    have hDdisp_mult : ∀ u ∈ D_disp,
        ((D_disp.filter (fun v => v 0 = u 0)).card : ℝ) < (τ / 2) * (W'.card : ℝ) := by
      intro u hu
      have hlt : ((D.filter (fun v => v 0 = u 0)).card : ℝ) < (τ / 2) * (W'.card : ℝ) :=
        lt_of_not_ge (Finset.mem_filter.mp hu).2
      have hle : (D_disp.filter (fun v => v 0 = u 0)).card ≤
          (D.filter (fun v => v 0 = u 0)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ D))
      exact lt_of_le_of_lt (by exact_mod_cast hle) hlt
    obtain ⟨F', hF'ne, hF'deg, B₀, hB₀sub, hB₀card, hB₀tri⟩ :=
      hN₂ W' D_disp (hW'_card.symm ▸ (le_max_right N₁ N₂).trans hWN) hcap' hxsep
        hdisp_big
        (fun u hu => hD4 u (Finset.mem_filter.mp hu).1)
        hDdisp_mult
    exact finish d₂ η₂ (min_le_right η₁ η₂) (le_max_right d₁ d₂) F' hF'ne hF'deg
      B₀ (hB₀sub.trans (Finset.filter_subset _ D)) hB₀card hB₀tri

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R1
