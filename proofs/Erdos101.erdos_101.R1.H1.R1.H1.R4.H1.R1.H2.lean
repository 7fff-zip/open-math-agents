import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R1
import Mathlib

/-! A singular sample forces mass on a hyperplane (union bound over the rows).
Suppose every hyperplane `∑ w_j y_j = 0` with `w ≠ 0` holds fewer than `(α/n) N` of the
vectors `v x` (n = card I, N = card X). If the sample matrix of `u : I → X` is singular,
some row `i` lies in the span of the other rows: take `c ≠ 0` with `c ᵥ* M = 0` and `c i ≠ 0`.
The normal `hyp v i u` is a kernel vector of the matrix with row `i` set to zero, so it only
depends on `u` away from `i` and kills every other row, hence also row `i`.
For a fixed `i`, the involution `(u, x) ↦ (update u i x, u i)` gives
`N * card {u | hyp v i u ⬝ v (u i) = 0} = ∑_u card {x | hyp v i u ⬝ v x = 0} < N^n (α/n) N`.
Summing over the `n` rows gives fewer than `α N^n` singular samples, a contradiction. -/

namespace SingularSample

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- A kernel vector of a singular matrix (zero otherwise). -/
noncomputable def kerVec (M : Matrix I I ℝ) : I → ℝ :=
  if h : M.det = 0 then Classical.choose (Matrix.exists_mulVec_eq_zero_iff.mpr h) else 0

theorem kerVec_spec (M : Matrix I I ℝ) (h : M.det = 0) :
    kerVec M ≠ 0 ∧ M.mulVec (kerVec M) = 0 := by
  unfold kerVec
  rw [dif_pos h]
  exact Classical.choose_spec (Matrix.exists_mulVec_eq_zero_iff.mpr h)

/-- The normal of a hyperplane through all rows of the sample `u` except row `i`. -/
noncomputable def hyp (v : X → I → ℝ) (i : I) (u : I → X) : I → ℝ :=
  kerVec (Matrix.updateRow (Matrix.of (fun k => v (u k))) i 0)

theorem hyp_det (v : X → I → ℝ) (i : I) (u : I → X) :
    (Matrix.updateRow (Matrix.of (fun k => v (u k))) i 0).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp)

theorem hyp_ne (v : X → I → ℝ) (i : I) (u : I → X) : hyp v i u ≠ 0 :=
  (kerVec_spec _ (hyp_det v i u)).1

theorem hyp_orth (v : X → I → ℝ) (i : I) (u : I → X) (k : I) (hk : k ≠ i) :
    ∑ j, hyp v i u j * v (u k) j = 0 := by
  have h := congrFun (kerVec_spec _ (hyp_det v i u)).2 k
  simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hk, Matrix.of_apply,
    Pi.zero_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem hyp_update (v : X → I → ℝ) (i : I) (u : I → X) (x : X) :
    hyp v i (Function.update u i x) = hyp v i u := by
  unfold hyp
  congr 1
  ext k j
  by_cases hk : k = i
  · subst hk; simp
  · simp [Matrix.updateRow_ne hk, Function.update_of_ne hk]

theorem exists_row (v : X → I → ℝ) (u : I → X) (h : (Matrix.of (fun k => v (u k))).det = 0) :
    ∃ i, ∑ j, hyp v i u j * v (u i) j = 0 := by
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  refine ⟨i, ?_⟩
  have hcol : ∀ j, ∑ k, c k * v (u k) j = 0 := fun j => by
    have := congrFun hcM j
    simpa [Matrix.vecMul, dotProduct] using this
  have h1 : ∑ k, c k * ∑ j, hyp v i u j * v (u k) j = 0 := by
    calc ∑ k, c k * ∑ j, hyp v i u j * v (u k) j
        = ∑ j, hyp v i u j * ∑ k, c k * v (u k) j := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
      _ = 0 := by simp [hcol]
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [hyp_orth v i u k hk, mul_zero])
    (by simp)] at h1
  exact (mul_eq_zero.mp h1).resolve_left hi

theorem count_row (v : X → I → ℝ) (i : I) :
    Fintype.card X * (Finset.univ.filter (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card =
      ∑ u : I → X, (Finset.univ.filter (fun x : X => ∑ j, hyp v i u j * v x j = 0)).card := by
  classical
  let φ : (I → X) × X → (I → X) × X := fun p => (Function.update p.1 i p.2, p.1 i)
  have hφ : Function.Involutive φ := by
    rintro ⟨u, x⟩
    simp [φ]
  have key : ∑ p : (I → X) × X, (if ∑ j, hyp v i p.1 j * v p.2 j = 0 then 1 else 0 : ℕ)
      = ∑ p : (I → X) × X, (if ∑ j, hyp v i p.1 j * v (p.1 i) j = 0 then 1 else 0 : ℕ) := by
    refine Fintype.sum_equiv (hφ.toPerm φ) _ _ (fun p => ?_)
    simp [φ, hyp_update]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at key
  rw [Finset.card_filter, Finset.mul_sum]
  simp only [Finset.card_filter]
  rw [key]

end SingularSample

open SingularSample in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R1.H2 := by
  intro I X _ _ _ _ v α hα hsing
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hn : 0 < Fintype.card I := Fintype.card_pos
  have hnR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  have i0 : I := Classical.arbitrary I
  rcases (Fintype.card X).eq_zero_or_pos with hN | hN
  · have h := hcon (fun _ => 1) (Function.ne_iff.mpr ⟨i0, one_ne_zero⟩)
    rw [hN, Nat.cast_zero, mul_zero] at h
    exact absurd h (not_lt.mpr (Nat.cast_nonneg _))
  have hNR : (0 : ℝ) < Fintype.card X := by exact_mod_cast hN
  have : Nonempty X := Fintype.card_pos_iff.mp hN
  set n := Fintype.card I with hn_def
  set N := Fintype.card X with hN_def
  -- one row
  have hrow : ∀ i : I, ((Finset.univ.filter
      (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) <
        α / n * (N : ℝ) ^ n := by
    intro i
    have hc := count_row v i
    have hcR : (N : ℝ) * ((Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) =
        ∑ u : I → X, ((Finset.univ.filter (fun x : X => ∑ j, hyp v i u j * v x j = 0)).card : ℝ) := by
      exact_mod_cast hc
    have hlt : ∑ u : I → X, ((Finset.univ.filter
        (fun x : X => ∑ j, hyp v i u j * v x j = 0)).card : ℝ) <
        ∑ _u : I → X, α / n * N :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun u _ => hcon (hyp v i u) (hyp_ne v i u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul] at hlt
    push_cast at hlt
    have : (N : ℝ) * ((Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) <
        (N : ℝ) * (α / n * (N : ℝ) ^ n) := by
      rw [hcR]; linarith
    exact lt_of_mul_lt_mul_left this hNR.le
  -- cover
  have hcover : (Finset.univ.filter (fun u : I → X => (Matrix.of (fun i => v (u i))).det = 0)) ⊆
      Finset.univ.biUnion (fun i => Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)) := by
    intro u hu
    obtain ⟨i, hi⟩ := exists_row v u (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hle : ((Finset.univ.filter (fun u : I → X => (Matrix.of (fun i => v (u i))).det = 0)).card : ℝ)
      ≤ ∑ i : I, ((Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hlt2 : ∑ i : I, ((Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) <
      ∑ _i : I, α / n * (N : ℝ) ^ n :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hrow i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt2
  have heq : (n : ℝ) * (α / n * (N : ℝ) ^ n) = α * (N : ℝ) ^ n := by
    field_simp
  linarith
