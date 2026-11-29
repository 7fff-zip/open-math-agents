import OMAStatements.S_mo_140259
import Mathlib

/-! The sign-sum determinant reduction from Veronica Phan's MathOverflow answer
https://mathoverflow.net/a/515290 (credited there to Claude Opus 5).
The rows here are indexed by nodes and columns by powers: the transpose of the
matrix in the answer. The positivity proof below uses an elementary affine-factor
expansion and an Euler limit instead of infinite Cauchy–Binet and Toeplitz classification. -/
namespace Hermes140259
noncomputable section
open Finset Matrix

def weight {n : ℕ} (μ : Fin n → ℝ) (x : ℝ) : ℝ := (∏ i, (μ i + x)) * (2 : ℝ)^x

def folded {n : ℕ} (μ γ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => weight μ (γ i) * (γ i)^(j : ℕ) + weight μ (-γ i) * (-γ i)^(j : ℕ)

lemma single_sign_term {n : ℕ} (μ z : Fin n → ℝ) :
    (∏ i, ∏ j ∈ univ.filter (fun j => j < i), (z i - z j)) *
      (∏ i, ∏ j, (μ i + z j)) * (2 : ℝ)^(∑ i, z i) =
      (Matrix.of fun i j : Fin n => weight μ (z i) * (z i)^(j : ℕ)).det := by
  have hv : (∏ i, ∏ j ∈ univ.filter (fun j => j < i), (z i - z j)) = (vandermonde z).det := by
    rw [det_vandermonde]; exact prod_comm' fun i j => by simp
  change _ = (Matrix.of fun i j => weight μ (z i) * vandermonde z i j).det
  rw [det_mul_column, hv, Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2),
    prod_comm (f := fun i j => μ i + z j)]
  simp only [weight, prod_mul_distrib]; ring

/-- The exact finite sum in the catalogue is one determinant, for arbitrary coordinates. -/
theorem sign_sum_eq_det {n : ℕ} (μ γ : Fin n → ℝ) :
    let s : Bool → ℝ := fun b => if b then 1 else -1
    (∑ v : Fin n → Bool,
      (∏ i : Fin n, ∏ j ∈ univ.filter (fun j => j < i), (s (v i) * γ i - s (v j) * γ j)) *
        (∏ i : Fin n, ∏ j : Fin n, (μ i + s (v j) * γ j)) *
        (2 : ℝ) ^ (∑ j : Fin n, s (v j) * γ j)) = (folded μ γ).det := by
  classical
  intro s
  let g (i : Fin n) (b : Bool) (j : Fin n) := weight μ (s b * γ i) * (s b * γ i)^(j : ℕ)
  have hsum : (Matrix.of fun i => ∑ b : Bool, g i b).det =
      ∑ v : Fin n → Bool, (Matrix.of fun i => g i (v i)).det :=
    Matrix.detRowAlternating.toMultilinearMap.map_sum g
  calc
    _ = ∑ v : Fin n → Bool, (Matrix.of fun i => g i (v i)).det :=
      sum_congr rfl fun v _ => single_sign_term μ (fun i => s (v i) * γ i)
    _ = _ := by
      rw [← hsum]; congr 1; ext i j; simp [folded, g, s]

end
end Hermes140259

theorem Hermes140259.catalogue_of_folded_pos (h : ∀ (n : ℕ), 2 ≤ n → ∀ μ γ : Fin n → ℝ,
    (∀ i, 0 < μ i) → (∀ i, 0 < γ i) → StrictMono γ → Function.Injective μ →
    (∀ i j, μ i ≠ γ j) → 0 < (Hermes140259.folded μ γ).det) :
    type_of% @OMA.S_mo_140259.main := by
  intro n hn μ γ hμ hγ hm hi hd
  exact lt_of_lt_of_eq (h n hn μ γ hμ hγ hm hi hd) (Hermes140259.sign_sum_eq_det μ γ).symm


/-! Positivity of the generalized Vandermonde determinant, by adjacent row elimination.
The exponents in each lower-dimensional summand are in disjoint successive intervals. -/
namespace Hermes140259
noncomputable section
open Matrix Finset

/-- Rows are indexed by exponents, columns by positive nodes. -/
def powerRows {n : ℕ} (x : Fin n → ℝ) (d : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x j ^ d i

private def lowerDiff {n : ℕ} (c : Fin n → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) -
    Fin.cases 0 (fun q => if q.castSucc = j then c q else 0) i

private lemma lowerDiff_det {n : ℕ} (c : Fin n → ℝ) : (lowerDiff c).det = 1 := by
  rw [det_of_isLowerTriangular]
  · convert Finset.prod_const_one (s := (univ : Finset (Fin (n+1)))) (M := ℝ) using 1
    apply prod_congr rfl; intro i _
    cases i using Fin.cases with
    | zero => simp [lowerDiff]
    | succ i => simp [lowerDiff, ne_of_lt i.castSucc_lt_succ]
  · intro i j hij
    change i < j at hij
    cases i using Fin.cases with
    | zero => simp [lowerDiff, ne_of_lt hij]
    | succ i => simp [lowerDiff, ne_of_lt hij, ne_of_lt (i.castSucc_lt_succ.trans hij)]

private lemma lowerDiff_mul_zero {n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (j : Fin (n+1)) : (lowerDiff c * A) 0 j = A 0 j := by
  classical
  simp [mul_apply, lowerDiff, ite_mul]

private lemma lowerDiff_mul_succ {n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin n) (j : Fin (n+1)) : (lowerDiff c * A) i.succ j = A i.succ j - c i * A i.castSucc j := by
  classical
  simp [mul_apply, lowerDiff, sub_mul, ite_mul, sum_sub_distrib]

/-- Every square generalized Vandermonde determinant on increasing positive nodes with
strictly increasing nonnegative integer exponents is strictly positive. -/
theorem powerRows_pos {n : ℕ} (x : Fin n → ℝ) (d : Fin n → ℕ)
    (hx : ∀ j, 0 < x j) (hx' : StrictMono x) (hd : StrictMono d) : 0 < (powerRows x d).det := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let I (i : Fin n) := Ico (d i.castSucc) (d i.succ)
    let c (i : Fin n) := x 0 ^ (d i.succ - d i.castSucc)
    let B := lowerDiff c * powerRows x d
    have hB : B.det = (powerRows x d).det := by simp [B, det_mul, lowerDiff_det]
    have hab (i : Fin n) : d i.castSucc < d i.succ := hd i.castSucc_lt_succ
    have hentry (i : Fin n) (j : Fin (n+1)) : B i.succ j =
        (x j - x 0) * ∑ k ∈ I i, x j ^ k * x 0 ^ (d i.succ - 1 - k) := by
      rw [show B i.succ j = _ from lowerDiff_mul_succ c (powerRows x d) i j]
      simp only [powerRows, of_apply, c, I, mul_geom_sum₂_Ico _ _ (hab i).le]
      ring
    have hfirst (i : Fin n) : B i.succ 0 = 0 := by simp [hentry]
    have hexp : B.det = x 0 ^ d 0 * (B.submatrix Fin.succ Fin.succ).det := by
      have h00 : B 0 0 = x 0 ^ d 0 := lowerDiff_mul_zero c (powerRows x d) 0
      rw [det_succ_column_zero, Fin.sum_univ_succ]; simp [hfirst, h00]
    let g (i : Fin n) (k : ℕ) (j : Fin n) := x 0 ^ (d i.succ - 1 - k) * x j.succ ^ k
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i => ∑ k ∈ I i, g i k
    have hfac : (B.submatrix Fin.succ Fin.succ).det = (∏ j : Fin n, (x j.succ - x 0)) * S.det := by
      rw [← det_mul_row]; congr 1; ext i j
      simp only [submatrix_apply, hentry, S, of_apply, Finset.sum_apply, g]
      congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _
    have hsum : S.det = ∑ r ∈ Fintype.piFinset I, (Matrix.of fun i => g i (r i)).det :=
      Matrix.detRowAlternating.toMultilinearMap.map_sum_finset g I
    have hS : 0 < S.det := by
      rw [hsum]
      apply Finset.sum_pos
      · intro r hr
        have hr' := Fintype.mem_piFinset.mp hr
        have hmono : StrictMono r := by
          intro i j hij
          have hi := (mem_Ico.mp (hr' i)).2
          have hj := (mem_Ico.mp (hr' j)).1
          exact hi.trans_le ((hd.monotone (show i.succ ≤ j.castSucc by exact hij)).trans hj)
        change 0 < (Matrix.of fun i j => x 0 ^ (d i.succ - 1 - r i) *
          powerRows (fun j : Fin n => x j.succ) r i j).det
        rw [det_mul_column]
        exact mul_pos (prod_pos fun _ _ => pow_pos (hx 0) _) (ih _ _ (fun j => hx j.succ)
          (hx'.comp (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)) hmono)
      · exact ⟨fun i => d i.castSucc, Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr ⟨le_rfl, hab i⟩⟩
    rw [← hB, hexp, hfac]
    exact mul_pos (pow_pos (hx 0) _) (mul_pos (prod_pos fun j _ => sub_pos.mpr (hx' j.succ_pos)) hS)

end
end Hermes140259

namespace Hermes140259
noncomputable section
open Matrix Finset Filter Topology

/-- Transposed folded evaluation matrix with arbitrary nonnegative integer exponents. -/
def entry (w : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := w x * x^k + w (-x) * (-x)^k

def foldRows {n : ℕ} (w : ℝ → ℝ) (x : Fin n → ℝ) (d : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => entry w (d i) (x j)

def Good {n : ℕ} (w : ℝ → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ d : Fin n → ℕ, StrictMono d → 0 ≤ (foldRows w x d).det

def inc (v : Bool) : ℕ := if v then 1 else 0

def factor (a b : ℝ) (v : Bool) := if v then b else a

/-- A linear factor acts by two adjacent exponent choices independently in each row. -/
lemma affine_expand {n : ℕ} (w : ℝ → ℝ) (x : Fin n → ℝ) (d : Fin n → ℕ) (a b : ℝ) :
    (foldRows (fun z => (a + b*z) * w z) x d).det = ∑ v : Fin n → Bool,
      (∏ i, factor a b (v i)) * (foldRows w x (fun i => d i + inc (v i))).det := by
  classical
  let g (i : Fin n) (v : Bool) (j : Fin n) := factor a b v * entry w (d i + inc v) (x j)
  have h : foldRows (fun z => (a + b*z) * w z) x d = Matrix.of fun i => ∑ v : Bool, g i v := by
    ext i j; simp [foldRows, entry, g, factor, inc, pow_succ]; ring
  have hsum : (Matrix.of fun i => ∑ v : Bool, g i v).det =
      ∑ v : Fin n → Bool, (Matrix.of fun i => g i (v i)).det :=
    Matrix.detRowAlternating.toMultilinearMap.map_sum g
  rw [h, hsum]; apply sum_congr rfl; intro v _
  exact det_mul_column (fun i => factor a b (v i)) (foldRows w x (fun i => d i + inc (v i)))

lemma good_monotone {n : ℕ} {w : ℝ → ℝ} {x : Fin n → ℝ} (hw : Good w x)
    {d : Fin n → ℕ} (hd : Monotone d) : 0 ≤ (foldRows w x d).det := by
  classical
  by_cases hi : Function.Injective d
  · exact hw d (hd.strictMono_of_injective hi)
  · obtain ⟨i, j, he, hne⟩ : ∃ i j, d i = d j ∧ i ≠ j := by simpa [Function.Injective] using hi
    rw [det_zero_of_row_eq hne (by funext k; simp [foldRows, he])]

lemma affine_term_nonneg {n : ℕ} {w : ℝ → ℝ} {x : Fin n → ℝ} {d : Fin n → ℕ}
    (hw : Good w x) (hd : StrictMono d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : Fin n → Bool) :
    0 ≤ (∏ i, factor a b (v i)) * (foldRows w x (fun i => d i + inc (v i))).det := by
  apply mul_nonneg (prod_nonneg fun i _ => by cases v i <;> simp [factor, ha, hb])
  apply good_monotone hw
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · have hlt := hd hij
    have h1 : inc (v i) ≤ 1 := by cases v i <;> decide
    change d i + inc (v i) ≤ d j + inc (v j); omega
  · rfl

lemma good_affine {n : ℕ} {w : ℝ → ℝ} {x : Fin n → ℝ} (hw : Good w x) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Good (fun z => (a+b*z)*w z) x := by
  intro d hd; rw [affine_expand]; exact sum_nonneg fun v _ => affine_term_nonneg hw hd ha hb v

lemma affine_branch_le {n : ℕ} {w : ℝ → ℝ} {x : Fin n → ℝ} {d : Fin n → ℕ}
    (hw : Good w x) (hd : StrictMono d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : Fin n → Bool) :
    (∏ i, factor a b (v i)) * (foldRows w x (fun i => d i + inc (v i))).det ≤
      (foldRows (fun z => (a+b*z)*w z) x d).det := by
  rw [affine_expand]; exact single_le_sum (fun r _ => affine_term_nonneg hw hd ha hb r) (mem_univ v)

lemma fold_one {n : ℕ} (x : Fin n → ℝ) (d : Fin n → ℕ) :
    (foldRows (fun _ => 1) x d).det =
      (∏ i, if Even (d i) then (2:ℝ) else 0) * (powerRows x d).det := by
  classical
  rw [← det_mul_column]; congr 1; ext i j
  by_cases h : Even (d i)
  · simp [foldRows, powerRows, entry, h, h.neg_pow, two_mul]
  · simp [foldRows, powerRows, entry, h, (Nat.not_even_iff_odd.mp h).neg_pow]

lemma good_one {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hm : StrictMono x) :
    Good (fun _ => 1) x := by
  intro d hd
  rw [fold_one]; exact mul_nonneg (prod_nonneg fun i _ => by split <;> norm_num) (powerRows_pos x d hx hm hd).le

/-- After t linear factors, row i needs just i + (i-t) as its witness exponent. -/
def stairs {n : ℕ} (t : ℕ) (i : Fin n) : ℕ := i.val + (i.val - t)

lemma stairs_incr {n : ℕ} (t : ℕ) : StrictMono (stairs (n := n) t) := by
  intro i j h; change i.val < j.val at h; unfold stairs; omega

/-- Positivity survives at each stage: from t+1 to t, shift precisely the rows i>t. -/
lemma poly_pos {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hm : StrictMono x)
    (m : ℕ) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    Good (fun z => ∏ i, (a i + z)) x ∧
    0 < (foldRows (fun z => ∏ i, (a i + z)) x (stairs m)).det := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, prod_empty, fold_one]; refine ⟨good_one x hx hm, mul_pos ?_ ?_⟩
    · apply prod_pos; intro i _; have h : Even (stairs 0 i) := ⟨i.val, by simp [stairs]⟩; simp [h]
    · exact powerRows_pos _ _ hx hm (stairs_incr 0)
  | succ m ih =>
    let w (z : ℝ) := ∏ i : Fin m, (a i.castSucc + z)
    obtain ⟨hw, hp⟩ := ih (fun i => a i.castSucc) (fun i => ha i.castSucc)
    change Good w x at hw; change 0 < (foldRows w x (stairs m)).det at hp
    have hw' : (fun z => ∏ i, (a i + z)) = (fun z => (a (Fin.last m) + 1*z) * w z) := by
      funext z; simp [w, Fin.prod_univ_castSucc, mul_comm]
    rw [hw']; refine ⟨good_affine hw (ha _).le zero_le_one, ?_⟩
    let v (i : Fin n) : Bool := decide (m < i.val)
    have hs : (fun i : Fin n => stairs (m+1) i + inc (v i)) = stairs m := by
      funext i; by_cases h : m < i.val <;> simp [stairs, inc, v, h] <;> omega
    have h := affine_branch_le hw (stairs_incr (m+1)) (ha (Fin.last m)).le zero_le_one v
    rw [hs] at h
    refine lt_of_lt_of_le (mul_pos (prod_pos fun i _ => ?_) hp) h
    cases v i <;> simp [factor, ha]

lemma binomial_bound {n : ℕ} {w : ℝ → ℝ} {x : Fin n → ℝ} (hw : Good w x) (b : ℝ) (hb : 0 ≤ b)
    (m : ℕ) : Good (fun z => (1+b*z)^m * w z) x ∧
    ∀ d, StrictMono d → (foldRows w x d).det ≤ (foldRows (fun z => (1+b*z)^m * w z) x d).det := by
  induction m with
  | zero => simpa using And.intro hw (fun (d : Fin n → ℕ) (_ : StrictMono d) => le_refl (foldRows w x d).det)
  | succ m ih =>
    obtain ⟨hm, hl⟩ := ih
    have hfun : (fun z => (1+b*z)^(m+1) * w z) = (fun z => (1+b*z)*((1+b*z)^m*w z)) := by
      funext z; rw [pow_succ']; ring
    rw [hfun]; refine ⟨good_affine hm zero_le_one hb, ?_⟩
    intro d hd; apply (hl d hd).trans
    simpa [factor, inc] using affine_branch_le hm hd zero_le_one hb (fun _ => false)

lemma exp_bound {n : ℕ} {w : ℝ → ℝ} {x : Fin n → ℝ} (hw : Good w x) (c : ℝ) (hc : 0 ≤ c)
    (d : Fin n → ℕ) (hd : StrictMono d) :
    (foldRows w x d).det ≤ (foldRows (fun z => Real.exp (c*z) * w z) x d).det := by
  let u (m : ℕ) (z : ℝ) := (1 + c / (m : ℝ) * z)^m * w z
  have conv (z : ℝ) : Tendsto (fun m => u m z) atTop (𝓝 (Real.exp (c*z) * w z)) := by
    simpa [u, div_mul_eq_mul_div] using (Real.tendsto_one_add_div_pow_exp (c*z)).mul_const (w z)
  have hM : Tendsto (fun m => foldRows (u m) x d) atTop (𝓝 (foldRows (fun z => Real.exp (c*z) * w z) x d)) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    exact ((conv (x j)).mul_const _).add ((conv (-x j)).mul_const _)
  apply ge_of_tendsto (continuous_id.matrix_det.continuousAt.tendsto.comp hM)
  exact Filter.Eventually.of_forall fun m => (binomial_bound hw (c / (m:ℝ)) (div_nonneg hc m.cast_nonneg) m).2 d hd

/-- The degree-n polynomial already supplies a strict lower bound, independent of the exponential approximation. -/
theorem folded_pos {n : ℕ} (μ γ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) (hγ : ∀ i, 0 < γ i)
    (hm : StrictMono γ) : 0 < (folded μ γ).det := by
  obtain ⟨hw, hp⟩ := poly_pos γ hγ hm n μ hμ
  have hs : stairs n = (fun i : Fin n => i.val) := by funext i; simp [stairs, Nat.sub_eq_zero_of_le i.isLt.le]
  rw [hs] at hp
  have h := hp.trans_le (exp_bound hw (Real.log 2) (Real.log_nonneg (by norm_num)) _ (fun _ _ h => h))
  have hT : (folded μ γ).transpose = foldRows (fun z => Real.exp (Real.log 2 * z) * ∏ i, (μ i + z)) γ Fin.val := by
    ext i j; simp only [folded, foldRows, entry, weight, transpose_apply, of_apply, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]; ring
  rw [← det_transpose, hT]; exact h

end
end Hermes140259

theorem OMA.solution : type_of% @OMA.S_mo_140259.main := by
  apply Hermes140259.catalogue_of_folded_pos
  intro n _ μ γ hμ hγ hm _ _
  exact Hermes140259.folded_pos μ γ hμ hγ hm
