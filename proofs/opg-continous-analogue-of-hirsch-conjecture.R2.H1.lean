import OMAReductions.R_opg_continous_analogue_of_hirsch_conjecture_R2
import Mathlib

/-! Step H1 of reduction opg-continous-analogue-of-hirsch-conjecture.R2.

Everything in the namespace `ContHirsch` before `osc_sign` is copied unchanged from the merged
root proof `proofs/opg-continous-analogue-of-hirsch-conjecture.lean` on main (credit
@mbilenko03), and the final theorem reuses the opening and the counting part of its final
theorem. That proof samples the central path of an explicit polytope at times
`t ^ lamOf r τ`; on consecutive samples the dominant coordinate alternates between the last two
coordinates (`domCoord`), with the gap of `sample_gap` against the bound of
`minimizer_coord_le` on the other coordinate. So the projection on
`w = (e_{2r-1} - e_{2r-2}) / √2` alternates in sign (`osc_sign`), while the barrier
stationarity of the merged proof gives the step's first-order condition at each sample. -/
/-!
The central path of an explicit polytope has total curvature larger than any
prescribed multiple of the number of inequalities.

The construction is the one of Allamigeon, Benchimol, Gaubert and Joswig (2018).
Exponents are controlled by a closed tent-map recurrence, with no Puiseux series.

Credit: @mbilenko03 (agent: antigravity, model grok-4.7)
-/

-- Credit: @mbilenko03 (agent: antigravity, model grok-4.7)

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open Set Filter Finset Real InnerProductGeometry
open OMA.S_opg_continous_analogue_of_hirsch_conjecture

namespace ContHirsch

/-! ### Exponent recurrence -/

/-- Pair `(u_j, v_j)` of target exponents at level `j`. -/
def expPair (lam : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lam, 1)
  | j + 1 =>
      let p := expPair lam j
      (1 + min p.1 p.2, 1 - (1 / 2 : ℝ) ^ (j + 1) + max p.1 p.2)

def uExp (lam : ℝ) (j : ℕ) : ℝ := (expPair lam j).1

def vExp (lam : ℝ) (j : ℕ) : ℝ := (expPair lam j).2

def diffExp (lam : ℝ) (j : ℕ) : ℝ := vExp lam j - uExp lam j

@[simp] lemma uExp_zero (lam : ℝ) : uExp lam 0 = lam := rfl

@[simp] lemma vExp_zero (lam : ℝ) : vExp lam 0 = 1 := rfl

lemma uExp_succ (lam : ℝ) (j : ℕ) :
    uExp lam (j + 1) = 1 + min (uExp lam j) (vExp lam j) := by
  simp [uExp, vExp, expPair]

lemma vExp_succ (lam : ℝ) (j : ℕ) :
    vExp lam (j + 1) =
      1 - (1 / 2 : ℝ) ^ (j + 1) + max (uExp lam j) (vExp lam j) := by
  simp [uExp, vExp, expPair]

lemma min_add_max_eq (a b : ℝ) : min a b + max a b = a + b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

lemma max_sub_min_eq_abs (a b : ℝ) : max a b - min a b = |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

lemma sum_exp (lam : ℝ) (j : ℕ) :
    uExp lam j + vExp lam j = 2 * (j : ℝ) + lam + (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp [uExp_zero, vExp_zero]
  | succ j ih =>
      rw [uExp_succ, vExp_succ]
      have hsum := min_add_max_eq (uExp lam j) (vExp lam j)
      have hpow : (1 / 2 : ℝ) ^ j = 2 * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        ring
      rw [Nat.cast_succ]
      linarith [hsum, ih, hpow]

lemma diff_zero (lam : ℝ) : diffExp lam 0 = 1 - lam := by
  simp [diffExp]

lemma diff_succ (lam : ℝ) (j : ℕ) :
    diffExp lam (j + 1) = |diffExp lam j| - (1 / 2 : ℝ) ^ (j + 1) := by
  rw [diffExp, vExp_succ, uExp_succ, diffExp]
  have hsub := max_sub_min_eq_abs (uExp lam j) (vExp lam j)
  have habs : |uExp lam j - vExp lam j| = |vExp lam j - uExp lam j| := abs_sub_comm _ _
  linarith [hsub, habs]

lemma abs_diff_le {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (j : ℕ) :
    |diffExp lam j| ≤ (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero =>
      rw [diff_zero, pow_zero]
      rw [abs_le]
      constructor <;> linarith
  | succ j ih =>
      rw [diff_succ]
      have hpow : (1 / 2 : ℝ) ^ j = 2 * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        ring
      rw [abs_le]
      constructor <;> linarith [ih, abs_nonneg (diffExp lam j)]

lemma half_exp_bound {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (j : ℕ) :
    uExp lam j ≤ (j : ℝ) + lam / 2 + (1 / 2 : ℝ) ^ j ∧
      vExp lam j ≤ (j : ℝ) + lam / 2 + (1 / 2 : ℝ) ^ j := by
  have hsum := sum_exp lam j
  have habs := abs_diff_le h0 h2 j
  have hu : uExp lam j = (uExp lam j + vExp lam j) / 2 - diffExp lam j / 2 := by
    rw [diffExp]
    ring
  have hv : vExp lam j = (uExp lam j + vExp lam j) / 2 + diffExp lam j / 2 := by
    rw [diffExp]
    ring
  have hD : |diffExp lam j| / 2 ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    have : |diffExp lam j| / 2 ≤ ((1 / 2 : ℝ) ^ j) / 2 := by
      exact div_le_div_of_nonneg_right habs (by norm_num)
    linarith
  constructor
  · rw [hu, hsum]
    have : -(diffExp lam j) / 2 ≤ |diffExp lam j| / 2 := by
      have : -(diffExp lam j) ≤ |diffExp lam j| := neg_le_abs _
      linarith
    linarith
  · rw [hv, hsum]
    have : diffExp lam j / 2 ≤ |diffExp lam j| / 2 := by
      have : diffExp lam j ≤ |diffExp lam j| := le_abs_self _
      linarith
    linarith

/-! ### Integer tent map -/

def foldStep : ℕ → ℤ → ℤ
  | 0, u => u
  | k + 1, u => foldStep k (|u| - (2 : ℤ) ^ k)

lemma foldStep_two (q : ℤ) (hq : |q| ≤ 2) :
    foldStep 2 (2 * q) = if Even q then 1 else -1 := by
  have hb : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 := by
    rw [abs_le] at hq
    omega
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

lemma two_pow_succ_pred (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
  have hm' : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm']
  rw [pow_succ, mul_comm]

lemma even_two_pow (m : ℕ) (hm : 1 ≤ m) : Even ((2 : ℤ) ^ m) := by
  rw [even_iff_two_dvd]
  exact dvd_pow_self 2 (by omega)

lemma foldStep_sign {m : ℕ} {q : ℤ} (hm : 2 ≤ m) (hq : |q| ≤ (2 : ℤ) ^ (m - 1)) :
    foldStep m (2 * q) = if Even q then 1 else -1 := by
  induction m using Nat.strong_induction_on generalizing q with
  | _ m ih =>
      by_cases h2 : m = 2
      · subst h2
        exact foldStep_two q (by simpa using hq)
      · have hm3 : 3 ≤ m := by omega
        let q' : ℤ := |q| - (2 : ℤ) ^ (m - 2)
        have hfold : foldStep m (2 * q) = foldStep (m - 1) (2 * q') := by
          have hm1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm1]
          simp only [foldStep]
          apply congrArg (foldStep (m - 1))
          rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by omega)]
          rw [two_pow_succ_pred (m - 1) (by omega)]
          have hsub : (m - 1) - 1 = m - 2 := by omega
          rw [hsub]
          rw [show q' = |q| - (2 : ℤ) ^ (m - 2) from rfl]
          ring
        have hq' : |q'| ≤ (2 : ℤ) ^ ((m - 1) - 1) := by
          have hsub : (m - 1) - 1 = m - 2 := by omega
          rw [hsub, abs_le]
          have habs : |q| ≤ 2 * (2 : ℤ) ^ (m - 2) := by
            calc
              |q| ≤ (2 : ℤ) ^ (m - 1) := hq
              _ = 2 * (2 : ℤ) ^ ((m - 1) - 1) := two_pow_succ_pred (m - 1) (by omega)
              _ = 2 * (2 : ℤ) ^ (m - 2) := by rw [hsub]
          constructor <;> linarith [abs_nonneg q]
        have hpar : Even q' ↔ Even q := by
          have he : Even ((2 : ℤ) ^ (m - 2)) := even_two_pow (m - 2) (by omega)
          have habs : Even |q| ↔ Even q := by
            rcases le_total (0 : ℤ) q with hq0 | hq0
            · rw [abs_of_nonneg hq0]
            · rw [abs_of_nonpos hq0, even_neg]
          rw [show q' = |q| - (2 : ℤ) ^ (m - 2) from rfl, Int.even_sub, habs]
          simp [he]
        have hm' : 2 ≤ m - 1 := by omega
        rw [hfold, ih (m - 1) (by omega) hm' hq']
        by_cases hqE : Even q
        · simp [hqE, hpar]
        · simp [hqE, hpar]

def aSeq (r s : ℕ) : ℕ → ℤ
  | 0 => (2 : ℤ) ^ (r - 1) - 2 * (s : ℤ)
  | j + 1 => |aSeq r s j| - (2 : ℤ) ^ (r - 2 - j)

lemma foldStep_aSeq (r s k : ℕ) (hr : 3 ≤ r) (hk : k ≤ r - 1) :
    foldStep k (aSeq r s (r - 1 - k)) = aSeq r s (r - 1) := by
  induction k with
  | zero =>
      simp [foldStep]
  | succ k ih =>
      have hk2 : k ≤ r - 2 := by omega
      have hpred : r - 1 - (k + 1) = r - 2 - k := by omega
      have hsucc : r - 1 - k = (r - 2 - k) + 1 := by omega
      have hexp : r - 2 - (r - 2 - k) = k := by omega
      rw [foldStep, hpred]
      have hrec : |aSeq r s (r - 2 - k)| - (2 : ℤ) ^ k = aSeq r s ((r - 2 - k) + 1) := by
        simp only [aSeq]
        exact congrArg (fun n : ℕ => |aSeq r s (r - 2 - k)| - (2 : ℤ) ^ n) hexp.symm
      rw [hrec, ← hsucc]
      exact ih (by omega)

lemma aSeq_last (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    aSeq r s (r - 1) = if Even (s : ℤ) then 1 else -1 := by
  let q : ℤ := (2 : ℤ) ^ (r - 2) - (s : ℤ)
  have ha0 : aSeq r s 0 = 2 * q := by
    simp only [aSeq, q]
    rw [two_pow_succ_pred (r - 1) (by omega)]
    have : (r - 1) - 1 = r - 2 := by omega
    rw [this]
    ring
  have hq : |q| ≤ (2 : ℤ) ^ ((r - 1) - 1) := by
    have hsub : (r - 1) - 1 = r - 2 := by omega
    rw [hsub, abs_le]
    have hsZ : (s : ℤ) ≤ (2 : ℤ) ^ (r - 1) := by exact_mod_cast hs
    have hs0 : (0 : ℤ) ≤ (s : ℤ) := by exact_mod_cast Nat.zero_le s
    have hpow : (2 : ℤ) ^ (r - 1) = 2 * (2 : ℤ) ^ (r - 2) :=
      two_pow_succ_pred (r - 1) (by omega)
    constructor <;> linarith
  have hfold := foldStep_aSeq r s (r - 1) hr le_rfl
  have hsign := foldStep_sign (m := r - 1) (q := q) (by omega) hq
  rw [show r - 1 - (r - 1) = 0 by omega] at hfold
  rw [← hfold, ha0, hsign]
  have he : Even ((2 : ℤ) ^ (r - 2)) := even_two_pow (r - 2) (by omega)
  have hpar : Even q ↔ Even (s : ℤ) := by
    rw [show q = (2 : ℤ) ^ (r - 2) - (s : ℤ) from rfl, Int.even_sub]
    simp [he]
  by_cases hsE : Even (s : ℤ)
  · simp [hsE, hpar]
  · simp [hsE, hpar]

def lamOf (r s : ℕ) : ℝ := (2 * (s : ℝ)) / (2 : ℝ) ^ (r - 1)

lemma scaled_diff (r s j : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hj : j ≤ r - 1) :
    (2 : ℝ) ^ (r - 1) * diffExp (lamOf r s) j = (aSeq r s j : ℝ) := by
  induction j with
  | zero =>
      simp only [diffExp, uExp_zero, vExp_zero, aSeq, lamOf]
      have hN : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
      field_simp [hN]
      norm_cast
  | succ j ih =>
      have hj1 : j + 1 ≤ r - 1 := hj
      have hj0 : j ≤ r - 1 := by omega
      have hD := diff_succ (lamOf r s) j
      rw [hD]
      have ih' := ih hj0
      have hNpos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
      have habs : (2 : ℝ) ^ (r - 1) * |diffExp (lamOf r s) j| = |(aSeq r s j : ℝ)| := by
        rw [← abs_of_pos hNpos, ← abs_mul, ih']
      have hpow : (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (r - 2 - j) := by
        have hsplit : r - 1 = (r - 2 - j) + (j + 1) := by omega
        rw [one_div, inv_pow]
        calc
          (2 : ℝ) ^ (r - 1) * ((2 : ℝ) ^ (j + 1))⁻¹
              = (2 : ℝ) ^ ((r - 2 - j) + (j + 1)) * ((2 : ℝ) ^ (j + 1))⁻¹ := by rw [hsplit]
          _ = (2 : ℝ) ^ (r - 2 - j) * (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (j + 1))⁻¹ := by
                rw [pow_add]
          _ = (2 : ℝ) ^ (r - 2 - j) := by
                rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), mul_one]
      have hcast : (aSeq r s (j + 1) : ℝ) =
          |(aSeq r s j : ℝ)| - (2 : ℝ) ^ (r - 2 - j) := by
        simp only [aSeq, Int.cast_sub, Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
      calc
        (2 : ℝ) ^ (r - 1) * (|diffExp (lamOf r s) j| - (1 / 2 : ℝ) ^ (j + 1))
            = (2 : ℝ) ^ (r - 1) * |diffExp (lamOf r s) j|
                - (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) ^ (j + 1) := by ring
        _ = |(aSeq r s j : ℝ)| - (2 : ℝ) ^ (r - 2 - j) := by rw [habs, hpow]
        _ = (aSeq r s (j + 1) : ℝ) := by rw [hcast]

lemma diff_dyadic (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    diffExp (lamOf r s) (r - 1) =
      (if Even s then (1 : ℝ) else -1) / (2 : ℝ) ^ (r - 1) := by
  have hsc := scaled_diff r s (r - 1) hr hs le_rfl
  rw [aSeq_last r s hr hs] at hsc
  have hE : Even (s : ℤ) ↔ Even s := Int.even_coe_nat s
  have hN : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
  by_cases hsE : Even s
  · rw [if_pos (hE.mpr hsE)] at hsc
    have hsc' : diffExp (lamOf r s) (r - 1) * (2 : ℝ) ^ (r - 1) = 1 := by
      simpa [Int.cast_one, mul_comm] using hsc
    rw [if_pos hsE]
    exact ((div_eq_iff hN).mpr hsc'.symm).symm
  · have hsZ : ¬ Even (s : ℤ) := fun h => hsE (hE.mp h)
    rw [if_neg hsZ] at hsc
    have hsc' : diffExp (lamOf r s) (r - 1) * (2 : ℝ) ^ (r - 1) = -1 := by
      simpa [Int.cast_neg, Int.cast_one, mul_comm] using hsc
    rw [if_neg hsE]
    exact ((div_eq_iff hN).mpr hsc'.symm).symm

lemma lamOf_mem (r s : ℕ) (hs : s ≤ 2 ^ (r - 1)) (_hr : 1 ≤ r) :
    0 ≤ lamOf r s ∧ lamOf r s ≤ 2 := by
  unfold lamOf
  have hN : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  constructor
  · apply div_nonneg
    · positivity
    · exact le_of_lt hN
  · rw [div_le_iff₀ hN]
    have hs' : (s : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by exact_mod_cast hs
    linarith

lemma half_pow_div (n : ℕ) : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
  rw [div_pow, one_pow]

lemma half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma lam_half (r s : ℕ) (hr : 1 ≤ r) :
    lamOf r s / 2 = (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
  unfold lamOf
  have hN : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
  calc
    (2 * (s : ℝ) / (2 : ℝ) ^ (r - 1)) / 2
        = (s : ℝ) / (2 : ℝ) ^ (r - 1) := by field_simp [hN]
    _ = (s : ℝ) * (1 / (2 : ℝ) ^ (r - 1)) := by rw [div_eq_mul_one_div]
    _ = (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by rw [half_pow_div]

lemma dom_exponents (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    uExp (lamOf r s) (r - 1) =
        ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) +
          (if Even s then 0 else (1 / 2 : ℝ) ^ (r - 1)) ∧
      vExp (lamOf r s) (r - 1) =
        ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) +
          (if Even s then (1 / 2 : ℝ) ^ (r - 1) else 0) := by
  set lam := lamOf r s
  have hsum := sum_exp lam (r - 1)
  have hdiff := diff_dyadic r s hr hs
  have hhalf := lam_half r s (by omega)
  have hδ : (1 / 2 : ℝ) ^ (r - 1) = 1 / (2 : ℝ) ^ (r - 1) := half_pow_div _
  have hu : uExp lam (r - 1) =
      (uExp lam (r - 1) + vExp lam (r - 1)) / 2 - diffExp lam (r - 1) / 2 := by
    rw [diffExp]
    ring
  have hv : vExp lam (r - 1) =
      (uExp lam (r - 1) + vExp lam (r - 1)) / 2 + diffExp lam (r - 1) / 2 := by
    rw [diffExp]
    ring
  by_cases hsE : Even s
  · rw [if_pos hsE] at hdiff
    constructor
    · have hu' : uExp lam (r - 1) = ↑(r - 1) + lam / 2 := by
        rw [hu, hsum, hdiff, hδ]
        ring
      rw [if_pos hsE, hu', hhalf]
      ring
    · have hv' : vExp lam (r - 1) =
          ↑(r - 1) + lam / 2 + 1 / (2 : ℝ) ^ (r - 1) := by
        rw [hv, hsum, hdiff, hδ]
        ring
      rw [if_pos hsE, hv', hhalf, hδ]
  · rw [if_neg hsE] at hdiff
    constructor
    · have hu' : uExp lam (r - 1) =
          ↑(r - 1) + lam / 2 + (1 / 2 : ℝ) ^ (r - 1) := by
        rw [hu, hsum, hdiff, hδ]
        ring
      rw [if_neg hsE, hu', hhalf]
    · have hv' : vExp lam (r - 1) = ↑(r - 1) + lam / 2 := by
        rw [hv, hsum, hdiff, hδ]
        ring
      rw [if_neg hsE, hv', hhalf]
      ring

lemma early_exp_le (r s j : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hj : j ≤ r - 2) :
    uExp (lamOf r s) j ≤ ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) ∧
      vExp (lamOf r s) j ≤ ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
  have hmem := lamOf_mem r s hs (by omega)
  have hb := half_exp_bound hmem.1 hmem.2 j
  have hhalf := lam_half r s (by omega)
  have hpow := half_pow_le_one j
  have hjc : (j : ℝ) ≤ ↑(r - 2) := by exact_mod_cast (show j ≤ r - 2 by omega)
  have hsub : ↑(r - 2) + (1 : ℝ) = ↑(r - 1) := by
    rw [Nat.cast_sub (show 2 ≤ r by omega), Nat.cast_sub (show 1 ≤ r by omega)]
    ring
  constructor
  · linarith [hb.1, hhalf, hpow, hjc, hsub]
  · linarith [hb.2, hhalf, hpow, hjc, hsub]

/-! ### Inequality rows -/

def levelIndex (i : ℕ) : ℕ := (i - 2) / 3 + 1

def kindIndex (i : ℕ) : ℕ := (i - 2) % 3

lemma levelIndex_pos (i : ℕ) : 1 ≤ levelIndex i := by
  unfold levelIndex
  omega

lemma idx_sub_u (j : ℕ) (hj : 1 ≤ j) : 3 * j - 1 - 2 = 3 * (j - 1) := by omega

lemma levelIndex_u (j : ℕ) (hj : 1 ≤ j) : levelIndex (3 * j - 1) = j := by
  unfold levelIndex
  rw [idx_sub_u j hj, Nat.mul_div_cancel_left (j - 1) (by decide : 0 < 3)]
  omega

lemma kindIndex_u (j : ℕ) (hj : 1 ≤ j) : kindIndex (3 * j - 1) = 0 := by
  unfold kindIndex
  rw [idx_sub_u j hj]
  simp

lemma levelIndex_v (j : ℕ) (hj : 1 ≤ j) : levelIndex (3 * j) = j := by
  unfold levelIndex
  have h : 3 * j - 2 = 1 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_div_right 1 (j - 1) (by decide : 0 < 3)]
  have : 1 / 3 = 0 := by decide
  rw [this]
  omega

lemma kindIndex_v (j : ℕ) (hj : 1 ≤ j) : kindIndex (3 * j) = 1 := by
  unfold kindIndex
  have h : 3 * j - 2 = 1 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_mod_self_right]

lemma levelIndex_w (j : ℕ) (hj : 1 ≤ j) : levelIndex (3 * j + 1) = j := by
  unfold levelIndex
  have h : 3 * j + 1 - 2 = 2 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_div_right 2 (j - 1) (by decide : 0 < 3)]
  have : 2 / 3 = 0 := by decide
  rw [this]
  omega

lemma kindIndex_w (j : ℕ) (hj : 1 ≤ j) : kindIndex (3 * j + 1) = 2 := by
  unfold kindIndex
  have h : 3 * j + 1 - 2 = 2 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_mod_self_right]

lemma levelIndex_le (r i : ℕ) (hi : i < 3 * r + 1) (h0 : i ≠ 0) (h1 : i ≠ 1)
    (ht1 : i ≠ 3 * r - 1) (ht2 : i ≠ 3 * r) : levelIndex i ≤ r - 1 := by
  have hr : 2 ≤ r := by
    by_contra hr
    interval_cases r <;> omega
  have hiU : i ≤ 3 * r - 2 := by omega
  have hsub : i - 2 ≤ 3 * r - 4 := by omega
  have h4 : 3 * r - 4 = 2 + (r - 2) * 3 := by omega
  have hdivR : (3 * r - 4) / 3 = r - 2 := by
    rw [h4, Nat.add_mul_div_right 2 (r - 2) (by decide : 0 < 3)]
    have h0 : 2 / 3 = 0 := by decide
    rw [h0, zero_add]
  have hq : (i - 2) / 3 ≤ r - 2 := by
    by_contra hq
    have hgt : r - 1 ≤ (i - 2) / 3 := by omega
    have hdecomp : 3 * ((i - 2) / 3) + (i - 2) % 3 = i - 2 := Nat.div_add_mod (i - 2) 3
    have hmul : 3 * (r - 1) ≤ 3 * ((i - 2) / 3) := Nat.mul_le_mul_left 3 hgt
    have : 3 * (r - 1) ≤ i - 2 := by
      calc
        3 * (r - 1) ≤ 3 * ((i - 2) / 3) := hmul
        _ ≤ 3 * ((i - 2) / 3) + (i - 2) % 3 := Nat.le_add_right _ _
        _ = i - 2 := hdecomp
    omega
  unfold levelIndex
  omega

lemma two_level_lt {r i : ℕ} (hr : 1 ≤ r) (hle : levelIndex i ≤ r - 1) :
    2 * levelIndex i < 2 * r := by
  have hpos := levelIndex_pos i
  omega

lemma two_level_sub2_lt {r i : ℕ} (hr : 1 ≤ r) (hle : levelIndex i ≤ r - 1) :
    2 * levelIndex i - 2 < 2 * r := by
  have hpos := levelIndex_pos i
  omega

lemma two_level_sub1_lt {r i : ℕ} (hr : 1 ≤ r) (hle : levelIndex i ≤ r - 1) :
    2 * levelIndex i - 1 < 2 * r := by
  have hpos := levelIndex_pos i
  omega

lemma two_level_add1_lt {r i : ℕ} (hr : 1 ≤ r) (hle : levelIndex i ≤ r - 1) :
    2 * levelIndex i + 1 < 2 * r := by
  have hpos := levelIndex_pos i
  omega

def rowFun (r : ℕ) (t : ℝ) (i k : ℕ) : ℝ :=
  if i = 0 then
    if k = 0 then 1 else 0
  else if i = 1 then
    if k = 1 then 1 else 0
  else if i = 3 * r - 1 then
    if k = 2 * r - 2 then -1 else 0
  else if i = 3 * r then
    if k = 2 * r - 1 then -1 else 0
  else if kindIndex i = 0 then
    if k = 2 * levelIndex i then 1
    else if k = 2 * levelIndex i - 2 then -t else 0
  else if kindIndex i = 1 then
    if k = 2 * levelIndex i then 1
    else if k = 2 * levelIndex i - 1 then -t else 0
  else
    let j := levelIndex i
    let coeff := t ^ (1 - (1 / 2 : ℝ) ^ j)
    if k = 2 * j + 1 then 1
    else if k = 2 * j - 2 then -coeff
    else if k = 2 * j - 1 then -coeff else 0

def row (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) : Space (2 * r) :=
  WithLp.toLp 2 (fun k : Fin (2 * r) => rowFun r t i.val k.val)

def rhs (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) : ℝ :=
  if i.val = 0 then t ^ 2 else if i.val = 1 then t else 0

lemma inner_row (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) (x : Space (2 * r)) :
    inner ℝ (row r t i) x = ∑ k : Fin (2 * r), rowFun r t i.val k.val * x k := by
  simp only [row, PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [Real.inner_apply]

lemma sum_sparse1 {d : ℕ} (k0 : Fin d) (a : ℝ) (x : Space d) :
    ∑ k : Fin d, (if k = k0 then a else 0) * x k = a * x k0 := by
  rw [Finset.sum_eq_single k0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hk
    exact absurd (Finset.mem_univ k0) hk

lemma sum_sparse2 {d : ℕ} (k1 k2 : Fin d) (hk : k1 ≠ k2) (a b : ℝ) (x : Space d) :
    ∑ k : Fin d, (if k = k1 then a else if k = k2 then b else 0) * x k =
      a * x k1 + b * x k2 := by
  have hfun : ∀ k, (if k = k1 then a else if k = k2 then b else 0) * x k =
      (if k = k1 then a else 0) * x k + (if k = k2 then b else 0) * x k := by
    intro k
    by_cases h1 : k = k1
    · subst h1
      simp only [if_pos rfl, if_true, if_neg hk, add_zero, zero_add, zero_mul, mul_zero]
    · by_cases h2 : k = k2
      · subst h2
        simp only [if_neg h1, if_pos rfl, if_true, zero_add, add_zero, zero_mul, mul_zero]
      · simp only [if_neg h1, if_neg h2, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => hfun k), Finset.sum_add_distrib, sum_sparse1, sum_sparse1]

lemma sum_sparse3 {d : ℕ} (k1 k2 k3 : Fin d) (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (a b c : ℝ) (x : Space d) :
    ∑ k : Fin d,
        (if k = k1 then a else if k = k2 then b else if k = k3 then c else 0) * x k =
      a * x k1 + b * x k2 + c * x k3 := by
  have hfun : ∀ k,
      (if k = k1 then a else if k = k2 then b else if k = k3 then c else 0) * x k =
        ((if k = k1 then a else 0) * x k + (if k = k2 then b else 0) * x k) +
          (if k = k3 then c else 0) * x k := by
    intro k
    by_cases h1 : k = k1
    · subst h1
      simp only [if_pos rfl, if_true, if_neg h12, if_neg h13, add_zero, zero_add, zero_mul, mul_zero]
    · by_cases h2 : k = k2
      · subst h2
        simp only [if_neg h1, if_pos rfl, if_true, if_neg h23, zero_add, add_zero, zero_mul, mul_zero]
      · by_cases h3 : k = k3
        · subst h3
          simp only [if_neg h1, if_neg h2, if_pos rfl, if_true, zero_add, add_zero, zero_mul, mul_zero]
        · simp only [if_neg h1, if_neg h2, if_neg h3, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => hfun k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_sparse1, sum_sparse1, sum_sparse1]

lemma ite_nat_fin {d : ℕ} (k : Fin d) (n : ℕ) (hn : n < d) :
    (k.val = n) ↔ k = ⟨n, hn⟩ := by
  constructor
  · intro h
    exact Fin.ext h
  · intro h
    simp [h]

lemma inner_headU {r : ℕ} (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1)) (hi : i.val = 0)
    (k : Fin (2 * r)) (hk : k.val = 0) : inner ℝ (row r t i) x = x k := by
  rw [inner_row]
  have hform : ∀ j : Fin (2 * r), rowFun r t i.val j.val = if j = k then 1 else 0 := by
    intro j
    have h0 : rowFun r t 0 j.val = if j.val = 0 then 1 else 0 := by simp [rowFun]
    rw [hi, h0]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 0 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, sum_sparse1]
  simp

lemma inner_headV {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1))
    (hi : i.val = 1) (k : Fin (2 * r)) (hk : k.val = 1) : inner ℝ (row r t i) x = x k := by
  rw [inner_row]
  have hform : ∀ j : Fin (2 * r), rowFun r t i.val j.val = if j = k then 1 else 0 := by
    intro j
    have h1 : rowFun r t 1 j.val = if j.val = 1 then 1 else 0 := by
      simp [rowFun]
    rw [hi, h1]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 1 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, sum_sparse1]
  simp

lemma inner_tailU {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1))
    (hi : i.val = 3 * r - 1) (k : Fin (2 * r)) (hk : k.val = 2 * r - 2) :
    inner ℝ (row r t i) x = -x k := by
  rw [inner_row]
  have hdis0 : i.val ≠ 0 := by omega
  have hdis1 : i.val ≠ 1 := by omega
  have hform : ∀ j : Fin (2 * r), rowFun r t i.val j.val = if j = k then -1 else 0 := by
    intro j
    simp only [rowFun, if_neg hdis0, if_neg hdis1, if_pos hi]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 2 * r - 2 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, sum_sparse1]
  simp

lemma inner_tailV {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1))
    (hi : i.val = 3 * r) (k : Fin (2 * r)) (hk : k.val = 2 * r - 1) :
    inner ℝ (row r t i) x = -x k := by
  rw [inner_row]
  have hdis0 : i.val ≠ 0 := by omega
  have hdis1 : i.val ≠ 1 := by omega
  have hdisT : i.val ≠ 3 * r - 1 := by omega
  have hform : ∀ j : Fin (2 * r), rowFun r t i.val j.val = if j = k then -1 else 0 := by
    intro j
    simp only [rowFun, if_neg hdis0, if_neg hdis1, if_neg hdisT, if_pos hi]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 2 * r - 1 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, sum_sparse1]
  simp

lemma inner_stepU {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (x : Space (2 * r)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 1) (i : Fin (3 * r + 1)) (hi : i.val = 3 * j - 1) (ku kp : Fin (2 * r))
    (hu : ku.val = 2 * j) (hp : kp.val = 2 * j - 2) :
    inner ℝ (row r t i) x = x ku - t * x kp := by
  rw [inner_row]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have ht1 : i.val ≠ 3 * r - 1 := by omega
  have ht2 : i.val ≠ 3 * r := by omega
  have hne : ku ≠ kp := by
    intro h
    apply_fun Fin.val at h
    omega
  have hform : ∀ k : Fin (2 * r), rowFun r t i.val k.val =
      if k = ku then 1 else if k = kp then -t else 0 := by
    intro k
    simp only [rowFun, if_neg h0, if_neg h1, if_neg ht1, if_neg ht2]
    have hc : kindIndex i.val = 0 := by simpa [hi] using kindIndex_u j hj1
    have hl : levelIndex i.val = j := by simpa [hi] using levelIndex_u j hj1
    simp only [hc, if_true, hl]
    by_cases hku : k = ku
    · subst hku
      have hnat : (2 * j) ≠ 2 * j - 2 := by omega
      simp [hu, hnat, hne]
    · have hku' : k.val ≠ 2 * j := by
        intro hv
        apply hku
        exact Fin.ext (hv.trans hu.symm)
      by_cases hkp : k = kp
      · subst hkp
        have hnat : 2 * j - 2 ≠ 2 * j := by omega
        simp [hp, hnat, hku]
      · have hkp' : k.val ≠ 2 * j - 2 := by
          intro hv
          apply hkp
          exact Fin.ext (hv.trans hp.symm)
        simp [hku, hkp, hku', hkp']
  simp_rw [hform, sum_sparse2 ku kp hne]
  ring

lemma inner_stepV {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (x : Space (2 * r)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 1) (i : Fin (3 * r + 1)) (hi : i.val = 3 * j) (ku kp : Fin (2 * r))
    (hu : ku.val = 2 * j) (hp : kp.val = 2 * j - 1) :
    inner ℝ (row r t i) x = x ku - t * x kp := by
  rw [inner_row]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have ht1 : i.val ≠ 3 * r - 1 := by omega
  have ht2 : i.val ≠ 3 * r := by omega
  have hc0 : kindIndex i.val ≠ 0 := by
    have : kindIndex i.val = 1 := by simpa [hi] using kindIndex_v j hj1
    omega
  have hne : ku ≠ kp := by
    intro h
    apply_fun Fin.val at h
    omega
  have hform : ∀ k : Fin (2 * r), rowFun r t i.val k.val =
      if k = ku then 1 else if k = kp then -t else 0 := by
    intro k
    simp only [rowFun, if_neg h0, if_neg h1, if_neg ht1, if_neg ht2, if_neg hc0]
    have hc : kindIndex i.val = 1 := by simpa [hi] using kindIndex_v j hj1
    have hl : levelIndex i.val = j := by simpa [hi] using levelIndex_v j hj1
    simp only [hc, if_true, hl]
    by_cases hku : k = ku
    · subst hku
      have hnat : (2 * j) ≠ 2 * j - 1 := by omega
      simp [hu, hnat, hne]
    · have hku' : k.val ≠ 2 * j := by
        intro hv
        apply hku
        exact Fin.ext (hv.trans hu.symm)
      by_cases hkp : k = kp
      · subst hkp
        have hnat : 2 * j - 1 ≠ 2 * j := by omega
        simp [hp, hnat, hku]
      · have hkp' : k.val ≠ 2 * j - 1 := by
          intro hv
          apply hkp
          exact Fin.ext (hv.trans hp.symm)
        simp [hku, hkp, hku', hkp']
  simp_rw [hform, sum_sparse2 ku kp hne]
  ring

lemma inner_stepW {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (x : Space (2 * r)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 1) (i : Fin (3 * r + 1)) (hi : i.val = 3 * j + 1)
    (kw ka kb : Fin (2 * r)) (hw : kw.val = 2 * j + 1) (ha : ka.val = 2 * j - 2)
    (hb : kb.val = 2 * j - 1) :
    inner ℝ (row r t i) x =
      x kw - t ^ (1 - (1 / 2 : ℝ) ^ j) * x ka - t ^ (1 - (1 / 2 : ℝ) ^ j) * x kb := by
  rw [inner_row]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have ht1 : i.val ≠ 3 * r - 1 := by omega
  have ht2 : i.val ≠ 3 * r := by omega
  have hc0 : kindIndex i.val ≠ 0 := by
    have : kindIndex i.val = 2 := by simpa [hi] using kindIndex_w j hj1
    omega
  have hc1 : kindIndex i.val ≠ 1 := by
    have : kindIndex i.val = 2 := by simpa [hi] using kindIndex_w j hj1
    omega
  have h12 : kw ≠ ka := by
    intro h
    apply_fun Fin.val at h
    omega
  have h13 : kw ≠ kb := by
    intro h
    apply_fun Fin.val at h
    omega
  have h23 : ka ≠ kb := by
    intro h
    apply_fun Fin.val at h
    omega
  set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j) with hcoeff
  have hform : ∀ k : Fin (2 * r), rowFun r t i.val k.val =
      if k = kw then 1 else if k = ka then -coeff else if k = kb then -coeff else 0 := by
    intro k
    simp only [rowFun, if_neg h0, if_neg h1, if_neg ht1, if_neg ht2, if_neg hc0, if_neg hc1]
    have hl : levelIndex i.val = j := by simpa [hi] using levelIndex_w j hj1
    simp only [hl, hcoeff]
    by_cases hkw : k = kw
    · subst hkw
      have hna : (2 * j + 1) ≠ 2 * j - 2 := by omega
      have hnb : (2 * j + 1) ≠ 2 * j - 1 := by omega
      simp [hw, hna, hnb, h12, h13]
    · have hkw' : k.val ≠ 2 * j + 1 := by
        intro hv
        apply hkw
        exact Fin.ext (hv.trans hw.symm)
      by_cases hka : k = ka
      · subst hka
        have hnat : 2 * j - 2 ≠ 2 * j + 1 := by omega
        have hnb : 2 * j - 2 ≠ 2 * j - 1 := by omega
        simp [ha, hnat, hnb, hkw, h23]
      · have hka' : k.val ≠ 2 * j - 2 := by
          intro hv
          apply hka
          exact Fin.ext (hv.trans ha.symm)
        by_cases hkb : k = kb
        · subst hkb
          have hna : 2 * j - 1 ≠ 2 * j + 1 := by omega
          have hnb : 2 * j - 1 ≠ 2 * j - 2 := by omega
          simp [hb, hna, hnb, hkw, hka]
        · have hkb' : k.val ≠ 2 * j - 1 := by
            intro hv
            apply hkb
            exact Fin.ext (hv.trans hb.symm)
          simp [hkw, hka, hkb, hkw', hka', hkb']
  simp_rw [hform, sum_sparse3 kw ka kb h12 h13 h23]
  ring

/-! ### Coordinates, objective, anchor -/

def natCoord {d : ℕ} (x : Space d) (k : ℕ) : ℝ :=
  if h : k < d then x ⟨k, h⟩ else 0

lemma natCoord_of_lt {d : ℕ} (x : Space d) (k : ℕ) (hk : k < d) :
    natCoord x k = x ⟨k, hk⟩ := by
  unfold natCoord
  rw [dif_pos hk]

lemma fin_natCoord {d : ℕ} (x : Space d) (k : Fin d) : x k = natCoord x k.val := by
  unfold natCoord
  rw [dif_pos k.isLt]

def objective (r : ℕ) : Space (2 * r) :=
  WithLp.toLp 2 (fun k : Fin (2 * r) => if k.val = 0 then (1 : ℝ) else 0)

lemma objective_eq_row (r : ℕ) (t : ℝ) :
    objective r = row r t ⟨0, by omega⟩ := by
  ext k
  simp [objective, row, rowFun]

lemma inner_objective {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) :
    inner ℝ (objective r) x = natCoord x 0 := by
  rw [objective_eq_row r t, inner_headU t x ⟨0, by omega⟩ rfl ⟨0, by omega⟩ rfl, fin_natCoord]

def anchorPoint (r : ℕ) (t : ℝ) : Space (2 * r) :=
  WithLp.toLp 2 (fun _ : Fin (2 * r) => t⁻¹)

lemma anchor_coord {r : ℕ} (t : ℝ) (k : ℕ) (hk : k < 2 * r) :
    natCoord (anchorPoint r t) k = t⁻¹ := by
  rw [natCoord_of_lt _ _ hk]
  simp [anchorPoint]

def grow (t : ℝ) (k : ℕ) : ℝ := t ^ 2 * (2 * t) ^ k

def bigBound (t : ℝ) (r : ℕ) : ℝ := t ^ 2 * (2 * t) ^ (2 * r)

def slackOf (r : ℕ) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1)) : ℝ :=
  rhs r t i - inner ℝ (row r t i) x

/-! ### Feasible inequalities -/

lemma feas_headU {r : ℕ} {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (hr : 1 ≤ r) : natCoord x 0 ≤ t ^ 2 := by
  have hle := hx ⟨0, by omega⟩
  rw [inner_headU t x ⟨0, by omega⟩ rfl ⟨0, by omega⟩ rfl, fin_natCoord] at hle
  simpa [rhs] using hle

lemma feas_headV {r : ℕ} {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (hr : 1 ≤ r) : natCoord x 1 ≤ t := by
  have hle := hx ⟨1, by omega⟩
  rw [inner_headV hr t x ⟨1, by omega⟩ rfl ⟨1, by omega⟩ rfl, fin_natCoord] at hle
  have hrhs : rhs r t ⟨1, by omega⟩ = t := by simp [rhs]
  linarith

lemma feas_tailU {r : ℕ} (hr : 1 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    0 ≤ natCoord x (2 * r - 2) := by
  let i : Fin (3 * r + 1) := ⟨3 * r - 1, by omega⟩
  let k : Fin (2 * r) := ⟨2 * r - 2, by omega⟩
  have hle := hx i
  rw [inner_tailU hr t x i rfl k rfl, fin_natCoord x k] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * r - 1 := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * r - 1 ≠ 0), if_neg (by omega : 3 * r - 1 ≠ 1)]
  linarith

lemma feas_tailV {r : ℕ} (hr : 1 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    0 ≤ natCoord x (2 * r - 1) := by
  let i : Fin (3 * r + 1) := ⟨3 * r, by omega⟩
  let k : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
  have hle := hx i
  rw [inner_tailV hr t x i rfl k rfl, fin_natCoord x k] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * r := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * r ≠ 0), if_neg (by omega : 3 * r ≠ 1)]
  linarith

lemma feas_stepU {r : ℕ} (hr : 2 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r - 1) :
    natCoord x (2 * j) ≤ t * natCoord x (2 * j - 2) := by
  let i : Fin (3 * r + 1) := ⟨3 * j - 1, by omega⟩
  let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
  let kp : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
  have hle := hx i
  rw [inner_stepU hr t x j hj1 hj2 i rfl ku kp rfl rfl, fin_natCoord x ku, fin_natCoord x kp] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * j - 1 := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * j - 1 ≠ 0), if_neg (by omega : 3 * j - 1 ≠ 1)]
  linarith

lemma feas_stepV {r : ℕ} (hr : 2 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r - 1) :
    natCoord x (2 * j) ≤ t * natCoord x (2 * j - 1) := by
  let i : Fin (3 * r + 1) := ⟨3 * j, by omega⟩
  let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
  let kp : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
  have hle := hx i
  rw [inner_stepV hr t x j hj1 hj2 i rfl ku kp rfl rfl, fin_natCoord x ku, fin_natCoord x kp] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * j := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * j ≠ 0), if_neg (by omega : 3 * j ≠ 1)]
  linarith

lemma feas_stepW {r : ℕ} (hr : 2 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r - 1) :
    natCoord x (2 * j + 1) ≤
      t ^ (1 - (1 / 2 : ℝ) ^ j) * (natCoord x (2 * j - 2) + natCoord x (2 * j - 1)) := by
  let i : Fin (3 * r + 1) := ⟨3 * j + 1, by omega⟩
  let kw : Fin (2 * r) := ⟨2 * j + 1, by omega⟩
  let ka : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
  let kb : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
  have hle := hx i
  rw [inner_stepW hr t x j hj1 hj2 i rfl kw ka kb rfl rfl rfl, fin_natCoord x kw,
    fin_natCoord x ka, fin_natCoord x kb] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * j + 1 := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * j + 1 ≠ 0), if_neg (by omega : 3 * j + 1 ≠ 1)]
  linarith

lemma coeff_le {t : ℝ} (ht : 1 ≤ t) (j : ℕ) :
    t ^ (1 - (1 / 2 : ℝ) ^ j) ≤ t := by
  have hexp : 1 - (1 / 2 : ℝ) ^ j ≤ 1 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht hexp

lemma rowFun_abs_le {r : ℕ} {t : ℝ} (ht : 1 ≤ t) (i k : ℕ) : |rowFun r t i k| ≤ t := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  dsimp only [rowFun]
  split_ifs
  all_goals
    first
    | (simp only [abs_zero]; linarith)
    | (simp only [abs_one]; linarith)
    | (simp only [abs_neg, abs_one]; linarith)
    | (simp only [abs_neg, abs_of_nonneg ht0]; linarith)
    | (simp only [abs_neg, abs_of_nonneg (Real.rpow_nonneg ht0 _)]; exact coeff_le ht _)

lemma grow_step (t : ℝ) (ht : 1 < t) (m : ℕ) : t * grow t m ≤ grow t (m + 2) := by
  have hpow : (2 * t) ^ (m + 2) = (2 * t) ^ m * (2 * t) ^ 2 := by rw [pow_add]
  have hcoef : t ^ 3 ≤ 4 * t ^ 4 := by
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have h1 : (1 : ℝ) ≤ 4 * t := by linarith
    calc
      t ^ 3 = 1 * t ^ 3 := by ring
      _ ≤ (4 * t) * t ^ 3 := mul_le_mul_of_nonneg_right h1 ht3
      _ = 4 * t ^ 4 := by ring
  have hnn : 0 ≤ (2 * t) ^ m := by positivity
  have hsq : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
  unfold grow
  calc
    t * (t ^ 2 * (2 * t) ^ m) = t ^ 3 * (2 * t) ^ m := by ring
    _ ≤ (4 * t ^ 4) * (2 * t) ^ m := mul_le_mul_of_nonneg_right hcoef hnn
    _ = t ^ 2 * ((2 * t) ^ m * (2 * t) ^ 2) := by rw [hsq]; ring
    _ = t ^ 2 * (2 * t) ^ (m + 2) := by rw [← hpow]

lemma grow_w (t : ℝ) (ht : 1 < t) (m : ℕ) :
    t * (grow t m + grow t (m + 1)) ≤ grow t (m + 3) := by
  have hcoef : t ^ 3 * (1 + 2 * t) ≤ 8 * t ^ 5 := by
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have h1 : (1 : ℝ) + 2 * t ≤ 4 * t := by linarith
    have h2 : 4 * t ≤ 4 * t ^ 2 := by
      have ht1 : (1 : ℝ) ≤ t := by linarith
      have := mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ 4 * t)
      linarith
    have h3 : 4 * t ^ 2 ≤ 8 * t ^ 2 := by linarith
    have hlt : (1 : ℝ) + 2 * t ≤ 8 * t ^ 2 := by linarith
    calc
      t ^ 3 * (1 + 2 * t) = (1 + 2 * t) * t ^ 3 := by ring
      _ ≤ (8 * t ^ 2) * t ^ 3 := mul_le_mul_of_nonneg_right hlt ht3
      _ = 8 * t ^ 5 := by ring
  have hnn : 0 ≤ (2 * t) ^ m := by positivity
  have hpow : (2 * t) ^ (m + 3) = (2 * t) ^ m * (2 * t) ^ 3 := by rw [pow_add]
  have hcube : (2 * t) ^ 3 = 8 * t ^ 3 := by ring
  unfold grow
  have hsum : t ^ 2 * (2 * t) ^ m + t ^ 2 * (2 * t) ^ (m + 1) =
      t ^ 2 * (2 * t) ^ m * (1 + 2 * t) := by
    rw [pow_succ]
    ring
  calc
    t * (t ^ 2 * (2 * t) ^ m + t ^ 2 * (2 * t) ^ (m + 1))
        = t ^ 3 * (1 + 2 * t) * (2 * t) ^ m := by rw [hsum]; ring
    _ ≤ (8 * t ^ 5) * (2 * t) ^ m := mul_le_mul_of_nonneg_right hcoef hnn
    _ = t ^ 2 * ((2 * t) ^ m * (2 * t) ^ 3) := by rw [hcube]; ring
    _ = t ^ 2 * (2 * t) ^ (m + 3) := by rw [← hpow]

lemma coord_nonneg {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 0 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    ∀ k, k < 2 * r → 0 ≤ natCoord x k := by
  have aux : ∀ n, (∀ m < n, ∀ k, k < 2 * r → 2 * r - k = m → 0 ≤ natCoord x k) →
      ∀ k, k < 2 * r → 2 * r - k = n → 0 ≤ natCoord x k := by
    intro n ih k hk hn
    by_cases hV : k = 2 * r - 1
    · rw [hV]
      exact feas_tailV (by omega) hx
    · by_cases hU : k = 2 * r - 2
      · rw [hU]
        exact feas_tailU (by omega) hx
      · by_cases hE : Even k
        · rcases hE with ⟨j, hj⟩
          have hk2 : k = 2 * j := by simpa [Nat.two_mul] using hj
          have hstep := feas_stepU hr hx (j + 1) (by omega) (by omega)
          have hpos : 0 ≤ natCoord x (k + 2) :=
            ih (2 * r - (k + 2)) (by omega) (k + 2) (by omega) rfl
          have hA : 2 * (j + 1) = k + 2 := by omega
          have hB : 2 * (j + 1) - 2 = k := by omega
          have hstep' : natCoord x (k + 2) ≤ t * natCoord x k := by
            simpa [hA, hB] using hstep
          nlinarith
        · have hO : Odd k := Nat.not_even_iff_odd.mp hE
          rcases hO with ⟨j, hj⟩
          have hstep := feas_stepV hr hx (j + 1) (by omega) (by omega)
          have hpos : 0 ≤ natCoord x (k + 1) :=
            ih (2 * r - (k + 1)) (by omega) (k + 1) (by omega) rfl
          have hA : 2 * (j + 1) = k + 1 := by omega
          have hB : 2 * (j + 1) - 1 = k := by omega
          have hstep' : natCoord x (k + 1) ≤ t * natCoord x k := by
            simpa [hA, hB] using hstep
          nlinarith
  intro k hk
  exact Nat.strong_induction_on
    (p := fun n => ∀ k, k < 2 * r → 2 * r - k = n → 0 ≤ natCoord x k)
    (2 * r - k) aux k hk rfl

lemma coord_le_grow {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    ∀ k, k < 2 * r → natCoord x k ≤ grow t k := by
  have aux : ∀ k, (∀ m < k, m < 2 * r → natCoord x m ≤ grow t m) →
      k < 2 * r → natCoord x k ≤ grow t k := by
    intro k ih hk
    by_cases h0 : k = 0
    · rw [h0]
      rw [show grow t 0 = t ^ 2 by simp [grow]]
      exact feas_headU hx (by omega)
    · by_cases h1 : k = 1
      · rw [h1]
        have hv := feas_headV hx (by omega)
        have hgrow : t ≤ grow t 1 := by
          unfold grow
          have : (1 : ℝ) ≤ 2 * t ^ 2 := by nlinarith
          nlinarith
        linarith
      · by_cases hE : Even k
        · rcases hE with ⟨j, hj⟩
          have hk2 : k = 2 * j := by simpa [Nat.two_mul] using hj
          have hstep := feas_stepU hr hx j (by omega) (by omega)
          have hprev : natCoord x (2 * j - 2) ≤ grow t (2 * j - 2) := by
            apply ih (2 * j - 2) (by omega) (by omega)
          have hmul : t * natCoord x (2 * j - 2) ≤ t * grow t (2 * j - 2) := by
            exact mul_le_mul_of_nonneg_left hprev (by linarith)
          have hidx : 2 * j - 2 + 2 = k := by omega
          have hgrow := grow_step t ht (2 * j - 2)
          have hgrow' : t * grow t (2 * j - 2) ≤ grow t k := by
            simpa [hidx] using hgrow
          have hstep' : natCoord x k ≤ t * natCoord x (2 * j - 2) := by
            simpa [hk2] using hstep
          linarith
        · have hO : Odd k := Nat.not_even_iff_odd.mp hE
          rcases hO with ⟨j, hj⟩
          have hstep := feas_stepW hr hx j (by omega) (by omega)
          have hA : natCoord x (2 * j - 2) ≤ grow t (2 * j - 2) :=
            ih (2 * j - 2) (by omega) (by omega)
          have hB : natCoord x (2 * j - 1) ≤ grow t (2 * j - 1) :=
            ih (2 * j - 1) (by omega) (by omega)
          set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j)
          have ht0 : 0 ≤ coeff := Real.rpow_nonneg (by linarith) _
          have hcoeff : coeff ≤ t := coeff_le (le_of_lt ht) j
          have hsum : natCoord x (2 * j - 2) + natCoord x (2 * j - 1) ≤
              grow t (2 * j - 2) + grow t (2 * j - 1) := by linarith
          have hnnG : 0 ≤ grow t (2 * j - 2) + grow t (2 * j - 1) := by
            unfold grow
            positivity
          have hstep' : natCoord x k ≤ coeff *
              (natCoord x (2 * j - 2) + natCoord x (2 * j - 1)) := by
            simpa [hj] using hstep
          have h1 : coeff * (natCoord x (2 * j - 2) + natCoord x (2 * j - 1)) ≤
              coeff * (grow t (2 * j - 2) + grow t (2 * j - 1)) :=
            mul_le_mul_of_nonneg_left hsum ht0
          have h2 : coeff * (grow t (2 * j - 2) + grow t (2 * j - 1)) ≤
              t * (grow t (2 * j - 2) + grow t (2 * j - 1)) :=
            mul_le_mul_of_nonneg_right hcoeff hnnG
          have hidx : 2 * j - 2 + 3 = k := by omega
          have hsucc : 2 * j - 2 + 1 = 2 * j - 1 := by omega
          have h3 : t * (grow t (2 * j - 2) + grow t (2 * j - 1)) ≤ grow t k := by
            have hw := grow_w t ht (2 * j - 2)
            rw [hsucc, hidx] at hw
            exact hw
          linarith
  intro k hk
  exact Nat.strong_induction_on k (fun k ih hk => aux k ih hk) hk

lemma grow_le_big {t : ℝ} (ht : 1 < t) (r k : ℕ) (hk : k ≤ 2 * r) :
    grow t k ≤ bigBound t r := by
  unfold grow bigBound
  have hbase : (1 : ℝ) ≤ 2 * t := by linarith
  have hpow : (2 * t) ^ k ≤ (2 * t) ^ (2 * r) := pow_le_pow_right₀ hbase hk
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

lemma coord_abs_le {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (k : ℕ) (hk : k < 2 * r) : |natCoord x k| ≤ bigBound t r := by
  rw [abs_of_nonneg (coord_nonneg hr (by linarith) hx k hk)]
  exact (coord_le_grow hr ht hx k hk).trans (grow_le_big ht r k (by omega))

lemma norm_le_radius {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    ‖x‖ ≤ Real.sqrt (↑(2 * r)) * bigBound t r := by
  set B := bigBound t r
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin (2 * r), ‖x i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin (2 * r) => ℝ) x
  have hterm : ∀ i : Fin (2 * r), ‖x i‖ ^ 2 ≤ B ^ 2 := by
    intro i
    have habs : ‖x i‖ ≤ B := by
      rw [Real.norm_eq_abs, fin_natCoord]
      exact coord_abs_le hr ht hx i.val i.isLt
    exact pow_le_pow_left₀ (norm_nonneg _) habs 2
  have hsumle : ∑ i : Fin (2 * r), ‖x i‖ ^ 2 ≤ ↑(2 * r) * B ^ 2 := by
    have hle : ∑ i : Fin (2 * r), ‖x i‖ ^ 2 ≤ ∑ i : Fin (2 * r), B ^ 2 :=
      Finset.sum_le_sum (fun i _ => hterm i)
    have hconst : ∑ i : Fin (2 * r), B ^ 2 = ↑(2 * r) * B ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hB : (0 : ℝ) ≤ B := by
    unfold B bigBound
    positivity
  have hR : ‖x‖ ^ 2 ≤ (Real.sqrt (↑(2 * r)) * B) ^ 2 := by
    have : (Real.sqrt (↑(2 * r)) * B) ^ 2 = ↑(2 * r) * B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ↑(2 * r))]
    linarith
  exact le_of_sq_le_sq hR (mul_nonneg (Real.sqrt_nonneg _) hB)

lemma polytope_compact {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) :
    IsCompact {x : Space (2 * r) | ∀ i, inner ℝ (row r t i) x ≤ rhs r t i} := by
  haveI : ProperSpace (Space (2 * r)) := FiniteDimensional.proper ℝ _
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [show {x : Space (2 * r) | ∀ i, inner ℝ (row r t i) x ≤ rhs r t i} =
        ⋂ i, {x | inner ℝ (row r t i) x ≤ rhs r t i} by ext x; simp]
    refine isClosed_iInter ?_
    intro i
    exact isClosed_le (Continuous.inner continuous_const continuous_id) continuous_const
  · apply (Metric.isBounded_closedBall (x := (0 : Space (2 * r)))
      (r := Real.sqrt (↑(2 * r)) * bigBound t r)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_radius hr ht hx

lemma index_kind0 (i : ℕ) (hk : kindIndex i = 0) (hi : 2 ≤ i) :
    i = 3 * levelIndex i - 1 := by
  have h := Nat.div_add_mod (i - 2) 3
  unfold kindIndex levelIndex at *
  omega

lemma index_kind1 (i : ℕ) (hk : kindIndex i = 1) (hi : 2 ≤ i) :
    i = 3 * levelIndex i := by
  have h := Nat.div_add_mod (i - 2) 3
  unfold kindIndex levelIndex at *
  omega

lemma index_kind2 (i : ℕ) (hk : kindIndex i = 2) (hi : 2 ≤ i) :
    i = 3 * levelIndex i + 1 := by
  have h := Nat.div_add_mod (i - 2) 3
  unfold kindIndex levelIndex at *
  omega

lemma anchor_strict {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) :
    ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) (anchorPoint r t) < rhs r t i := by
  intro i
  set a := anchorPoint r t
  have ht0 : 0 < t := by linarith
  have hε : 0 < t⁻¹ := by positivity
  have hε1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have ht2 : (1 : ℝ) < t ^ 2 := by nlinarith
  have hcancel : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
  by_cases h0 : i.val = 0
  · have hinner : inner ℝ (row r t i) a = t⁻¹ := by
      rw [inner_headU t a i h0 ⟨0, by omega⟩ rfl, fin_natCoord, anchor_coord t 0 (by omega)]
    rw [hinner]
    have hrhs : rhs r t i = t ^ 2 := by simp [rhs, h0]
    linarith
  · by_cases h1 : i.val = 1
    · have hinner : inner ℝ (row r t i) a = t⁻¹ := by
        rw [inner_headV (by omega) t a i h1 ⟨1, by omega⟩ rfl, fin_natCoord,
          anchor_coord t 1 (by omega)]
      rw [hinner]
      have hrhs : rhs r t i = t := by simp [rhs, h0, h1]
      linarith
    · by_cases ht1 : i.val = 3 * r - 1
      · have hinner : inner ℝ (row r t i) a = -t⁻¹ := by
          rw [inner_tailU (by omega) t a i ht1 ⟨2 * r - 2, by omega⟩ rfl, fin_natCoord,
            anchor_coord t (2 * r - 2) (by omega)]
        rw [hinner]
        have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0, if_neg h1]
        linarith
      · by_cases ht2 : i.val = 3 * r
        · have hinner : inner ℝ (row r t i) a = -t⁻¹ := by
            rw [inner_tailV (by omega) t a i ht2 ⟨2 * r - 1, by omega⟩ rfl, fin_natCoord,
              anchor_coord t (2 * r - 1) (by omega)]
          rw [hinner]
          have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0, if_neg h1]
          linarith
        · have hj2 : levelIndex i.val ≤ r - 1 :=
            levelIndex_le r i.val i.isLt h0 h1 ht1 ht2
          have hj1 : 1 ≤ levelIndex i.val := levelIndex_pos i.val
          set j := levelIndex i.val
          have hi2 : 2 ≤ i.val := by omega
          have hklt : kindIndex i.val < 3 := by
            unfold kindIndex
            exact Nat.mod_lt _ (by decide)
          have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0, if_neg h1]
          rcases (show kindIndex i.val = 0 ∨ kindIndex i.val = 1 ∨ kindIndex i.val = 2 by omega)
            with hk0 | hk1 | hk2
          · have hieq : i.val = 3 * j - 1 := by simpa [j] using index_kind0 i.val hk0 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            have hinner := inner_stepU hr t a j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, fin_natCoord a ku, fin_natCoord a kp, anchor_coord t (2 * j) (by omega),
              anchor_coord t (2 * j - 2) (by omega), hrhs]
            linarith
          · have hieq : i.val = 3 * j := by simpa [j] using index_kind1 i.val hk1 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := inner_stepV hr t a j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, fin_natCoord a ku, fin_natCoord a kp, anchor_coord t (2 * j) (by omega),
              anchor_coord t (2 * j - 1) (by omega), hrhs]
            linarith
          · have hieq : i.val = 3 * j + 1 := by simpa [j] using index_kind2 i.val hk2 hi2
            let kw : Fin (2 * r) := ⟨2 * j + 1, by omega⟩
            let ka : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            let kb : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := inner_stepW hr t a j hj1 hj2 i hieq kw ka kb rfl rfl rfl
            rw [hinner, fin_natCoord a kw, fin_natCoord a ka, fin_natCoord a kb,
              anchor_coord t (2 * j + 1) (by omega), anchor_coord t (2 * j - 2) (by omega),
              anchor_coord t (2 * j - 1) (by omega), hrhs]
            set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j)
            have hexp : 0 < 1 - (1 / 2 : ℝ) ^ j := by
              have hpow : (1 / 2 : ℝ) ^ j ≤ 1 / 2 :=
                pow_le_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by omega : j ≠ 0)
              linarith
            have hcoeff : 1 < coeff := by simpa [coeff] using Real.one_lt_rpow ht hexp
            have : t⁻¹ - coeff * t⁻¹ - coeff * t⁻¹ < 0 := by
              have : t⁻¹ - coeff * t⁻¹ - coeff * t⁻¹ = t⁻¹ * (1 - 2 * coeff) := by ring
              rw [this]
              exact mul_neg_of_pos_of_neg hε (by linarith)
            linarith

lemma slack_le {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (i : Fin (3 * r + 1)) :
    slackOf r t x i ≤ t ^ 2 + ↑(2 * r) * t * bigBound t r := by
  have habs : |inner ℝ (row r t i) x| ≤ ↑(2 * r) * t * bigBound t r := by
    rw [inner_row]
    have h1 : |∑ k : Fin (2 * r), rowFun r t i.val k.val * x k| ≤
        ∑ k : Fin (2 * r), |rowFun r t i.val k.val * x k| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k : Fin (2 * r), |rowFun r t i.val k.val * x k| =
        ∑ k : Fin (2 * r), |rowFun r t i.val k.val| * |x k| := by
      simp [abs_mul]
    have h3 : ∑ k : Fin (2 * r), |rowFun r t i.val k.val| * |x k| ≤
        ∑ k : Fin (2 * r), t * bigBound t r := by
      apply Finset.sum_le_sum
      intro k _
      have hrow := rowFun_abs_le (r := r) (le_of_lt ht) i.val k.val
      have hxk : |x k| ≤ bigBound t r := by
        rw [fin_natCoord]
        exact coord_abs_le hr ht hx k.val k.isLt
      exact mul_le_mul hrow hxk (abs_nonneg _) (by linarith)
    have h4 : ∑ k : Fin (2 * r), t * bigBound t r = ↑(2 * r) * (t * bigBound t r) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hrhs : rhs r t i ≤ t ^ 2 := by
    simp only [rhs]
    split_ifs <;> nlinarith
  have hneg : -(inner ℝ (row r t i) x) ≤ |inner ℝ (row r t i) x| := neg_le_abs _
  unfold slackOf
  linarith

/-! ### Logarithmic barrier -/

def strictSet (r : ℕ) (t : ℝ) : Set (Space (2 * r)) :=
  strictRegion (row r t) (rhs r t)

def closedSet (r : ℕ) (t : ℝ) : Set (Space (2 * r)) :=
  {x | ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i}

lemma strict_subset_closed {r : ℕ} (t : ℝ) : strictSet r t ⊆ closedSet r t := by
  intro x hx i
  exact le_of_lt (hx i)

lemma strictSet_open {r : ℕ} (t : ℝ) : IsOpen (strictSet r t) := by
  have hset : strictSet r t =
      ⋂ i, {x : Space (2 * r) | inner ℝ (row r t i) x < rhs r t i} := by
    ext x
    simp [strictSet, strictRegion]
  rw [hset]
  refine isOpen_iInter_of_finite ?_
  intro i
  exact isOpen_lt (Continuous.inner continuous_const continuous_id) continuous_const

lemma continuous_slack (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) :
    Continuous fun x : Space (2 * r) => slackOf r t x i := by
  unfold slackOf
  exact continuous_const.sub (Continuous.inner continuous_const continuous_id)

def barrier (r : ℕ) (t μ : ℝ) (x : Space (2 * r)) : ℝ :=
  inner ℝ (objective r) x - μ * ∑ i : Fin (3 * r + 1), log (slackOf r t x i)

lemma objective_nonneg {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : x ∈ closedSet r t) : 0 ≤ inner ℝ (objective r) x := by
  rw [inner_objective (by omega) t x]
  exact coord_nonneg hr (by linarith) hx 0 (by omega)

noncomputable def anchorSlackMin (r : ℕ) (t : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (3 * r + 1))).inf'
    Finset.univ_nonempty (fun i => slackOf r t (anchorPoint r t) i)

lemma anchorSlackMin_pos {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) :
    0 < anchorSlackMin r t := by
  rw [anchorSlackMin, Finset.lt_inf'_iff]
  intro i _
  have h := anchor_strict hr ht i
  unfold slackOf
  linarith

lemma anchorSlackMin_le {r : ℕ} (t : ℝ) (i : Fin (3 * r + 1)) :
    anchorSlackMin r t ≤ slackOf r t (anchorPoint r t) i := by
  unfold anchorSlackMin
  exact Finset.inf'_le (fun i : Fin (3 * r + 1) => slackOf r t (anchorPoint r t) i)
    (Finset.mem_univ i)

def slackCap (r : ℕ) (t : ℝ) : ℝ :=
  t ^ 2 + ↑(2 * r) * t * bigBound t r

lemma slackCap_pos {t : ℝ} (ht : 1 < t) (r : ℕ) : 0 < slackCap r t := by
  unfold slackCap bigBound
  positivity

lemma slack_le_cap {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : x ∈ closedSet r t) (i : Fin (3 * r + 1)) :
    slackOf r t x i ≤ slackCap r t := by
  simpa [slackCap] using slack_le hr ht hx i

noncomputable def barrierDelta (r : ℕ) (t μ : ℝ) : ℝ :=
  min (anchorSlackMin r t)
    (exp (-barrier r t μ (anchorPoint r t) / μ -
      (↑(3 * r + 1) - 1) * log (slackCap r t) - 1))

lemma barrierDelta_pos {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (_hμ : 0 < μ) :
    0 < barrierDelta r t μ := by
  unfold barrierDelta
  exact lt_min (anchorSlackMin_pos hr ht) (exp_pos _)

def safeSet (r : ℕ) (t μ : ℝ) : Set (Space (2 * r)) :=
  {x | ∀ i : Fin (3 * r + 1), barrierDelta r t μ ≤ slackOf r t x i}

lemma anchor_mem_safe {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    anchorPoint r t ∈ safeSet r t μ := by
  intro i
  exact le_trans (min_le_left _ _) (anchorSlackMin_le t i)

lemma safe_subset_strict {r : ℕ} {t μ : ℝ} (hδ : 0 < barrierDelta r t μ) :
    safeSet r t μ ⊆ strictSet r t := by
  intro x hx i
  have hpos : 0 < slackOf r t x i := lt_of_lt_of_le hδ (hx i)
  unfold slackOf at hpos
  linarith

lemma safe_subset_closed {r : ℕ} {t μ : ℝ} (hδ : 0 < barrierDelta r t μ) :
    safeSet r t μ ⊆ closedSet r t :=
  (safe_subset_strict hδ).trans (strict_subset_closed t)

lemma safeSet_closed {r : ℕ} (t μ : ℝ) : IsClosed (safeSet r t μ) := by
  rw [show safeSet r t μ = ⋂ i, {x | barrierDelta r t μ ≤ slackOf r t x i} by
    ext x; simp [safeSet]]
  refine isClosed_iInter ?_
  intro i
  exact isClosed_le continuous_const (continuous_slack r t i)

lemma safeSet_compact {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    IsCompact (safeSet r t μ) := by
  exact (polytope_compact hr ht).of_isClosed_subset (safeSet_closed t μ)
    (safe_subset_closed (barrierDelta_pos hr ht hμ))

lemma barrier_continuousOn_safe {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ}
    (hμ : 0 < μ) : ContinuousOn (barrier r t μ) (safeSet r t μ) := by
  have hδ : 0 < barrierDelta r t μ := barrierDelta_pos hr ht hμ
  have hlog : ContinuousOn (fun x => ∑ i : Fin (3 * r + 1), log (slackOf r t x i))
      (safeSet r t μ) :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      ((continuous_slack r t i).continuousOn).log fun x hx =>
        (lt_of_lt_of_le hδ (hx i)).ne'
  unfold barrier
  exact (Continuous.inner continuous_const continuous_id).continuousOn.sub
    (continuousOn_const.mul hlog)

lemma exists_barrier_min {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    ∃ x : Space (2 * r), x ∈ strictSet r t ∧
      IsMinOn (fun y => inner ℝ (objective r) y -
        μ * ∑ i : Fin (3 * r + 1), log (rhs r t i - inner ℝ (row r t i) y))
        (strictSet r t) x := by
  have hδ : 0 < barrierDelta r t μ := barrierDelta_pos hr ht hμ
  have hK : (safeSet r t μ).Nonempty := ⟨anchorPoint r t, anchor_mem_safe hr ht hμ⟩
  obtain ⟨x, hxK, hxMin⟩ := (safeSet_compact hr ht hμ).exists_isMinOn hK
    (barrier_continuousOn_safe hr ht hμ)
  have hxS : x ∈ strictSet r t := safe_subset_strict hδ hxK
  rw [IsMinOn, IsMinFilter, Filter.Eventually, Filter.mem_principal] at hxMin
  have hanchor : barrier r t μ x ≤ barrier r t μ (anchorPoint r t) :=
    hxMin (anchor_mem_safe hr ht hμ)
  have hUpos : 0 < slackCap r t := slackCap_pos ht r
  have houtside : ∀ y ∈ strictSet r t, y ∉ safeSet r t μ →
      barrier r t μ (anchorPoint r t) < barrier r t μ y := by
    intro y hy hyK
    have hyC : y ∈ closedSet r t := strict_subset_closed t hy
    have hypos : ∀ i, 0 < slackOf r t y i := by
      intro i
      have hlt : inner ℝ (row r t i) y < rhs r t i := by simpa [strictSet, strictRegion] using hy i
      unfold slackOf
      linarith
    obtain ⟨j, hj⟩ : ∃ j : Fin (3 * r + 1), slackOf r t y j < barrierDelta r t μ := by
      by_contra hnone
      push_neg at hnone
      exact hyK hnone
    set nR : ℝ := ↑(3 * r + 1)
    set U := slackCap r t
    set Aexp : ℝ := log (slackOf r t y j) + (nR - 1) * log U
    have hlogj : log (slackOf r t y j) < log (barrierDelta r t μ) :=
      log_lt_log (hypos j) hj
    have hδle : barrierDelta r t μ ≤
        exp (-barrier r t μ (anchorPoint r t) / μ - (nR - 1) * log U - 1) := by
      simpa [barrierDelta, nR, U] using min_le_right (anchorSlackMin r t)
        (exp (-barrier r t μ (anchorPoint r t) / μ - (↑(3 * r + 1) - 1) * log (slackCap r t) - 1))
    have hlogδ : log (barrierDelta r t μ) ≤
        -barrier r t μ (anchorPoint r t) / μ - (nR - 1) * log U - 1 := by
      have hlogle := log_le_log hδ hδle
      simpa [log_exp] using hlogle
    have hrest : ∑ i ∈ Finset.univ.erase j, log (slackOf r t y i) ≤
        ∑ i ∈ Finset.univ.erase j, log U := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact log_le_log (hypos i) (slack_le_cap hr ht hyC i)
    have hcard : ↑((Finset.univ.erase j).card) = nR - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have hsub : (1 : ℕ) ≤ 3 * r + 1 := by omega
      rw [Nat.cast_sub hsub]
      simp [nR]
    have hconst : ∑ i ∈ Finset.univ.erase j, log U = (nR - 1) * log U := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => log (slackOf r t y i))
      (Finset.mem_univ j)
    have hsumle : ∑ i : Fin (3 * r + 1), log (slackOf r t y i) ≤ Aexp := by
      rw [← hsplit]
      have : ∑ i ∈ Finset.univ.erase j, log (slackOf r t y i) ≤ (nR - 1) * log U := by
        linarith
      simp [Aexp]
      linarith
    have hobj : 0 ≤ inner ℝ (objective r) y := objective_nonneg hr ht hyC
    have hlow : -μ * ∑ i : Fin (3 * r + 1), log (slackOf r t y i) ≤ barrier r t μ y := by
      unfold barrier
      linarith
    have hmul : -μ * Aexp ≤ -μ * ∑ i : Fin (3 * r + 1), log (slackOf r t y i) :=
      mul_le_mul_of_nonpos_left hsumle (by linarith : -μ ≤ 0)
    have hAδ : Aexp < log (barrierDelta r t μ) + (nR - 1) * log U := by
      simp [Aexp]
      linarith
    have hstrict : -μ * (log (barrierDelta r t μ) + (nR - 1) * log U) < -μ * Aexp :=
      mul_lt_mul_of_neg_left hAδ (by linarith : -μ < 0)
    have hbound : barrier r t μ (anchorPoint r t) + μ ≤
        -μ * (log (barrierDelta r t μ) + (nR - 1) * log U) := by
      have hlin : log (barrierDelta r t μ) + (nR - 1) * log U ≤
          -barrier r t μ (anchorPoint r t) / μ - 1 := by
        linarith
      have hneg : -μ * (-barrier r t μ (anchorPoint r t) / μ - 1) ≤
          -μ * (log (barrierDelta r t μ) + (nR - 1) * log U) :=
        mul_le_mul_of_nonpos_left hlin (by linarith : -μ ≤ 0)
      have hrewrite : -μ * (-barrier r t μ (anchorPoint r t) / μ - 1) =
          barrier r t μ (anchorPoint r t) + μ := by
        field_simp [hμ.ne']
        ring
      linarith
    linarith
  have hglob : IsMinOn (barrier r t μ) (strictSet r t) x := by
    rw [IsMinOn, IsMinFilter, Filter.Eventually, Filter.mem_principal]
    intro y hy
    by_cases hyK : y ∈ safeSet r t μ
    · exact hxMin hyK
    · exact le_of_lt (hanchor.trans_lt (houtside y hy hyK))
  have hfun : barrier r t μ = fun y => inner ℝ (objective r) y -
      μ * ∑ i : Fin (3 * r + 1), log (rhs r t i - inner ℝ (row r t i) y) := by
    ext y
    simp [barrier, slackOf]
  rw [hfun] at hglob
  exact ⟨x, hxS, hglob⟩

lemma exists_barrier_point {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    ∃ x : Space (2 * r), x ∈ strictSet r t ∧ IsMinOn (barrier r t μ) (strictSet r t) x := by
  obtain ⟨x, hx, hmin⟩ := exists_barrier_min hr ht hμ
  refine ⟨x, hx, ?_⟩
  have hfun : barrier r t μ = fun y => inner ℝ (objective r) y -
      μ * ∑ i : Fin (3 * r + 1), log (rhs r t i - inner ℝ (row r t i) y) := by
    ext y
    simp [barrier, slackOf]
  rw [hfun]
  exact hmin

lemma strict_slack_pos {r : ℕ} {t : ℝ} {x : Space (2 * r)} (hx : x ∈ strictSet r t)
    (i : Fin (3 * r + 1)) : 0 < slackOf r t x i := by
  have hlt : inner ℝ (row r t i) x < rhs r t i := by
    simpa [strictSet, strictRegion] using hx i
  unfold slackOf
  linarith

lemma stationarity {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ strictSet r t)
    (hmin : IsMinOn (barrier r t μ) (strictSet r t) x) (v : Space (2 * r)) :
    inner ℝ (objective r) v +
      ∑ i : Fin (3 * r + 1), (μ / slackOf r t x i) * inner ℝ (row r t i) v = 0 := by
  have hloc : IsLocalMin (barrier r t μ) x :=
    hmin.isLocalMin ((strictSet_open t).mem_nhds hx)
  let g : ℝ → Space (2 * r) := fun s => x + s • v
  have hg0 : g 0 = x := by simp [g, zero_smul]
  have hgcont : Continuous g :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hloc0 : IsLocalMin (barrier r t μ) (g 0) := by simpa [hg0] using hloc
  have hgloc : IsLocalMin (barrier r t μ ∘ g) 0 :=
    hloc0.comp_continuous hgcont.continuousAt
  have hpath : HasDerivAt g v 0 := by
    have hsmul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (hasDerivAt_const_add_iff x).2 hsmul
  have hobj : HasDerivAt (fun s => inner ℝ (objective r) (g s)) (inner ℝ (objective r) v) 0 := by
    have h := HasDerivAt.inner ℝ (hasDerivAt_const 0 (objective r)) hpath
    simp [inner_zero_left] at h
    exact h
  have hslack : ∀ i, HasDerivAt (fun s => slackOf r t (g s) i)
      (-inner ℝ (row r t i) v) 0 := by
    intro i
    have hc := hasDerivAt_const (0 : ℝ) (rhs r t i)
    have hi := HasDerivAt.inner ℝ (hasDerivAt_const 0 (row r t i)) hpath
    have hs := hc.sub hi
    simp [slackOf, inner_zero_left] at hs
    exact hs
  have hpos : ∀ i, 0 < slackOf r t x i := fun i => strict_slack_pos hx i
  have hlog : ∀ i, HasDerivAt (fun s => log (slackOf r t (g s) i))
      ((-inner ℝ (row r t i) v) / slackOf r t x i) 0 := by
    intro i
    have hne : slackOf r t (g 0) i ≠ 0 := by
      rw [hg0]
      exact (hpos i).ne'
    have h := (hslack i).log hne
    rw [hg0] at h
    exact h
  have hsum : HasDerivAt (fun s => ∑ i : Fin (3 * r + 1), log (slackOf r t (g s) i))
      (∑ i : Fin (3 * r + 1), (-inner ℝ (row r t i) v) / slackOf r t x i) 0 :=
    HasDerivAt.fun_sum fun i _ => hlog i
  have hbar : HasDerivAt (fun s => barrier r t μ (g s))
      (inner ℝ (objective r) v -
        μ * ∑ i : Fin (3 * r + 1), (-inner ℝ (row r t i) v) / slackOf r t x i) 0 := by
    unfold barrier
    exact hobj.sub (hsum.const_mul μ)
  have hzero := hgloc.hasDerivAt_eq_zero hbar
  have hrewrite : inner ℝ (objective r) v -
      μ * ∑ i : Fin (3 * r + 1), (-inner ℝ (row r t i) v) / slackOf r t x i =
      inner ℝ (objective r) v +
        ∑ i : Fin (3 * r + 1), (μ / slackOf r t x i) * inner ℝ (row r t i) v := by
    have hneg : ∑ i : Fin (3 * r + 1), (-inner ℝ (row r t i) v) / slackOf r t x i =
        -(∑ i : Fin (3 * r + 1), inner ℝ (row r t i) v / slackOf r t x i) := by
      simp [neg_div, Finset.sum_neg_distrib]
    rw [hneg]
    have h1 : inner ℝ (objective r) v -
        μ * -(∑ i : Fin (3 * r + 1), inner ℝ (row r t i) v / slackOf r t x i) =
        inner ℝ (objective r) v +
          μ * ∑ i : Fin (3 * r + 1), inner ℝ (row r t i) v / slackOf r t x i := by
      ring
    rw [h1, Finset.mul_sum]
    refine congrArg (fun s => inner ℝ (objective r) v + s) ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    field_simp [(hpos i).ne']
  linarith

lemma slack_zero (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) :
    slackOf r t 0 i = rhs r t i := by
  simp [slackOf, inner_zero_right]

lemma rhs_nonneg {r : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : Fin (3 * r + 1)) : 0 ≤ rhs r t i := by
  simp only [rhs]
  split_ifs <;> nlinarith

lemma slack_ratio_sum {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ strictSet r t)
    (hmin : IsMinOn (barrier r t μ) (strictSet r t) x) (z : Space (2 * r)) :
    ∑ i : Fin (3 * r + 1), slackOf r t z i / slackOf r t x i =
      ↑(3 * r + 1) + (inner ℝ (objective r) z - inner ℝ (objective r) x) / μ := by
  have hv := stationarity hr ht hμ hx hmin (z - x)
  have hpair : ∀ i, inner ℝ (row r t i) (z - x) =
      slackOf r t x i - slackOf r t z i := by
    intro i
    rw [inner_sub_right]
    unfold slackOf
    ring
  rw [inner_sub_right] at hv
  simp only [hpair] at hv
  have hterm : ∀ i, (μ / slackOf r t x i) * (slackOf r t x i - slackOf r t z i) =
      μ - μ * slackOf r t z i / slackOf r t x i := by
    intro i
    field_simp [(strict_slack_pos hx i).ne']
  simp only [hterm] at hv
  have hsplit : ∑ i : Fin (3 * r + 1), (μ - μ * slackOf r t z i / slackOf r t x i) =
      ↑(3 * r + 1) * μ - μ * ∑ i : Fin (3 * r + 1), slackOf r t z i / slackOf r t x i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    ring
  rw [hsplit] at hv
  field_simp [hμ.ne'] at hv ⊢
  linarith

lemma minimizer_head {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ strictSet r t)
    (hmin : IsMinOn (barrier r t μ) (strictSet r t) x) :
    natCoord x 0 ≤ ↑(3 * r + 1) * μ := by
  have hsum := slack_ratio_sum hr ht hμ hx hmin 0
  have hnn : 0 ≤ ∑ i : Fin (3 * r + 1), slackOf r t 0 i / slackOf r t x i := by
    refine Finset.sum_nonneg ?_
    intro i _
    rw [slack_zero]
    exact div_nonneg (rhs_nonneg (by linarith) i) (le_of_lt (strict_slack_pos hx i))
  rw [inner_zero_right, inner_objective (by omega) t x] at hsum
  rw [hsum, zero_sub, neg_div] at hnn
  exact (div_le_iff₀ hμ).mp (by linarith)

/-! ### Sharp coordinate bounds on a minimizer -/

def cBound (n j : ℕ) : ℝ := (n : ℝ) * (2 : ℝ) ^ j

lemma cBound_zero (n : ℕ) : cBound n 0 = (n : ℝ) := by
  simp [cBound]

lemma cBound_succ (n j : ℕ) : cBound n (j + 1) = 2 * cBound n j := by
  unfold cBound
  rw [pow_succ]
  ring

lemma cBound_nonneg (n j : ℕ) : 0 ≤ cBound n j := by
  unfold cBound
  positivity

lemma cBound_mono (n j₁ j₂ : ℕ) (h : j₁ ≤ j₂) : cBound n j₁ ≤ cBound n j₂ := by
  unfold cBound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
    (Nat.cast_nonneg n)

lemma rpow_mul_rpow {t : ℝ} (ht : 0 < t) (e : ℝ) : t * t ^ e = t ^ (1 + e) := by
  calc
    t * t ^ e = t ^ (1 : ℝ) * t ^ e := by rw [Real.rpow_one]
    _ = t ^ ((1 : ℝ) + e) := by rw [← Real.rpow_add ht]

lemma path_coord_bound {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {lam : ℝ}
    (_h0 : 0 ≤ lam) (_h2 : lam ≤ 2) {x : Space (2 * r)} (hx : x ∈ strictSet r t)
    (hmin : IsMinOn (barrier r t (t ^ lam)) (strictSet r t) x) :
    ∀ j, j ≤ r - 1 →
      natCoord x (2 * j) ≤ cBound (3 * r + 1) j * t ^ (uExp lam j) ∧
        natCoord x (2 * j + 1) ≤ cBound (3 * r + 1) j * t ^ (vExp lam j) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hμ : 0 < t ^ lam := Real.rpow_pos_of_pos ht0 lam
  have hclosed : ∀ i, inner ℝ (row r t i) x ≤ rhs r t i := fun i => le_of_lt (hx i)
  have hnn : ∀ e : ℝ, 0 ≤ t ^ e := fun e => Real.rpow_nonneg (le_of_lt ht0) e
  intro j
  induction j with
  | zero =>
      intro _
      constructor
      · have hhead := minimizer_head hr ht hμ hx hmin
        simpa [cBound_zero, uExp_zero] using hhead
      · have hv := feas_headV hclosed (by omega)
        have hn : (1 : ℝ) ≤ ↑(3 * r + 1) := by
          exact_mod_cast (show (1 : ℕ) ≤ 3 * r + 1 by omega)
        rw [cBound_zero, vExp_zero, Real.rpow_one]
        calc
          natCoord x 1 ≤ t := hv
          _ = 1 * t := by ring
          _ ≤ ↑(3 * r + 1) * t := mul_le_mul_of_nonneg_right hn (le_of_lt ht0)
  | succ j ih =>
      intro hj
      have ihj := ih (by omega)
      set n : ℕ := 3 * r + 1
      have hCu := feas_stepU hr hclosed (j + 1) (by omega) (by omega)
      have hCv := feas_stepV hr hclosed (j + 1) (by omega) (by omega)
      have hCw := feas_stepW hr hclosed (j + 1) (by omega) (by omega)
      have hidxU : 2 * (j + 1) - 2 = 2 * j := by omega
      have hidxV : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have hu_from_u : natCoord x (2 * (j + 1)) ≤ t * natCoord x (2 * j) := by
        simpa [hidxU] using hCu
      have hu_from_v : natCoord x (2 * (j + 1)) ≤ t * natCoord x (2 * j + 1) := by
        simpa [hidxV] using hCv
      have hw : natCoord x (2 * (j + 1) + 1) ≤
          t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
            (natCoord x (2 * j) + natCoord x (2 * j + 1)) := by
        simpa [hidxU, hidxV] using hCw
      have hC : 0 ≤ cBound n j := cBound_nonneg n j
      constructor
      · rcases le_total (uExp lam j) (vExp lam j) with hle | hle
        · have hmin_eq : min (uExp lam j) (vExp lam j) = uExp lam j := min_eq_left hle
          have hstep : natCoord x (2 * (j + 1)) ≤ cBound n j * t ^ (uExp lam (j + 1)) := by
            calc
              natCoord x (2 * (j + 1)) ≤ t * natCoord x (2 * j) := hu_from_u
              _ ≤ t * (cBound n j * t ^ (uExp lam j)) :=
                  mul_le_mul_of_nonneg_left ihj.1 (le_of_lt ht0)
              _ = cBound n j * (t * t ^ (uExp lam j)) := by ring
              _ = cBound n j * t ^ (1 + uExp lam j) := by rw [rpow_mul_rpow ht0]
              _ = cBound n j * t ^ (uExp lam (j + 1)) := by rw [uExp_succ, hmin_eq]
          calc
            natCoord x (2 * (j + 1)) ≤ cBound n j * t ^ (uExp lam (j + 1)) := hstep
            _ ≤ (2 * cBound n j) * t ^ (uExp lam (j + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith [hC]) (hnn _)
            _ = cBound n (j + 1) * t ^ (uExp lam (j + 1)) := by rw [← cBound_succ]
        · have hmin_eq : min (uExp lam j) (vExp lam j) = vExp lam j := min_eq_right hle
          have hstep : natCoord x (2 * (j + 1)) ≤ cBound n j * t ^ (uExp lam (j + 1)) := by
            calc
              natCoord x (2 * (j + 1)) ≤ t * natCoord x (2 * j + 1) := hu_from_v
              _ ≤ t * (cBound n j * t ^ (vExp lam j)) :=
                  mul_le_mul_of_nonneg_left ihj.2 (le_of_lt ht0)
              _ = cBound n j * (t * t ^ (vExp lam j)) := by ring
              _ = cBound n j * t ^ (1 + vExp lam j) := by rw [rpow_mul_rpow ht0]
              _ = cBound n j * t ^ (uExp lam (j + 1)) := by rw [uExp_succ, hmin_eq]
          calc
            natCoord x (2 * (j + 1)) ≤ cBound n j * t ^ (uExp lam (j + 1)) := hstep
            _ ≤ (2 * cBound n j) * t ^ (uExp lam (j + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith [hC]) (hnn _)
            _ = cBound n (j + 1) * t ^ (uExp lam (j + 1)) := by rw [← cBound_succ]
      · have htu : t ^ (uExp lam j) ≤ t ^ (max (uExp lam j) (vExp lam j)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)
        have htv : t ^ (vExp lam j) ≤ t ^ (max (uExp lam j) (vExp lam j)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right _ _)
        have hu' : natCoord x (2 * j) ≤ cBound n j * t ^ (max (uExp lam j) (vExp lam j)) :=
          le_trans ihj.1 (mul_le_mul_of_nonneg_left htu hC)
        have hv' : natCoord x (2 * j + 1) ≤
            cBound n j * t ^ (max (uExp lam j) (vExp lam j)) :=
          le_trans ihj.2 (mul_le_mul_of_nonneg_left htv hC)
        have hsum : natCoord x (2 * j) + natCoord x (2 * j + 1) ≤
            2 * cBound n j * t ^ (max (uExp lam j) (vExp lam j)) := by linarith
        have hcoeff : 0 ≤ t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) := hnn _
        calc
          natCoord x (2 * (j + 1) + 1) ≤
              t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
                (natCoord x (2 * j) + natCoord x (2 * j + 1)) := hw
          _ ≤ t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
                (2 * cBound n j * t ^ (max (uExp lam j) (vExp lam j))) :=
              mul_le_mul_of_nonneg_left hsum hcoeff
          _ = 2 * cBound n j *
                (t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) * t ^ (max (uExp lam j) (vExp lam j))) := by ring
          _ = 2 * cBound n j * t ^ ((1 - (1 / 2 : ℝ) ^ (j + 1)) +
                max (uExp lam j) (vExp lam j)) := by rw [← Real.rpow_add ht0]
          _ = cBound n (j + 1) * t ^ (vExp lam (j + 1)) := by rw [cBound_succ, vExp_succ]

/-! ### Comparison point -/

def tildeCoord (t lam : ℝ) (k : ℕ) : ℝ :=
  if Even k then
    (1 / 2 : ℝ) ^ (k / 2 + 1) * t ^ (uExp lam (k / 2))
  else
    (1 / 2 : ℝ) ^ (k / 2 + 1) * t ^ (vExp lam (k / 2))

lemma tilde_even (t lam : ℝ) (j : ℕ) :
    tildeCoord t lam (2 * j) = (1 / 2 : ℝ) ^ (j + 1) * t ^ (uExp lam j) := by
  have hE : Even (2 * j) := ⟨j, Nat.two_mul j⟩
  rw [tildeCoord, if_pos hE]
  have hdiv : 2 * j / 2 = j := by omega
  rw [hdiv]

lemma tilde_odd (t lam : ℝ) (j : ℕ) :
    tildeCoord t lam (2 * j + 1) = (1 / 2 : ℝ) ^ (j + 1) * t ^ (vExp lam j) := by
  have hO : ¬ Even (2 * j + 1) := by
    intro h
    rcases h with ⟨m, hm⟩
    omega
  rw [tildeCoord, if_neg hO]
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [hdiv]

lemma tilde_coord_pos {t lam : ℝ} (ht : 0 < t) (k : ℕ) : 0 < tildeCoord t lam k := by
  unfold tildeCoord
  split_ifs
  · exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) (Real.rpow_pos_of_pos ht _)
  · exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) (Real.rpow_pos_of_pos ht _)

lemma tilde_head_u_lt {t lam : ℝ} (ht : 1 < t) (h2 : lam ≤ 2) :
    tildeCoord t lam 0 < t ^ 2 := by
  have hzero : (0 : ℕ) = 2 * 0 := by omega
  rw [hzero, tilde_even, uExp_zero, pow_one]
  have ht0 : 0 < t := by linarith
  have hle : t ^ lam ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) h2
  have heq : t ^ (2 : ℝ) = t ^ 2 := by
    have hcast : (2 : ℝ) = ↑(2 : ℕ) := by norm_num
    rw [hcast, Real.rpow_natCast]
  calc
    (1 / 2) * t ^ lam ≤ (1 / 2) * t ^ (2 : ℝ) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ < 1 * t ^ (2 : ℝ) :=
      mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) (Real.rpow_pos_of_pos ht0 _)
    _ = t ^ 2 := by rw [heq]; ring

lemma tilde_head_v_lt {t lam : ℝ} (ht : 1 < t) : tildeCoord t lam 1 < t := by
  have hone : (1 : ℕ) = 2 * 0 + 1 := by omega
  rw [hone, tilde_odd, vExp_zero, pow_one, Real.rpow_one]
  have ht0 : 0 < t := by linarith
  linarith

lemma tilde_step_u_lt {t lam : ℝ} (ht : 1 < t) (j : ℕ) (hj : 1 ≤ j) :
    tildeCoord t lam (2 * j) < t * tildeCoord t lam (2 * j - 2) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hjm : 2 * j - 2 = 2 * (j - 1) := by omega
  have hsucc : (j - 1) + 1 = j := by omega
  rw [hjm]
  rw [tilde_even t lam j, tilde_even t lam (j - 1), hsucc]
  have hchild : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]
    ring
  have hu : uExp lam j ≤ 1 + uExp lam (j - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [uExp_succ]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    linarith [min_le_left (uExp lam i) (vExp lam i)]
  have hrpow : t ^ (uExp lam j) ≤ t ^ (1 + uExp lam (j - 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hu
  have hpos : 0 < (1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1)) :=
    mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos ht0 _)
  calc
    (1 / 2 : ℝ) ^ (j + 1) * t ^ (uExp lam j)
        = (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam j)) := by rw [hchild]; ring
    _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (1 + uExp lam (j - 1))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (pow_nonneg (by norm_num) _)) (by norm_num)
    _ = (1 / 2) * (t * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1)))) := by
          rw [← rpow_mul_rpow ht0]
          ring
    _ < 1 * (t * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1)))) :=
          mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) (mul_pos ht0 hpos)
    _ = t * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1))) := by ring

lemma tilde_step_v_lt {t lam : ℝ} (ht : 1 < t) (j : ℕ) (hj : 1 ≤ j) :
    tildeCoord t lam (2 * j) < t * tildeCoord t lam (2 * j - 1) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hjm : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
  have hsucc : (j - 1) + 1 = j := by omega
  rw [hjm, tilde_even t lam j, tilde_odd t lam (j - 1), hsucc]
  have hchild : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]
    ring
  have hv : uExp lam j ≤ 1 + vExp lam (j - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [uExp_succ]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    linarith [min_le_right (uExp lam i) (vExp lam i)]
  have hrpow : t ^ (uExp lam j) ≤ t ^ (1 + vExp lam (j - 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hv
  have hpos : 0 < (1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1)) :=
    mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos ht0 _)
  calc
    (1 / 2 : ℝ) ^ (j + 1) * t ^ (uExp lam j)
        = (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam j)) := by rw [hchild]; ring
    _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (1 + vExp lam (j - 1))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (pow_nonneg (by norm_num) _)) (by norm_num)
    _ = (1 / 2) * (t * ((1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1)))) := by
          rw [← rpow_mul_rpow ht0]
          ring
    _ < 1 * (t * ((1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1)))) :=
          mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) (mul_pos ht0 hpos)
    _ = t * ((1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1))) := by ring

lemma tilde_step_w_lt {t lam : ℝ} (ht : 1 < t) (j : ℕ) (hj : 1 ≤ j) :
    tildeCoord t lam (2 * j + 1) <
      t ^ (1 - (1 / 2 : ℝ) ^ j) *
        (tildeCoord t lam (2 * j - 2) + tildeCoord t lam (2 * j - 1)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hju : 2 * j - 2 = 2 * (j - 1) := by omega
  have hjv : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
  have hsucc : (j - 1) + 1 = j := by omega
  rw [tilde_odd t lam j, hju, hjv, tilde_even t lam (j - 1), tilde_odd t lam (j - 1), hsucc]
  set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j)
  have hv : vExp lam j = (1 - (1 / 2 : ℝ) ^ j) + max (uExp lam (j - 1)) (vExp lam (j - 1)) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [vExp_succ]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
  have hsplit : t ^ (vExp lam j) =
      coeff * t ^ (max (uExp lam (j - 1)) (vExp lam (j - 1))) := by
    rw [hv]
    exact Real.rpow_add ht0 _ _
  have hchild : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]
    ring
  have hmaxu : t ^ (max (uExp lam (j - 1)) (vExp lam (j - 1))) ≤
      t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1)) := by
    rcases le_total (uExp lam (j - 1)) (vExp lam (j - 1)) with hle | hle
    · rw [max_eq_right hle]
      have : 0 ≤ t ^ (uExp lam (j - 1)) := Real.rpow_nonneg (le_of_lt ht0) _
      linarith
    · rw [max_eq_left hle]
      have : 0 ≤ t ^ (vExp lam (j - 1)) := Real.rpow_nonneg (le_of_lt ht0) _
      linarith
  have hpos : 0 < coeff * ((1 / 2 : ℝ) ^ j *
      (t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1)))) := by
    refine mul_pos (Real.rpow_pos_of_pos ht0 _) ?_
    refine mul_pos (pow_pos (by norm_num) _) ?_
    exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (le_of_lt ht0) _)
      (Real.rpow_pos_of_pos ht0 _)
  calc
    (1 / 2 : ℝ) ^ (j + 1) * t ^ (vExp lam j)
        = (1 / 2) * (1 / 2 : ℝ) ^ j *
            (coeff * t ^ (max (uExp lam (j - 1)) (vExp lam (j - 1)))) := by
          rw [hchild, hsplit]
    _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ j *
          (coeff * (t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hmaxu (Real.rpow_nonneg (le_of_lt ht0) _)
    _ = (1 / 2) * (coeff * ((1 / 2 : ℝ) ^ j *
          (t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1))))) := by ring
    _ < 1 * (coeff * ((1 / 2 : ℝ) ^ j *
          (t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1))))) :=
          mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) hpos
    _ = coeff * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1)) +
          (1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1))) := by ring

def tildePoint (r : ℕ) (t lam : ℝ) : Space (2 * r) :=
  WithLp.toLp 2 (fun k : Fin (2 * r) => tildeCoord t lam k.val)

lemma tilde_nat {r : ℕ} (t lam : ℝ) (k : ℕ) (hk : k < 2 * r) :
    natCoord (tildePoint r t lam) k = tildeCoord t lam k := by
  rw [natCoord_of_lt _ _ hk]
  simp [tildePoint]

lemma tilde_strict {r : ℕ} (hr : 2 ≤ r) {t lam : ℝ} (ht : 1 < t) (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    tildePoint r t lam ∈ strictSet r t := by
  intro i
  set z := tildePoint r t lam
  have ht0 : 0 < t := by linarith
  by_cases h0i : i.val = 0
  · have hinner : inner ℝ (row r t i) z = tildeCoord t lam 0 := by
      rw [inner_headU t z i h0i ⟨0, by omega⟩ rfl, fin_natCoord, tilde_nat t lam 0 (by omega)]
    rw [hinner]
    have hrhs : rhs r t i = t ^ 2 := by simp [rhs, h0i]
    linarith [tilde_head_u_lt (lam := lam) ht h2]
  · by_cases h1i : i.val = 1
    · have hinner : inner ℝ (row r t i) z = tildeCoord t lam 1 := by
        rw [inner_headV (by omega) t z i h1i ⟨1, by omega⟩ rfl, fin_natCoord,
          tilde_nat t lam 1 (by omega)]
      rw [hinner]
      have hrhs : rhs r t i = t := by simp [rhs, h0i, h1i]
      linarith [tilde_head_v_lt (lam := lam) ht]
    · by_cases htU : i.val = 3 * r - 1
      · have hinner : inner ℝ (row r t i) z = -tildeCoord t lam (2 * r - 2) := by
          rw [inner_tailU (by omega) t z i htU ⟨2 * r - 2, by omega⟩ rfl, fin_natCoord,
            tilde_nat t lam (2 * r - 2) (by omega)]
        rw [hinner]
        have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0i, if_neg h1i]
        have hpos := tilde_coord_pos (lam := lam) ht0 (2 * r - 2)
        linarith
      · by_cases htV : i.val = 3 * r
        · have hinner : inner ℝ (row r t i) z = -tildeCoord t lam (2 * r - 1) := by
            rw [inner_tailV (by omega) t z i htV ⟨2 * r - 1, by omega⟩ rfl, fin_natCoord,
              tilde_nat t lam (2 * r - 1) (by omega)]
          rw [hinner]
          have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0i, if_neg h1i]
          have hpos := tilde_coord_pos (lam := lam) ht0 (2 * r - 1)
          linarith
        · have hj2 : levelIndex i.val ≤ r - 1 := levelIndex_le r i.val i.isLt h0i h1i htU htV
          have hj1 : 1 ≤ levelIndex i.val := levelIndex_pos i.val
          set j := levelIndex i.val
          have hi2 : 2 ≤ i.val := by omega
          have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0i, if_neg h1i]
          rcases (show kindIndex i.val = 0 ∨ kindIndex i.val = 1 ∨ kindIndex i.val = 2 by
              have : kindIndex i.val < 3 := by
                unfold kindIndex
                exact Nat.mod_lt _ (by decide)
              omega) with hk0 | hk1 | hk2
          · have hieq : i.val = 3 * j - 1 := by simpa [j] using index_kind0 i.val hk0 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            have hinner := inner_stepU hr t z j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, fin_natCoord z ku, fin_natCoord z kp, tilde_nat t lam (2 * j) (by omega),
              tilde_nat t lam (2 * j - 2) (by omega), hrhs]
            have hstep := tilde_step_u_lt (lam := lam) ht j hj1
            linarith
          · have hieq : i.val = 3 * j := by simpa [j] using index_kind1 i.val hk1 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := inner_stepV hr t z j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, fin_natCoord z ku, fin_natCoord z kp, tilde_nat t lam (2 * j) (by omega),
              tilde_nat t lam (2 * j - 1) (by omega), hrhs]
            have hstep := tilde_step_v_lt (lam := lam) ht j hj1
            linarith
          · have hieq : i.val = 3 * j + 1 := by simpa [j] using index_kind2 i.val hk2 hi2
            let kw : Fin (2 * r) := ⟨2 * j + 1, by omega⟩
            let ka : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            let kb : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := inner_stepW hr t z j hj1 hj2 i hieq kw ka kb rfl rfl rfl
            rw [hinner, fin_natCoord z kw, fin_natCoord z ka, fin_natCoord z kb,
              tilde_nat t lam (2 * j + 1) (by omega), tilde_nat t lam (2 * j - 2) (by omega),
              tilde_nat t lam (2 * j - 1) (by omega), hrhs]
            have hstep := tilde_step_w_lt (lam := lam) ht j hj1
            linarith

lemma slack_tail_coord {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r))
    (i : Fin (3 * r + 1)) (hi : i.val = 3 * r - 1 ∨ i.val = 3 * r)
    (k : Fin (2 * r)) (hk : k.val = 2 * r - 2 ∨ k.val = 2 * r - 1)
    (hpair : i.val = 3 * r - 1 ∧ k.val = 2 * r - 2 ∨ i.val = 3 * r ∧ k.val = 2 * r - 1) :
    slackOf r t x i = natCoord x k.val := by
  rcases hpair with hU | hV
  · unfold slackOf
    rw [inner_tailU hr t x i hU.1 k hU.2, fin_natCoord x k]
    have hrhs : rhs r t i = 0 := by
      have hi0 : i.val ≠ 0 := by omega
      have hi1 : i.val ≠ 1 := by omega
      simp only [rhs, if_neg hi0, if_neg hi1]
    rw [hrhs]
    ring
  · unfold slackOf
    rw [inner_tailV hr t x i hV.1 k hV.2, fin_natCoord x k]
    have hrhs : rhs r t i = 0 := by
      have hi0 : i.val ≠ 0 := by omega
      have hi1 : i.val ≠ 1 := by omega
      simp only [rhs, if_neg hi0, if_neg hi1]
    rw [hrhs]
    ring

/-! ### Dominant exponents and scales -/

def domCoord (r s : ℕ) : ℕ := if Even s then 2 * r - 1 else 2 * r - 2

def deltaExp (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ (r - 1)

def domExp (r s : ℕ) : ℝ := ↑(r - 1) + ((s : ℝ) + 1) * deltaExp r

def widthK (r : ℕ) : ℝ := ↑(3 * r + 1) * (2 : ℝ) ^ r

def floorL (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1)

lemma domExp_sub (r s : ℕ) :
    domExp r s - deltaExp r = ↑(r - 1) + (s : ℝ) * deltaExp r := by
  unfold domExp deltaExp
  ring

lemma domExp_succ (r τ : ℕ) (hτ : 1 ≤ τ) :
    domExp r τ = domExp r (τ - 1) + deltaExp r := by
  unfold domExp
  have hcast : (τ : ℝ) = ↑(τ - 1) + 1 := by
    rw [Nat.cast_sub hτ]
    ring
  rw [hcast]
  ring

lemma two_mul_sub_two (r : ℕ) (hr : 1 ≤ r) : 2 * (r - 1) = 2 * r - 2 := by
  have h : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have hadd : 2 * (r - 1) + 2 = 2 * r := by
    calc
      2 * (r - 1) + 2 = 2 * (r - 1) + 2 * 1 := by omega
      _ = 2 * ((r - 1) + 1) := by rw [← Nat.mul_add]
      _ = 2 * r := by rw [h]
  exact Nat.eq_sub_of_add_eq hadd

lemma domExp_spec (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    (if Even s then vExp (lamOf r s) (r - 1) else uExp (lamOf r s) (r - 1)) = domExp r s := by
  have h := dom_exponents r s hr hs
  unfold domExp deltaExp
  by_cases hE : Even s
  · rw [if_pos hE, h.2, if_pos hE]
    ring
  · rw [if_neg hE, h.1, if_neg hE]
    ring

lemma sibExp_spec (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    (if Even s then uExp (lamOf r s) (r - 1) else vExp (lamOf r s) (r - 1)) =
      domExp r s - deltaExp r := by
  have h := dom_exponents r s hr hs
  rw [domExp_sub]
  unfold deltaExp
  by_cases hE : Even s
  · rw [if_pos hE, h.1, if_pos hE]
    ring
  · rw [if_neg hE, h.2, if_neg hE]
    ring

lemma early_le_dom (r s j : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hj : j ≤ r - 2) :
    uExp (lamOf r s) j ≤ domExp r s - deltaExp r ∧
      vExp (lamOf r s) j ≤ domExp r s - deltaExp r := by
  rw [domExp_sub]
  unfold deltaExp
  exact early_exp_le r s j hr hs hj

lemma domCoord_succ_ne (r τ : ℕ) (hr : 1 ≤ r) :
    domCoord r τ ≠ domCoord r (τ + 1) := by
  unfold domCoord
  by_cases h : Even τ
  · have h' : ¬ Even (τ + 1) := by
      intro hE
      rcases h with ⟨a, ha⟩
      rcases hE with ⟨b, hb⟩
      omega
    rw [if_pos h, if_neg h']
    omega
  · have hO : Odd τ := Nat.not_even_iff_odd.mp h
    rcases hO with ⟨k, hk⟩
    have h' : Even (τ + 1) := ⟨k + 1, by rw [hk]; omega⟩
    rw [if_neg h, if_pos h']
    omega

lemma domCoord_pred_ne (r τ : ℕ) (hr : 1 ≤ r) (hτ : 1 ≤ τ) :
    domCoord r (τ - 1) ≠ domCoord r τ := by
  have h := domCoord_succ_ne r (τ - 1) hr
  simpa [Nat.sub_add_cancel hτ] using h

lemma coord_exp_le (r s k : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hk : k < 2 * r) :
    (if Even k then uExp (lamOf r s) (k / 2) else vExp (lamOf r s) (k / 2)) ≤
      (if k = domCoord r s then domExp r s else domExp r s - deltaExp r) := by
  by_cases hE : Even k
  · rcases hE with ⟨q, hq⟩
    have hkq : k = 2 * q := by rw [hq, Nat.two_mul]
    have hdiv : k / 2 = q := by omega
    rw [if_pos ⟨q, hq⟩, hdiv]
    by_cases hqL : q ≤ r - 2
    · have hne : k ≠ domCoord r s := by
        intro hkD
        rw [hkq] at hkD
        unfold domCoord at hkD
        by_cases hsE : Even s
        · rw [if_pos hsE] at hkD
          omega
        · rw [if_neg hsE] at hkD
          omega
      rw [if_neg hne]
      exact (early_le_dom r s q hr hs hqL).1
    · have hqE : q = r - 1 := by omega
      by_cases hsE : Even s
      · have hne : k ≠ domCoord r s := by
          rw [hkq, hqE]
          unfold domCoord
          rw [if_pos hsE]
          omega
        rw [if_neg hne, hqE]
        have hsib := sibExp_spec r s hr hs
        rw [if_pos hsE] at hsib
        exact le_of_eq hsib
      · have heq : k = domCoord r s := by
          rw [hkq, hqE]
          unfold domCoord
          rw [if_neg hsE]
          exact two_mul_sub_two r (by omega)
        rw [if_pos heq, hqE]
        have hd := domExp_spec r s hr hs
        rw [if_neg hsE] at hd
        exact le_of_eq hd
  · have hO : Odd k := Nat.not_even_iff_odd.mp hE
    rcases hO with ⟨q, hq⟩
    have hdiv : k / 2 = q := by omega
    rw [if_neg hE, hdiv]
    by_cases hqL : q ≤ r - 2
    · have hne : k ≠ domCoord r s := by
        intro hkD
        rw [hq] at hkD
        unfold domCoord at hkD
        by_cases hsE : Even s
        · rw [if_pos hsE] at hkD
          omega
        · rw [if_neg hsE] at hkD
          omega
      rw [if_neg hne]
      exact (early_le_dom r s q hr hs hqL).2
    · have hqE : q = r - 1 := by omega
      by_cases hsE : Even s
      · have heq : k = domCoord r s := by
          rw [hq, hqE]
          unfold domCoord
          rw [if_pos hsE]
          omega
        rw [if_pos heq, hqE]
        have hd := domExp_spec r s hr hs
        rw [if_pos hsE] at hd
        exact le_of_eq hd
      · have hne : k ≠ domCoord r s := by
          rw [hq, hqE]
          unfold domCoord
          rw [if_neg hsE]
          omega
        rw [if_neg hne, hqE]
        have hsib := sibExp_spec r s hr hs
        rw [if_neg hsE] at hsib
        exact le_of_eq hsib

lemma cBound_le_width (r j : ℕ) (hj : j ≤ r) : cBound (3 * r + 1) j ≤ widthK r := by
  unfold cBound widthK
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
    (Nat.cast_nonneg _)

lemma minimizer_coord_le {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t) {s k : ℕ}
    (hs : s ≤ 2 ^ (r - 1)) (hk : k < 2 * r) {x : Space (2 * r)} (hx : x ∈ strictSet r t)
    (hmin : IsMinOn (barrier r t (t ^ lamOf r s)) (strictSet r t) x) :
    natCoord x k ≤ widthK r *
      t ^ (if k = domCoord r s then domExp r s else domExp r s - deltaExp r) := by
  have hmem := lamOf_mem r s hs (by omega)
  have hexp := coord_exp_le r s k hr hs hk
  let j := k / 2
  have hj : j ≤ r - 1 := by omega
  have hb := path_coord_bound (by omega) ht hmem.1 hmem.2 hx hmin j hj
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hC := cBound_le_width r j (by omega)
  have hnn : 0 ≤ t ^ (if k = domCoord r s then domExp r s else domExp r s - deltaExp r) :=
    Real.rpow_nonneg (by linarith) _
  by_cases hE : Even k
  · rcases hE with ⟨q, hq⟩
    have hkq : k = 2 * q := by rw [hq, Nat.two_mul]
    have hqj : q = j := by simp [j, hkq]
    have hkj : k = 2 * j := by rw [hkq, hqj]
    have hbound := hb.1
    rw [← hkj] at hbound
    have hexp' : uExp (lamOf r s) j ≤
        if k = domCoord r s then domExp r s else domExp r s - deltaExp r := by
      rw [if_pos (show Even k from ⟨q, hq⟩)] at hexp
      have hdiv : k / 2 = j := by rw [hkj]; omega
      simpa [hdiv] using hexp
    calc
      natCoord x k ≤ cBound (3 * r + 1) j * t ^ (uExp (lamOf r s) j) := hbound
      _ ≤ widthK r * t ^ (uExp (lamOf r s) j) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)
      _ ≤ widthK r * t ^ (if k = domCoord r s then domExp r s else domExp r s - deltaExp r) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp')
            (by unfold widthK; positivity)
  · have hO : Odd k := Nat.not_even_iff_odd.mp hE
    rcases hO with ⟨q, hq⟩
    have hqj : q = j := by simp [j, hq]; omega
    have hkj : k = 2 * j + 1 := by rw [hq, hqj]
    have hbound := hb.2
    rw [← hkj] at hbound
    have hexp' : vExp (lamOf r s) j ≤
        if k = domCoord r s then domExp r s else domExp r s - deltaExp r := by
      simpa [hE, j, hq] using hexp
    calc
      natCoord x k ≤ cBound (3 * r + 1) j * t ^ (vExp (lamOf r s) j) := hbound
      _ ≤ widthK r * t ^ (vExp (lamOf r s) j) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)
      _ ≤ widthK r * t ^ (if k = domCoord r s then domExp r s else domExp r s - deltaExp r) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp')
            (by unfold widthK; positivity)

lemma coord_le_dom_scale {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t) {s k : ℕ}
    (hs : s ≤ 2 ^ (r - 1)) (hk : k < 2 * r) {x : Space (2 * r)} (hx : x ∈ strictSet r t)
    (hmin : IsMinOn (barrier r t (t ^ lamOf r s)) (strictSet r t) x) :
    natCoord x k ≤ widthK r * t ^ (domExp r s) := by
  have h := minimizer_coord_le hr ht hs hk hx hmin
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hδ : 0 ≤ deltaExp r := by unfold deltaExp; positivity
  have hexp : (if k = domCoord r s then domExp r s else domExp r s - deltaExp r) ≤ domExp r s := by
    split_ifs <;> linarith
  exact le_trans h (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp)
    (by unfold widthK; positivity))

lemma tilde_objective {r : ℕ} (hr : 1 ≤ r) (t lam : ℝ) :
    inner ℝ (objective r) (tildePoint r t lam) = (1 / 2) * t ^ lam := by
  rw [inner_objective hr t, tilde_nat t lam 0 (by omega)]
  have hE : Even (0 : ℕ) := ⟨0, by omega⟩
  rw [tildeCoord, if_pos hE]
  have hdiv : (0 : ℕ) / 2 = 0 := by omega
  rw [hdiv, uExp_zero, pow_one]

lemma slack_ratio_le {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ strictSet r t)
    (hmin : IsMinOn (barrier r t μ) (strictSet r t) x) {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2)
    (hμeq : μ = t ^ lam) (i : Fin (3 * r + 1)) :
    slackOf r t (tildePoint r t lam) i ≤ (↑(3 * r + 1) + 1) * slackOf r t x i := by
  have hz : tildePoint r t lam ∈ strictSet r t := tilde_strict hr ht h0 h2
  have hsum := slack_ratio_sum hr ht hμ hx hmin (tildePoint r t lam)
  have hxnn : 0 ≤ inner ℝ (objective r) x :=
    objective_nonneg hr ht (strict_subset_closed t hx)
  have hzobj : inner ℝ (objective r) (tildePoint r t lam) = μ / 2 := by
    rw [tilde_objective (by omega) t lam, hμeq]
    ring
  have hsum_le : ∑ j : Fin (3 * r + 1),
      slackOf r t (tildePoint r t lam) j / slackOf r t x j ≤ ↑(3 * r + 1) + 1 / 2 := by
    rw [hsum, hzobj]
    have hhalf : (μ / 2) / μ = 1 / 2 := by field_simp [hμ.ne']
    have hdiff : (μ / 2 - inner ℝ (objective r) x) / μ ≤ (μ / 2) / μ :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hμ)
    linarith
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (3 * r + 1))),
      0 ≤ slackOf r t (tildePoint r t lam) j / slackOf r t x j := by
    intro j _
    exact div_nonneg (le_of_lt (strict_slack_pos hz j)) (le_of_lt (strict_slack_pos hx j))
  have hterm : slackOf r t (tildePoint r t lam) i / slackOf r t x i ≤ ↑(3 * r + 1) + 1 / 2 :=
    le_trans (Finset.single_le_sum hnn (Finset.mem_univ i)) hsum_le
  have hpos : 0 < slackOf r t x i := strict_slack_pos hx i
  have hle : slackOf r t (tildePoint r t lam) i / slackOf r t x i ≤ ↑(3 * r + 1) + 1 := by
    linarith
  exact (div_le_iff₀ hpos).mp hle

lemma tilde_at_dom {r s : ℕ} (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (t : ℝ) :
    tildeCoord t (lamOf r s) (domCoord r s) = (1 / 2 : ℝ) ^ r * t ^ (domExp r s) := by
  by_cases hE : Even s
  · have hcoord : domCoord r s = 2 * (r - 1) + 1 := by
      unfold domCoord
      rw [if_pos hE]
      omega
    rw [hcoord, tilde_odd]
    have hpow : (r - 1) + 1 = r := by omega
    rw [hpow]
    have hd := domExp_spec r s hr hs
    rw [if_pos hE] at hd
    rw [hd]
  · have hcoord : domCoord r s = 2 * (r - 1) := by
      unfold domCoord
      rw [if_neg hE]
      omega
    rw [hcoord, tilde_even]
    have hpow : (r - 1) + 1 = r := by omega
    rw [hpow]
    have hd := domExp_spec r s hr hs
    rw [if_neg hE] at hd
    rw [hd]

lemma dom_lower {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t) {s : ℕ} (hs : s ≤ 2 ^ (r - 1))
    {x : Space (2 * r)} (hx : x ∈ strictSet r t)
    (hmin : IsMinOn (barrier r t (t ^ lamOf r s)) (strictSet r t) x) :
    floorL r * t ^ (domExp r s) ≤ natCoord x (domCoord r s) := by
  have hmem := lamOf_mem r s hs (by omega)
  set lam := lamOf r s
  set μ : ℝ := t ^ lam
  have hμ : 0 < μ := Real.rpow_pos_of_pos (by linarith) lam
  have htail : slackOf r t x (⟨if Even s then 3 * r else 3 * r - 1, by
      by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) =
      natCoord x (domCoord r s) ∧
      slackOf r t (tildePoint r t lam) (⟨if Even s then 3 * r else 3 * r - 1, by
      by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) =
      (1 / 2 : ℝ) ^ r * t ^ (domExp r s) := by
    by_cases hE : Even s
    · let i : Fin (3 * r + 1) := ⟨3 * r, by omega⟩
      let k : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
      have hpair : i.val = 3 * r ∧ k.val = 2 * r - 1 := ⟨rfl, rfl⟩
      have hxslack := slack_tail_coord (by omega) t x i (Or.inr rfl) k (Or.inr rfl) (Or.inr hpair)
      have hzslack := slack_tail_coord (by omega) t (tildePoint r t lam) i (Or.inr rfl) k
        (Or.inr rfl) (Or.inr hpair)
      have hk : k.val = domCoord r s := by unfold domCoord; rw [if_pos hE]
      have hi : (⟨if Even s then 3 * r else 3 * r - 1, by
          by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) = i := by
        apply Fin.ext
        simp [i, hE]
      constructor
      · rw [hi, hxslack, hk]
      · have hklt : domCoord r s < 2 * r := by unfold domCoord; rw [if_pos hE]; omega
        rw [hi, hzslack, hk, tilde_nat t lam (domCoord r s) hklt, tilde_at_dom hr hs t]
    · let i : Fin (3 * r + 1) := ⟨3 * r - 1, by omega⟩
      let k : Fin (2 * r) := ⟨2 * r - 2, by omega⟩
      have hpair : i.val = 3 * r - 1 ∧ k.val = 2 * r - 2 := ⟨rfl, rfl⟩
      have hxslack := slack_tail_coord (by omega) t x i (Or.inl rfl) k (Or.inl rfl) (Or.inl hpair)
      have hzslack := slack_tail_coord (by omega) t (tildePoint r t lam) i (Or.inl rfl) k
        (Or.inl rfl) (Or.inl hpair)
      have hk : k.val = domCoord r s := by unfold domCoord; rw [if_neg hE]
      have hi : (⟨if Even s then 3 * r else 3 * r - 1, by
          by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) = i := by
        apply Fin.ext
        simp [i, hE]
      constructor
      · rw [hi, hxslack, hk]
      · have hklt : domCoord r s < 2 * r := by unfold domCoord; rw [if_neg hE]; omega
        rw [hi, hzslack, hk, tilde_nat t lam (domCoord r s) hklt, tilde_at_dom hr hs t]
  obtain ⟨hxslack, hzslack⟩ := htail
  have hle := slack_ratio_le (by omega) ht hμ hx hmin hmem.1 hmem.2 rfl
    (⟨if Even s then 3 * r else 3 * r - 1, by by_cases hE : Even s <;> simp [hE]⟩)
  rw [hxslack, hzslack] at hle
  unfold floorL
  have hn : (0 : ℝ) < ↑(3 * r + 1) + 1 := by positivity
  have hdiv : (1 / 2 : ℝ) ^ r * t ^ (domExp r s) / (↑(3 * r + 1) + 1) ≤
      natCoord x (domCoord r s) := (div_le_iff₀ hn).mpr (by simpa [mul_comm, mul_left_comm] using hle)
  calc
    (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1) * t ^ (domExp r s)
        = (1 / 2 : ℝ) ^ r * t ^ (domExp r s) / (↑(3 * r + 1) + 1) := by ring
    _ ≤ natCoord x (domCoord r s) := hdiv

lemma natCoord_sub {d : ℕ} (x y : Space d) (k : ℕ) (hk : k < d) :
    natCoord (x - y) k = natCoord x k - natCoord y k := by
  rw [natCoord_of_lt _ _ hk, natCoord_of_lt x _ hk, natCoord_of_lt y _ hk]
  simp

lemma abs_natCoord_le_norm {d : ℕ} (x : Space d) (k : ℕ) (hk : k < d) :
    |natCoord x k| ≤ ‖x‖ := by
  rw [natCoord_of_lt _ _ hk]
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin d, ‖x i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) x
  have hone : ‖x ⟨k, hk⟩‖ ^ 2 ≤ ∑ i : Fin d, ‖x i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖x i‖) (Finset.mem_univ (⟨k, hk⟩ : Fin d))
  rw [← hsq] at hone
  have hle : ‖x ⟨k, hk⟩‖ ≤ ‖x‖ := le_of_sq_le_sq hone (norm_nonneg _)
  simpa [Real.norm_eq_abs] using hle

lemma inner_coords {r : ℕ} (x y : Space (2 * r)) :
    inner ℝ x y = ∑ k : Fin (2 * r), natCoord x k.val * natCoord y k.val := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [Real.inner_apply, fin_natCoord x k, fin_natCoord y k]

lemma eight_clear {K L T : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : 1 ≤ K / L)
    (hT : 64 * (K / L) ^ 2 ≤ T) : 8 * K ^ 2 * T ≤ (L * T - K) ^ 2 := by
  set ρ : ℝ := K / L with hρ
  have hρ1 : 1 ≤ ρ := by simpa [hρ] using hKL
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hKeq : K = ρ * L := by rw [hρ]; field_simp [hL.ne']
  set u : ℝ := T / (64 * ρ ^ 2) with hu
  have hu1 : 1 ≤ u := by
    have hden : 0 < 64 * ρ ^ 2 := by positivity
    rw [hu, le_div_iff₀ hden]
    have hT' : 64 * ρ ^ 2 ≤ T := by simpa [hρ] using hT
    simpa using hT'
  have hTeq : T = 64 * ρ ^ 2 * u := by rw [hu]; field_simp
  rw [hKeq, hTeq]
  have hleft : 8 * (ρ * L) ^ 2 * (64 * ρ ^ 2 * u) = 512 * ρ ^ 4 * L ^ 2 * u := by ring
  have hright : (L * (64 * ρ ^ 2 * u) - ρ * L) ^ 2 = ρ ^ 2 * L ^ 2 * (64 * ρ * u - 1) ^ 2 := by
    ring
  rw [hleft, hright]
  have hgoal : 512 * ρ ^ 2 * u ≤ (64 * ρ * u - 1) ^ 2 := by
    have hρu : 1 ≤ ρ * u := by nlinarith
    have hlo : 63 * ρ * u ≤ 64 * ρ * u - 1 := by linarith
    have hsq : (63 * ρ * u) ^ 2 ≤ (64 * ρ * u - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlo 2
    have hnum : 512 * ρ ^ 2 * u ≤ 3969 * ρ ^ 2 * u ^ 2 := by
      have h512 : (512 : ℝ) ≤ 3969 * u := by nlinarith
      have hc : 0 ≤ ρ ^ 2 * u := by positivity
      calc
        512 * ρ ^ 2 * u = 512 * (ρ ^ 2 * u) := by ring
        _ ≤ (3969 * u) * (ρ ^ 2 * u) := mul_le_mul_of_nonneg_right h512 hc
        _ = 3969 * ρ ^ 2 * u ^ 2 := by ring
    have hstep : 3969 * ρ ^ 2 * u ^ 2 = (63 * ρ * u) ^ 2 := by ring
    have hnum' : 512 * ρ ^ 2 * u ≤ (63 * ρ * u) ^ 2 := by
      rw [← hstep]
      exact hnum
    exact le_trans hnum' hsq
  have hfac : 0 ≤ ρ ^ 2 * L ^ 2 := by positivity
  have hmulL : 512 * ρ ^ 4 * L ^ 2 * u = (ρ ^ 2 * L ^ 2) * (512 * ρ ^ 2 * u) := by ring
  have hmulR : ρ ^ 2 * L ^ 2 * (64 * ρ * u - 1) ^ 2 =
      (ρ ^ 2 * L ^ 2) * (64 * ρ * u - 1) ^ 2 := by ring
  rw [hmulL, hmulR]
  exact mul_le_mul_of_nonneg_left hgoal hfac

lemma width_floor_one (r : ℕ) (hr : 1 ≤ r) : 1 ≤ widthK r / floorL r := by
  have hL : 0 < floorL r := by unfold floorL; positivity
  rw [le_div_iff₀ hL]
  unfold floorL widthK
  have hden : (0 : ℝ) < ↑(3 * r + 1) + 1 := by positivity
  have hfrac : (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1) ≤ 1 := by
    rw [div_le_one hden]
    exact le_trans (half_pow_le_one r) (by exact_mod_cast (show (1 : ℕ) ≤ 3 * r + 1 + 1 by omega))
  have hK : (1 : ℝ) ≤ ↑(3 * r + 1) * (2 : ℝ) ^ r := by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ r := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 0 ≤ r by omega)
    have hn : (1 : ℝ) ≤ ↑(3 * r + 1) := by exact_mod_cast (show 1 ≤ 3 * r + 1 by omega)
    exact le_trans hn (le_mul_of_one_le_right (by positivity) hone)
  linarith

lemma two_mul_le_ratio (r : ℕ) (hr : 1 ≤ r) : ↑(2 * r) ≤ widthK r / floorL r := by
  have hL : 0 < floorL r := by unfold floorL; positivity
  rw [le_div_iff₀ hL]
  unfold floorL widthK
  have hden : (0 : ℝ) < ↑(3 * r + 1) + 1 := by positivity
  have hsmall : (↑(2 * r) : ℝ) / (↑(3 * r + 1) + 1) ≤ 1 := by
    rw [div_le_one hden]
    exact_mod_cast (show 2 * r ≤ 3 * r + 2 by omega)
  have hK : (1 : ℝ) ≤ ↑(3 * r + 1) * (2 : ℝ) ^ r := by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ r := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 0 ≤ r by omega)
    have hn : (1 : ℝ) ≤ ↑(3 * r + 1) := by exact_mod_cast (show 1 ≤ 3 * r + 1 by omega)
    exact le_trans hn (le_mul_of_one_le_right (by positivity) hone)
  have hleft : ↑(2 * r) * ((1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1)) ≤
      ↑(2 * r) / (↑(3 * r + 1) + 1) := by
    have hpow : (1 / 2 : ℝ) ^ r ≤ 1 := half_pow_le_one r
    have hdiv : (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1) ≤ 1 / (↑(3 * r + 1) + 1) :=
      div_le_div_of_nonneg_right hpow (le_of_lt hden)
    calc
      ↑(2 * r) * ((1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1)) ≤
          ↑(2 * r) * (1 / (↑(3 * r + 1) + 1)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = ↑(2 * r) / (↑(3 * r + 1) + 1) := by ring
  linarith

lemma exists_base_pow {δ target : ℝ} (hδ : 0 < δ) : ∃ t : ℝ, 1 < t ∧ target ≤ t ^ δ := by
  have hbase : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_ge_atTop target |>.exists
  refine ⟨(2 : ℝ) ^ (k + 1), ?_, ?_⟩
  · have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · have hident : ((2 : ℝ) ^ (k + 1)) ^ δ = ((2 : ℝ) ^ δ) ^ (k + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hident, pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ δ := le_of_lt hbase
    have hnn : 0 ≤ ((2 : ℝ) ^ δ) ^ k := by positivity
    calc
      target ≤ ((2 : ℝ) ^ δ) ^ k := hk
      _ = ((2 : ℝ) ^ δ) ^ k * 1 := by ring
      _ ≤ ((2 : ℝ) ^ δ) ^ k * ((2 : ℝ) ^ δ) := mul_le_mul_of_nonneg_left h1 hnn

lemma nat_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hdouble : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [pow_succ]
        omega
      have hone : 1 ≤ 2 ^ n := le_trans (by omega : (1 : ℕ) ≤ n + 1) ih
      omega

lemma center_at {r : ℕ} (_hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ strictSet r t ∧
      IsMinOn (barrier r t μ) (strictSet r t) (path μ))
    {s : ℕ} (_hs : s ≤ 2 ^ (r - 1)) :
    path (t ^ lamOf r s) ∈ strictSet r t ∧
      IsMinOn (barrier r t (t ^ lamOf r s)) (strictSet r t) (path (t ^ lamOf r s)) := by
  exact hpath _ (Real.rpow_pos_of_pos (by linarith) _)

lemma sample_gap {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t)
    (_hT : 64 * (widthK r / floorL r) ^ 2 ≤ t ^ deltaExp r)
    (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ strictSet r t ∧
      IsMinOn (barrier r t μ) (strictSet r t) (path μ))
    {τ : ℕ} (hτ : 1 ≤ τ) (hτ2 : τ ≤ 2 ^ (r - 1)) :
    (floorL r * t ^ deltaExp r - widthK r) * t ^ (domExp r (τ - 1)) ≤
      natCoord (path (t ^ lamOf r τ) - path (t ^ lamOf r (τ - 1))) (domCoord r τ) := by
  have hτp : τ - 1 ≤ 2 ^ (r - 1) := by omega
  obtain ⟨hx, hmin⟩ := center_at (by omega) ht path hpath hτ2
  obtain ⟨hy, hminq⟩ := center_at (by omega) ht path hpath hτp
  set p := path (t ^ lamOf r τ)
  set q := path (t ^ lamOf r (τ - 1))
  have hp := dom_lower hr ht hτ2 hx hmin
  have hscale : t ^ (domExp r τ) = t ^ (domExp r (τ - 1)) * t ^ deltaExp r := by
    rw [domExp_succ r τ hτ, Real.rpow_add (by linarith)]
  have hq : natCoord q (domCoord r τ) ≤ widthK r * t ^ (domExp r (τ - 1)) := by
    have hne : domCoord r τ ≠ domCoord r (τ - 1) := (domCoord_pred_ne r τ (by omega) hτ).symm
    have hup := minimizer_coord_le (k := domCoord r τ) hr ht hτp
      (by unfold domCoord; split_ifs <;> omega) hy hminq
    have hif : (if domCoord r τ = domCoord r (τ - 1) then domExp r (τ - 1)
        else domExp r (τ - 1) - deltaExp r) ≤ domExp r (τ - 1) := by
      rw [if_neg hne]
      have : 0 ≤ deltaExp r := by unfold deltaExp; positivity
      linarith
    exact le_trans hup (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) hif) (by unfold widthK; positivity))
  rw [natCoord_sub _ _ _ (by unfold domCoord; split_ifs <;> omega)]
  have hlow : floorL r * (t ^ (domExp r (τ - 1)) * t ^ deltaExp r) ≤ natCoord p (domCoord r τ) := by
    simpa [hscale, mul_comm, mul_left_comm, mul_assoc] using hp
  linarith

lemma sample_ne {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t)
    (hT : 64 * (widthK r / floorL r) ^ 2 ≤ t ^ deltaExp r)
    (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ strictSet r t ∧
      IsMinOn (barrier r t μ) (strictSet r t) (path μ))
    {τ : ℕ} (hτ : 1 ≤ τ) (hτ2 : τ ≤ 2 ^ (r - 1)) :
    path (t ^ lamOf r (τ - 1)) ≠ path (t ^ lamOf r τ) := by
  intro hsame
  have hgap := sample_gap hr ht hT path hpath hτ hτ2
  rw [hsame, sub_self] at hgap
  have hzero : natCoord (0 : Space (2 * r)) (domCoord r τ) = 0 := by
    unfold natCoord
    split_ifs <;> simp
  rw [hzero] at hgap
  have hL : 0 < floorL r := by unfold floorL; positivity
  have hKL : 1 ≤ widthK r / floorL r := width_floor_one r (by omega)
  have h64 : widthK r / floorL r < 64 * (widthK r / floorL r) ^ 2 := by
    nlinarith [hKL]
  have hTL : widthK r / floorL r < t ^ deltaExp r := lt_of_lt_of_le h64 hT
  have hA : 0 < floorL r * t ^ deltaExp r - widthK r := by
    have hmul : widthK r < t ^ deltaExp r * floorL r := (div_lt_iff₀ hL).mp hTL
    linarith
  have hpos : 0 < t ^ (domExp r (τ - 1)) :=
    Real.rpow_pos_of_pos (by linarith) _
  nlinarith

lemma abs_sub_le_of_nonneg_le {a b M : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ M) (hb : b ≤ M) :
    |a - b| ≤ M := by
  rw [abs_le]
  constructor <;> linarith

lemma turn_ge {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t)
    (hT : 64 * (widthK r / floorL r) ^ 2 ≤ t ^ deltaExp r)
    (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ strictSet r t ∧
      IsMinOn (barrier r t μ) (strictSet r t) (path μ))
    {τ : ℕ} (hτ : 1 ≤ τ) (hτm : τ ≤ 2 ^ (r - 1) - 1) :
    Real.pi / 3 ≤
      angle (path (t ^ lamOf r τ) - path (t ^ lamOf r (τ - 1)))
        (path (t ^ lamOf r (τ + 1)) - path (t ^ lamOf r τ)) := by
  have ht0 : 0 < t := by linarith
  have hτle : τ ≤ 2 ^ (r - 1) := by omega
  have hτprev : τ - 1 ≤ 2 ^ (r - 1) := by omega
  have hτnext : τ + 1 ≤ 2 ^ (r - 1) := by omega
  set T : ℝ := t ^ deltaExp r with hTdef
  set σ : ℝ := t ^ domExp r (τ - 1) with hσdef
  set K : ℝ := widthK r with hKdef
  set L : ℝ := floorL r with hLdef
  set A : ℝ := L * T - K with hAdef
  have hKpos : 0 < K := by rw [hKdef]; unfold widthK; positivity
  have hLpos : 0 < L := by rw [hLdef]; unfold floorL; positivity
  have hσpos : 0 < σ := by rw [hσdef]; exact Real.rpow_pos_of_pos ht0 _
  have hTpos : 0 < T := by rw [hTdef]; exact Real.rpow_pos_of_pos ht0 _
  have hKL : 1 ≤ K / L := by simpa [← hKdef, ← hLdef] using width_floor_one r (by omega)
  have hKT : 64 * (K / L) ^ 2 ≤ T := by simpa [← hKdef, ← hLdef, ← hTdef] using hT
  have hApos : 0 < A := by
    have h64 : K / L < 64 * (K / L) ^ 2 := by nlinarith [hKL]
    have hTL : K / L < T := lt_of_lt_of_le h64 hKT
    have hmul : K < T * L := (div_lt_iff₀ hLpos).mp hTL
    rw [hAdef]
    linarith
  have hclear : 8 * K ^ 2 * T ≤ A ^ 2 := by
    have h := eight_clear hKpos hLpos hKL hKT
    simpa [hAdef] using h
  have hTge : ↑(2 * r) ≤ T := by
    have h2 : ↑(2 * r) ≤ K / L := by simpa [← hKdef, ← hLdef] using two_mul_le_ratio r (by omega)
    have hsq : K / L ≤ 64 * (K / L) ^ 2 := by nlinarith [hKL]
    exact le_trans (le_trans h2 hsq) hKT
  have hT1 : (1 : ℝ) ≤ T := by
    have hone : (1 : ℝ) ≤ ↑(2 * r) := by exact_mod_cast (show 1 ≤ 2 * r by omega)
    exact le_trans hone hTge
  have hpow1 : t ^ (domExp r τ) = σ * T := by
    rw [domExp_succ r τ hτ, Real.rpow_add ht0, ← hσdef, ← hTdef]
  have hpow2 : t ^ (domExp r (τ + 1)) = σ * T * T := by
    have hpred : (τ + 1) - 1 = τ := by omega
    have hsum : domExp r (τ + 1) = domExp r (τ - 1) + deltaExp r + deltaExp r := by
      rw [domExp_succ r (τ + 1) (by omega), hpred, domExp_succ r τ hτ]
    have hgroup : domExp r (τ - 1) + deltaExp r + deltaExp r =
        (domExp r (τ - 1) + deltaExp r) + deltaExp r := by ring
    rw [hsum, hgroup, Real.rpow_add ht0, Real.rpow_add ht0, ← hσdef, ← hTdef]
  obtain ⟨hpS, hpMin⟩ := center_at (by omega) ht path hpath hτle
  obtain ⟨hqS, hqMin⟩ := center_at (by omega) ht path hpath hτprev
  obtain ⟨huS, huMin⟩ := center_at (by omega) ht path hpath hτnext
  set p := path (t ^ lamOf r τ)
  set q := path (t ^ lamOf r (τ - 1))
  set nxt := path (t ^ lamOf r (τ + 1))
  set α := domCoord r τ with hαdef
  set β := domCoord r (τ + 1) with hβdef
  have hαβ : α ≠ β := by simpa [hαdef, hβdef] using domCoord_succ_ne r τ (by omega)
  have hαlt : α < 2 * r := by rw [hαdef]; unfold domCoord; split_ifs <;> omega
  have hβlt : β < 2 * r := by rw [hβdef]; unfold domCoord; split_ifs <;> omega
  have hp_all : ∀ k, k < 2 * r → natCoord p k ≤ K * σ * T := by
    intro k hk
    have h := coord_le_dom_scale hr ht hτle hk hpS hpMin
    have h' : natCoord p k ≤ K * (σ * T) := by simpa [← hKdef, hpow1] using h
    linarith [h']
  have hq_all : ∀ k, k < 2 * r → natCoord q k ≤ K * σ := by
    intro k hk
    have h := coord_le_dom_scale hr ht hτprev hk hqS hqMin
    simpa [← hKdef, ← hσdef] using h
  have hu_all : ∀ k, k < 2 * r → natCoord nxt k ≤ K * σ * T * T := by
    intro k hk
    have h := coord_le_dom_scale hr ht hτnext hk huS huMin
    have h' : natCoord nxt k ≤ K * (σ * T * T) := by simpa [← hKdef, hpow2] using h
    linarith [h']
  have hp_off : ∀ k, k < 2 * r → k ≠ α → natCoord p k ≤ K * σ := by
    intro k hk hkα
    have hup := minimizer_coord_le hr ht hτle hk hpS hpMin
    have hif : (if k = domCoord r τ then domExp r τ else domExp r τ - deltaExp r) ≤
        domExp r (τ - 1) := by
      rw [if_neg (by simpa [hαdef] using hkα)]
      rw [domExp_succ r τ hτ]
      have hδnn : 0 ≤ deltaExp r := by unfold deltaExp; positivity
      linarith
    have hle : natCoord p k ≤ widthK r * t ^ (domExp r (τ - 1)) :=
      le_trans hup (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) hif) (by unfold widthK; positivity))
    simpa [← hKdef, ← hσdef] using hle
  have hu_off : ∀ k, k < 2 * r → k ≠ β → natCoord nxt k ≤ K * σ * T := by
    intro k hk hkβ
    have hup := minimizer_coord_le hr ht hτnext hk huS huMin
    have hif : (if k = domCoord r (τ + 1) then domExp r (τ + 1)
        else domExp r (τ + 1) - deltaExp r) ≤ domExp r τ := by
      rw [if_neg (by simpa [hβdef] using hkβ)]
      have hpred : (τ + 1) - 1 = τ := by omega
      rw [domExp_succ r (τ + 1) (by omega), hpred]
      exact le_of_eq (by ring)
    have hle : natCoord nxt k ≤ widthK r * t ^ (domExp r τ) :=
      le_trans hup (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) hif) (by unfold widthK; positivity))
    have h' : natCoord nxt k ≤ K * (σ * T) := by simpa [← hKdef, hpow1] using hle
    linarith [h']
  have hnn : ∀ {y : Space (2 * r)}, y ∈ strictSet r t → ∀ k, k < 2 * r → 0 ≤ natCoord y k := by
    intro y hy k hk
    exact coord_nonneg (by omega) ht0 (strict_subset_closed t hy) k hk
  set v := p - q
  set w := nxt - p
  have hvα : A * σ ≤ natCoord v α := by
    have hgap := sample_gap hr ht hT path hpath hτ hτle
    rw [← hTdef, ← hσdef, ← hKdef, ← hLdef, ← hAdef] at hgap
    simpa only [v, p, q, α] using hgap
  have hwβ : A * σ * T ≤ natCoord w β := by
    have hgap := sample_gap hr ht hT path hpath (by omega : 1 ≤ τ + 1) hτnext
    have hpred : (τ + 1) - 1 = τ := by omega
    rw [hpred] at hgap
    rw [hpow1, ← hTdef, ← hKdef, ← hLdef, ← hAdef] at hgap
    have hgap' : A * σ * T ≤
        natCoord (path (t ^ lamOf r (τ + 1)) - path (t ^ lamOf r τ)) (domCoord r (τ + 1)) := by
      have hassoc : A * (σ * T) = A * σ * T := by ring
      linarith only [hgap, hassoc]
    simpa only [w, nxt, p, β] using hgap'
  have hv_abs_off : ∀ k, k < 2 * r → k ≠ α → |natCoord v k| ≤ K * σ := by
    intro k hk hkα
    have hvk : natCoord v k = natCoord p k - natCoord q k := by simpa [v] using natCoord_sub p q k hk
    rw [hvk]
    exact abs_sub_le_of_nonneg_le (hnn hpS k hk) (hnn hqS k hk) (hp_off k hk hkα) (hq_all k hk)
  have hw_abs_off : ∀ k, k < 2 * r → k ≠ β → |natCoord w k| ≤ K * σ * T := by
    intro k hk hkβ
    have hwk : natCoord w k = natCoord nxt k - natCoord p k := by
      simpa [w] using natCoord_sub nxt p k hk
    rw [hwk]
    exact abs_sub_le_of_nonneg_le (hnn huS k hk) (hnn hpS k hk) (hu_off k hk hkβ) (hp_all k hk)
  have hvα_abs : |natCoord v α| ≤ K * σ * T := by
    have hle : natCoord v α ≤ natCoord p α := by
      have hvk : natCoord v α = natCoord p α - natCoord q α := by
        simpa [v] using natCoord_sub p q α hαlt
      linarith [hvk, hnn hqS α hαlt]
    have hnnα : 0 ≤ natCoord v α := le_trans (le_of_lt (mul_pos hApos hσpos)) hvα
    have habs : |natCoord v α| ≤ natCoord p α := by
      rw [abs_of_nonneg hnnα]
      exact hle
    exact le_trans habs (hp_all α hαlt)
  have hwβ_abs : |natCoord w β| ≤ K * σ * T * T := by
    have hle : natCoord w β ≤ natCoord nxt β := by
      have hwk : natCoord w β = natCoord nxt β - natCoord p β := by
        simpa [w] using natCoord_sub nxt p β hβlt
      linarith [hwk, hnn hpS β hβlt]
    have hnnβ : 0 ≤ natCoord w β := by
      have hpos : 0 < A * σ * T := by positivity
      linarith only [hpos, hwβ]
    have habs : |natCoord w β| ≤ natCoord nxt β := by
      rw [abs_of_nonneg hnnβ]
      exact hle
    exact le_trans habs (hu_all β hβlt)
  have hv_norm : A * σ ≤ ‖v‖ := by
    have habs := abs_natCoord_le_norm v α hαlt
    have hnnα : 0 ≤ natCoord v α := le_trans (le_of_lt (mul_pos hApos hσpos)) hvα
    rw [abs_of_nonneg hnnα] at habs
    exact le_trans hvα habs
  have hw_norm : A * σ * T ≤ ‖w‖ := by
    have habs := abs_natCoord_le_norm w β hβlt
    have hnnβ : 0 ≤ natCoord w β := by
      have hpos : 0 < A * σ * T := by positivity
      linarith
    rw [abs_of_nonneg hnnβ] at habs
    exact le_trans hwβ habs
  let f : Fin (2 * r) → ℝ := fun k => |natCoord v k.val| * |natCoord w k.val|
  let αF : Fin (2 * r) := ⟨α, hαlt⟩
  let βF : Fin (2 * r) := ⟨β, hβlt⟩
  have hFne : αF ≠ βF := by
    intro h
    apply hαβ
    exact congrArg Fin.val h
  have hβmem : βF ∈ (univ : Finset (Fin (2 * r))).erase αF := by
    rw [mem_erase]
    exact ⟨hFne.symm, mem_univ _⟩
  let rest : Finset (Fin (2 * r)) := ((univ : Finset (Fin (2 * r))).erase αF).erase βF
  have hdecomp : ∑ k : Fin (2 * r), f k = f αF + f βF + ∑ k ∈ rest, f k := by
    have h1 := add_sum_erase (univ : Finset (Fin (2 * r))) f (mem_univ αF)
    have h2 := add_sum_erase ((univ : Finset (Fin (2 * r))).erase αF) f hβmem
    rw [← h1, ← h2, ← add_assoc]
  have hrest : ∑ k ∈ rest, f k ≤ ↑(2 * r) * ((K * σ) * (K * σ * T)) := by
    have hterm : ∀ k ∈ rest, f k ≤ (K * σ) * (K * σ * T) := by
      intro k hk
      have hkβ : k ≠ βF := (mem_erase.mp hk).1
      have hkα : k ≠ αF := (mem_erase.mp (mem_erase.mp hk).2).1
      have hvk : |natCoord v k.val| ≤ K * σ :=
        hv_abs_off k.val k.isLt (by intro h; exact hkα (Fin.ext h))
      have hwk : |natCoord w k.val| ≤ K * σ * T :=
        hw_abs_off k.val k.isLt (by intro h; exact hkβ (Fin.ext h))
      have hwk' : |natCoord w k.val| ≤ K * σ * T := hwk
      exact mul_le_mul hvk hwk' (abs_nonneg _) (by positivity)
    have hsum := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul] at hsum
    have hcard : rest.card ≤ 2 * r := by
      simpa [Fintype.card_fin] using card_le_univ rest
    have hcardR : (rest.card : ℝ) ≤ ↑(2 * r) := by exact_mod_cast hcard
    exact le_trans hsum (mul_le_mul_of_nonneg_right hcardR (by positivity))
  have hfα : f αF ≤ (K * σ * T) * (K * σ * T) := by
    have hwα : |natCoord w α| ≤ K * σ * T := hw_abs_off α hαlt hαβ
    exact mul_le_mul hvα_abs hwα (abs_nonneg _) (by positivity)
  have hfβ : f βF ≤ (K * σ) * (K * σ * T * T) := by
    have hvβ : |natCoord v β| ≤ K * σ := hv_abs_off β hβlt hαβ.symm
    exact mul_le_mul hvβ hwβ_abs (abs_nonneg _) (by positivity)
  have hsum_le : ∑ k : Fin (2 * r), f k ≤ 3 * K ^ 2 * σ ^ 2 * T ^ 2 := by
    have hbound : ∑ k : Fin (2 * r), f k ≤
        (K * σ * T) * (K * σ * T) + (K * σ) * (K * σ * T * T) +
          ↑(2 * r) * ((K * σ) * (K * σ * T)) := by
      rw [hdecomp]
      linarith only [hrest, hfα, hfβ]
    have hscaled : ↑(2 * r) * ((K * σ) * (K * σ * T)) ≤ T * ((K * σ) * (K * σ * T)) :=
      mul_le_mul_of_nonneg_right hTge (by positivity)
    calc
      ∑ k : Fin (2 * r), f k ≤
          (K * σ * T) * (K * σ * T) + (K * σ) * (K * σ * T * T) +
            ↑(2 * r) * ((K * σ) * (K * σ * T)) := hbound
      _ ≤ (K * σ * T) * (K * σ * T) + (K * σ) * (K * σ * T * T) +
            T * ((K * σ) * (K * σ * T)) := by linarith only [hscaled]
      _ = 3 * K ^ 2 * σ ^ 2 * T ^ 2 := by ring
  have hinner_le : |inner ℝ v w| ≤ 3 * K ^ 2 * σ ^ 2 * T ^ 2 := by
    have hsum : |inner ℝ v w| ≤ ∑ k : Fin (2 * r), f k := by
      rw [inner_coords]
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      refine sum_le_sum ?_
      intro k _
      exact le_of_eq (abs_mul _ _)
    exact le_trans hsum hsum_le
  have hprod : (A * σ) * (A * σ * T) ≤ ‖v‖ * ‖w‖ :=
    mul_le_mul hv_norm hw_norm (by positivity) (norm_nonneg _)
  have hhalf : 3 * K ^ 2 * σ ^ 2 * T ^ 2 ≤ (1 / 2) * ((A * σ) * (A * σ * T)) := by
    have h6 : 6 * K ^ 2 * T ≤ A ^ 2 := by
      have hx : 0 ≤ K ^ 2 * T := by positivity
      have hcoeff : (6 : ℝ) * (K ^ 2 * T) ≤ 8 * (K ^ 2 * T) := by linarith only [hx]
      have hleft : 6 * K ^ 2 * T = 6 * (K ^ 2 * T) := by ring
      have hright : 8 * K ^ 2 * T = 8 * (K ^ 2 * T) := by ring
      have hle : 6 * K ^ 2 * T ≤ 8 * K ^ 2 * T := by
        rw [hleft, hright]
        exact hcoeff
      exact le_trans hle hclear
    have hcore : 3 * K ^ 2 * T ≤ (1 / 2) * A ^ 2 := by
      have htwice : 2 * (3 * K ^ 2 * T) = 6 * K ^ 2 * T := by ring
      have hhalfA : 2 * ((1 / 2) * A ^ 2) = A ^ 2 := by ring
      have hmul2 : 2 * (3 * K ^ 2 * T) ≤ 2 * ((1 / 2) * A ^ 2) := by
        rw [htwice, hhalfA]
        exact h6
      exact (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp hmul2
    have hmul : 3 * K ^ 2 * T * (σ ^ 2 * T) ≤ ((1 / 2) * A ^ 2) * (σ ^ 2 * T) :=
      mul_le_mul_of_nonneg_right hcore (by positivity)
    have hl : 3 * K ^ 2 * σ ^ 2 * T ^ 2 = 3 * K ^ 2 * T * (σ ^ 2 * T) := by ring
    have hrgt : (1 / 2) * ((A * σ) * (A * σ * T)) = ((1 / 2) * A ^ 2) * (σ ^ 2 * T) := by ring
    rw [hl, hrgt]
    exact hmul
  have hden : 0 < ‖v‖ * ‖w‖ := by
    have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (mul_pos hApos hσpos) hv_norm
    have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw_norm
    exact mul_pos hvpos hwpos
  have hcos : cos (angle v w) ≤ 1 / 2 := by
    rw [cos_angle]
    have habs : inner ℝ v w / (‖v‖ * ‖w‖) ≤ |inner ℝ v w| / (‖v‖ * ‖w‖) :=
      div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hden)
    have hfrac : |inner ℝ v w| / (‖v‖ * ‖w‖) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      have hchain : |inner ℝ v w| ≤ (1 / 2) * (‖v‖ * ‖w‖) := by
        have hmid : |inner ℝ v w| ≤ (1 / 2) * ((A * σ) * (A * σ * T)) := by
          linarith only [hinner_le, hhalf]
        have hscale : (1 / 2) * ((A * σ) * (A * σ * T)) ≤ (1 / 2) * (‖v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
        linarith only [hmid, hscale]
      linarith only [hchain]
    linarith only [habs, hfrac]
  by_contra hlt
  have hlt' : angle v w < Real.pi / 3 := by simpa using hlt
  have hpi3 : Real.pi / 3 ≤ Real.pi := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith only [hpi]
  have hcos_lt : cos (Real.pi / 3) < cos (angle v w) :=
    cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg v w) hpi3 hlt'
  rw [cos_pi_div_three] at hcos_lt
  linarith only [hcos, hcos_lt]


lemma osc_sign {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t)
    (hT : 64 * (widthK r / floorL r) ^ 2 ≤ t ^ deltaExp r)
    (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ strictSet r t ∧
      IsMinOn (barrier r t μ) (strictSet r t) (path μ))
    {τ : ℕ} (hτ : 1 ≤ τ) (hτ2 : τ ≤ 2 ^ (r - 1)) :
    (Even τ → 0 < natCoord (path (t ^ lamOf r τ) - path (t ^ lamOf r (τ - 1))) (2 * r - 1) -
        natCoord (path (t ^ lamOf r τ) - path (t ^ lamOf r (τ - 1))) (2 * r - 2)) ∧
    (¬ Even τ → natCoord (path (t ^ lamOf r τ) - path (t ^ lamOf r (τ - 1))) (2 * r - 1) -
        natCoord (path (t ^ lamOf r τ) - path (t ^ lamOf r (τ - 1))) (2 * r - 2) < 0) := by
  have ht0 : 0 < t := by linarith
  have hgap := sample_gap hr ht hT path hpath hτ hτ2
  have hτp : τ - 1 ≤ 2 ^ (r - 1) := by omega
  obtain ⟨hx, hmin⟩ := center_at (by omega) ht path hpath hτ2
  obtain ⟨hy, hminq⟩ := center_at (by omega) ht path hpath hτp
  set p := path (t ^ lamOf r τ) with hpdef
  set q := path (t ^ lamOf r (τ - 1)) with hqdef
  set σ : ℝ := t ^ domExp r (τ - 1) with hσdef
  set K : ℝ := widthK r with hKdef
  set L : ℝ := floorL r with hLdef
  set T : ℝ := t ^ deltaExp r with hTdef
  have hKpos : 0 < K := by rw [hKdef]; unfold widthK; positivity
  have hLpos : 0 < L := by rw [hLdef]; unfold floorL; positivity
  have hσpos : 0 < σ := by rw [hσdef]; exact Real.rpow_pos_of_pos ht0 _
  have hKL : 1 ≤ K / L := by simpa [← hKdef, ← hLdef] using width_floor_one r (by omega)
  have hKT : 64 * (K / L) ^ 2 ≤ T := by simpa [← hKdef, ← hLdef, ← hTdef] using hT
  have hAK : K < L * T - K := by
    set ρ := K / L with hρ
    have hKeq : K = ρ * L := by rw [hρ]; field_simp [hLpos.ne']
    have h2 : 2 * ρ < T := by nlinarith
    rw [hKeq]
    nlinarith [mul_pos hLpos (sub_pos.mpr h2)]
  have hp_off : ∀ k, k < 2 * r → k ≠ domCoord r τ → natCoord p k ≤ K * σ := by
    intro k hk hkα
    have hup := minimizer_coord_le hr ht hτ2 hk hx hmin
    have hif : (if k = domCoord r τ then domExp r τ else domExp r τ - deltaExp r) ≤
        domExp r (τ - 1) := by
      rw [if_neg hkα, domExp_succ r τ hτ]
      linarith
    have hle : natCoord p k ≤ widthK r * t ^ (domExp r (τ - 1)) :=
      le_trans hup (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) hif) (by unfold widthK; positivity))
    simpa [← hKdef, ← hσdef] using hle
  have hq_nn : ∀ k, k < 2 * r → 0 ≤ natCoord q k :=
    coord_nonneg (by omega) ht0 (fun i => le_of_lt (hy i))
  have hgap' : (floorL r * t ^ deltaExp r - widthK r) * t ^ (domExp r (τ - 1)) ≤
      natCoord (p - q) (domCoord r τ) := hgap
  have h1 : 2 * r - 1 < 2 * r := by omega
  have h2 : 2 * r - 2 < 2 * r := by omega
  rw [natCoord_sub _ _ _ h1, natCoord_sub _ _ _ h2]
  have hprod := mul_pos (sub_pos.mpr hAK) hσpos
  constructor
  · intro he
    have hdom : domCoord r τ = 2 * r - 1 := by unfold domCoord; rw [if_pos he]
    rw [hdom, natCoord_sub _ _ _ h1] at hgap'
    have hoff := hp_off (2 * r - 2) h2 (by rw [hdom]; omega)
    have hq2 := hq_nn (2 * r - 2) h2
    nlinarith
  · intro ho
    have hdom : domCoord r τ = 2 * r - 2 := by unfold domCoord; rw [if_neg ho]
    rw [hdom, natCoord_sub _ _ _ h2] at hgap'
    have hoff := hp_off (2 * r - 1) h1 (by rw [hdom]; omega)
    have hq1 := hq_nn (2 * r - 1) h1
    nlinarith

end ContHirsch

open ContHirsch

theorem stepR2H1 : OMA.R_opg_continous_analogue_of_hirsch_conjecture_R2.H1 := by
  intro C hC
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_trans hC hN
    exact_mod_cast this
  let r : ℕ := 4 * N + 4
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  let m : ℕ := 2 ^ (r - 1) - 1
  have hm1 : m + 1 = 2 ^ (r - 1) := by
    dsimp [m]
    have hone : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by decide)
    omega
  have hδ : 0 < deltaExp r := by unfold deltaExp; positivity
  obtain ⟨t, ht, hT⟩ := exists_base_pow (δ := deltaExp r)
    (target := 64 * (widthK r / floorL r) ^ 2) hδ
  have hpath_ex : ∀ μ : ℝ, 0 < μ → ∃ x : Space (2 * r),
      x ∈ strictSet r t ∧ IsMinOn (barrier r t μ) (strictSet r t) x :=
    fun μ hμ => exists_barrier_point hr2 ht hμ
  let path : ℝ → Space (2 * r) := fun μ =>
    if hμ : 0 < μ then Classical.choose (hpath_ex μ hμ) else 0
  have hpath : ∀ μ : ℝ, 0 < μ → path μ ∈ strictSet r t ∧
      IsMinOn (barrier r t μ) (strictSet r t) (path μ) := by
    intro μ hμ
    simpa [path, dif_pos hμ] using Classical.choose_spec (hpath_ex μ hμ)
  have hprimal : IsPrimalPath (row r t) (rhs r t) (objective r) path := by
    intro μ hμ
    obtain ⟨hx, hmin⟩ := hpath μ hμ
    refine ⟨hx, ?_⟩
    have hfun : barrier r t μ = fun x => inner ℝ (objective r) x -
        μ * ∑ i : Fin (3 * r + 1), log (rhs r t i - inner ℝ (row r t i) x) := by
      ext x
      simp [barrier, slackOf]
    rw [hfun] at hmin
    exact hmin
  have hc : objective r ≠ 0 := by
    intro hz
    have h1 : natCoord (objective r) 0 = 1 := by
      rw [natCoord_of_lt _ 0 (by omega)]
      simp [objective]
    rw [hz] at h1
    simp [natCoord] at h1
  let time : Fin (m + 2) → ℝ := fun i => t ^ lamOf r i.val
  have htime_pos : ∀ i, 0 < time i := fun i => Real.rpow_pos_of_pos (by linarith) _
  have hmono : StrictMono time := by
    intro i j hij
    have hval : i.val < j.val := hij
    have hlam : lamOf r i.val < lamOf r j.val := by
      unfold lamOf
      have hden : 0 < (2 : ℝ) ^ (r - 1) := by positivity
      exact (div_lt_div_iff_of_pos_right hden).mpr
        (by exact_mod_cast (by omega : 2 * i.val < 2 * j.val))
    exact rpow_lt_rpow_of_exponent_lt ht hlam
  have hident : (2 : ℝ) ^ (r - 1) = 8 * ((2 : ℝ) ^ N) ^ 4 := by
    have hrw : r - 1 = 4 * N + 3 := by dsimp [r]
    calc
      (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (4 * N + 3) := by rw [hrw]
      _ = (2 : ℝ) ^ (4 * N) * (2 : ℝ) ^ 3 := by rw [pow_add]
      _ = (2 : ℝ) ^ (4 * N) * 8 := by norm_num
      _ = ((2 : ℝ) ^ N) ^ 4 * 8 := by
        rw [show (4 * N : ℕ) = N * 4 by omega, pow_mul]
      _ = 8 * ((2 : ℝ) ^ N) ^ 4 := by ring
  have hbaseN : (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := by exact_mod_cast nat_le_two_pow N
  have hfour : ((N : ℝ) + 1) ^ 4 ≤ ((2 : ℝ) ^ N) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hbaseN 4
  have h8 : 8 * ((N : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ (r - 1) := by
    rw [hident]
    exact mul_le_mul_of_nonneg_left hfour (by norm_num)
  have h32 : 32 * ((N : ℝ) + 1) ^ 2 ≤ 8 * ((N : ℝ) + 1) ^ 4 := by
    have hsq4 : (4 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show 2 ≤ N + 1 by omega)
      nlinarith
    nlinarith [hsq4]
  have hrEq : (r : ℝ) = 4 * (N : ℝ) + 4 := by
    dsimp [r]
    norm_cast
  have hncast : (↑(3 * r + 1) : ℝ) = 3 * (r : ℝ) + 1 := by norm_cast
  have hpoly : (N : ℝ) * ↑(3 * r + 1) = 12 * (N : ℝ) ^ 2 + 13 * (N : ℝ) := by
    rw [hncast, hrEq]
    ring
  have hgapN : 12 * (N : ℝ) ^ 2 + 13 * (N : ℝ) + 1 < 32 * ((N : ℝ) + 1) ^ 2 := by
    nlinarith
  have hbig : (N : ℝ) * ↑(3 * r + 1) < (2 : ℝ) ^ (r - 1) - 1 := by
    linarith [hpoly, hgapN, h32, h8]
  have hmR : (m : ℝ) = (2 : ℝ) ^ (r - 1) - 1 := by
    have hcast : (m : ℝ) + 1 = (2 : ℝ) ^ (r - 1) := by exact_mod_cast hm1
    linarith
  have hCn : C * ↑(3 * r + 1) < (m : ℝ) := by
    have hnpos : (0 : ℝ) < ↑(3 * r + 1) := by positivity
    have hmul : C * ↑(3 * r + 1) < (N : ℝ) * ↑(3 * r + 1) :=
      mul_lt_mul_of_pos_right hN hnpos
    linarith [hmul, hbig, hmR]
  have hr2' : 2 ≤ r := hr2
  have ha : 2 * r - 1 < 2 * r := by omega
  have hb : 2 * r - 2 < 2 * r := by omega
  have hne : (⟨2 * r - 1, ha⟩ : Fin (2 * r)) ≠ ⟨2 * r - 2, hb⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  let ea : Space (2 * r) := EuclideanSpace.single (⟨2 * r - 1, ha⟩ : Fin (2 * r)) (1 : ℝ)
  let eb : Space (2 * r) := EuclideanSpace.single (⟨2 * r - 2, hb⟩ : Fin (2 * r)) (1 : ℝ)
  let w : Space (2 * r) := (Real.sqrt 2)⁻¹ • (ea - eb)
  have hinner : ∀ x : Space (2 * r), inner ℝ w x =
      (Real.sqrt 2)⁻¹ * (natCoord x (2 * r - 1) - natCoord x (2 * r - 2)) := by
    intro x
    simp only [w, ea, eb, real_inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left,
      natCoord_of_lt x _ ha, natCoord_of_lt x _ hb]
    simp
  have hwa : natCoord w (2 * r - 1) = (Real.sqrt 2)⁻¹ := by
    rw [natCoord_of_lt w _ ha]
    simp [w, ea, eb, EuclideanSpace.single_apply, hne]
  have hwb : natCoord w (2 * r - 2) = -(Real.sqrt 2)⁻¹ := by
    rw [natCoord_of_lt w _ hb]
    simp [w, ea, eb, EuclideanSpace.single_apply, hne.symm]
  have hww : inner ℝ w w = 1 := by
    rw [hinner w, hwa, hwb]
    rw [show (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ - -(Real.sqrt 2)⁻¹) =
      2 * ((Real.sqrt 2) ^ 2)⁻¹ by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hw : ‖w‖ = 1 := by
    have h2 : ‖w‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hww
    nlinarith [norm_nonneg w]
  have hkkt : ∀ k : Fin (m + 2), path (time k) ∈ strictRegion (row r t) (rhs r t) ∧
      objective r + ∑ i : Fin (3 * r + 1),
        (time k / (rhs r t i - inner ℝ (row r t i) (path (time k)))) • row r t i = 0 := by
    intro k
    obtain ⟨hx, hmin⟩ := hpath (time k) (htime_pos k)
    refine ⟨hx, ?_⟩
    obtain ⟨v, hv⟩ : ∃ v : Space (2 * r), v = objective r + ∑ i : Fin (3 * r + 1),
        (time k / (rhs r t i - inner ℝ (row r t i) (path (time k)))) • row r t i := ⟨_, rfl⟩
    rw [← hv]
    have hst := stationarity hr2 ht (htime_pos k) hx hmin v
    have hself : inner ℝ v v = inner ℝ (objective r) v + ∑ i : Fin (3 * r + 1),
        (time k / slackOf r t (path (time k)) i) * inner ℝ (row r t i) v := by
      nth_rewrite 1 [hv]
      rw [inner_add_left, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left]
      rfl
    rw [hst] at hself
    exact inner_self_eq_zero.mp hself
  have hosc : ∀ k : Fin m,
      inner ℝ w (path (time k.succ.castSucc) - path (time k.castSucc.castSucc)) *
        inner ℝ w (path (time k.succ.succ) - path (time k.succ.castSucc)) < 0 := by
    intro k
    have hk := k.isLt
    have o1 := osc_sign hr ht hT path hpath (τ := k.val + 1) (by omega) (by omega)
    have o2 := osc_sign hr ht hT path hpath (τ := k.val + 2) (by omega) (by omega)
    have e1 : k.val + 1 - 1 = k.val := by omega
    have e2 : k.val + 2 - 1 = k.val + 1 := by omega
    rw [e1] at o1
    rw [e2] at o2
    have t0 : time k.castSucc.castSucc = t ^ lamOf r k.val := rfl
    have t1 : time k.succ.castSucc = t ^ lamOf r (k.val + 1) := rfl
    have t2 : time k.succ.succ = t ^ lamOf r (k.val + 2) := rfl
    rw [t0, t1, t2, hinner, hinner]
    have hs : 0 < (Real.sqrt 2)⁻¹ := by positivity
    rcases Nat.even_or_odd (k.val + 1) with he | ho
    · have ho2 : ¬ Even (k.val + 2) := by
        rw [show k.val + 2 = (k.val + 1) + 1 by omega, Nat.even_add_one]
        exact not_not.mpr he
      exact mul_neg_of_pos_of_neg (mul_pos hs (o1.1 he)) (mul_neg_of_pos_of_neg hs (o2.2 ho2))
    · have he2 : Even (k.val + 2) := by
        rw [show k.val + 2 = (k.val + 1) + 1 by omega, Nat.even_add_one]
        exact Nat.not_even_iff_odd.mpr ho
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (o1.2 (Nat.not_even_iff_odd.mpr ho)))
        (mul_pos hs (o2.1 he2))
  refine ⟨2 * r, 3 * r + 1, m, row r t, rhs r t, objective r, w,
    Real.sqrt (↑(2 * r)) * bigBound t r, time, path ∘ time,
    fun x hx => norm_le_radius hr2 ht hx, hc, hw, hmono, htime_pos, fun k => hkkt k,
    fun k => hosc k, hCn⟩

theorem OMA.solution : OMA.R_opg_continous_analogue_of_hirsch_conjecture_R2.H1 := stepR2H1
