import OMAStatements.S_oeis_a398550
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted unit fractions

For each reserved weight, compare sorted partial sums with a reference whose
remaining gap equals the reciprocal of its denominator product. The resulting
bound is strongest for the registered greedy profile. The same profile gives
the required positive, pairwise distinct denominators.
-/

namespace A398550

noncomputable section

open scoped BigOperators

def prefixSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, f i

def prefixProd (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, f i

@[simp] theorem prefixSum_zero (f : ℕ → ℝ) : prefixSum f 0 = 0 := by
  simp [prefixSum]

@[simp] theorem prefixProd_zero (f : ℕ → ℝ) : prefixProd f 0 = 1 := by
  simp [prefixProd]

theorem prefixSum_succ (f : ℕ → ℝ) (n : ℕ) :
    prefixSum f (n+1) = prefixSum f n + f n := Finset.sum_range_succ f n

theorem prefixProd_succ (f : ℕ → ℝ) (n : ℕ) :
    prefixProd f (n+1) = prefixProd f n * f n := Finset.prod_range_succ f n

theorem prefixProd_pos (f : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, 0 < f i) :
    0 < prefixProd f n :=
  Finset.prod_pos fun i hi => h i (Finset.mem_range.mp hi)

private theorem weighted_prefix (d w : ℕ → ℝ) (n : ℕ)
    (hd : ∀ j ≤ n, 0 ≤ prefixSum d j)
    (hw : ∀ i, i + 1 < n → w i ≤ w (i+1)) :
    prefixSum (fun i => d i * w i) n ≤ prefixSum d n * w (n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [prefixSum_succ, prefixSum_succ, Nat.succ_sub_one]
      by_cases hn : n = 0
      · subst n
        simp
      · have hb := ih (fun j hj => hd j (by omega)) (fun i hi => hw i (by omega))
        have hmono : w (n-1) ≤ w n := by
          have h := hw (n-1) (by omega)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
        have hsum := hb.trans (mul_le_mul_of_nonneg_left hmono (hd n (by omega)))
        calc
          _ ≤ prefixSum d n * w n + d n * w n := add_le_add hsum le_rfl
          _ = _ := (add_mul _ _ _).symm

/-- Equal total and smaller prefix sums give a larger product for a decreasing positive list. -/
theorem prefix_product_comparison (x y : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i < n, 0 < x i) (hy : ∀ i < n, 0 < y i)
    (hxsort : ∀ i, i + 1 < n → x (i+1) ≤ x i)
    (hprefix : ∀ j ≤ n, prefixSum x j ≤ prefixSum y j)
    (htotal : prefixSum x n = prefixSum y n) :
    prefixProd y n ≤ prefixProd x n := by
  let d : ℕ → ℝ := fun i => y i - x i
  let w : ℕ → ℝ := fun i => (x i)⁻¹
  have hdiff (j : ℕ) : prefixSum d j = prefixSum y j - prefixSum x j := by
    simp [d, prefixSum, Finset.sum_sub_distrib]
  have hnonneg (j : ℕ) (hj : j ≤ n) : 0 ≤ prefixSum d j := by
    rw [hdiff]
    exact sub_nonneg.mpr (hprefix j hj)
  have hmono (i : ℕ) (hi : i+1 < n) : w i ≤ w (i+1) := by
    exact inv_anti₀ (hx (i+1) hi) (hxsort i hi)
  have hweighted := weighted_prefix d w n hnonneg hmono
  rw [hdiff, htotal, sub_self, zero_mul] at hweighted
  have hlogs : (∑ i ∈ Finset.range n, (Real.log (y i) - Real.log (x i))) ≤
      prefixSum (fun i => d i * w i) n := by
    apply Finset.sum_le_sum
    intro i hi
    have hx' := hx i (Finset.mem_range.mp hi)
    have hy' := hy i (Finset.mem_range.mp hi)
    rw [← Real.log_div hy'.ne' hx'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hy' hx')).trans_eq
    simp [d, w, div_eq_mul_inv, sub_mul, hx'.ne']
  have hlogprod : Real.log (prefixProd y n) ≤ Real.log (prefixProd x n) := by
    unfold prefixProd
    rw [Real.log_prod (fun i hi => (hy i (Finset.mem_range.mp hi)).ne'),
      Real.log_prod (fun i hi => (hx i (Finset.mem_range.mp hi)).ne')]
    apply sub_nonpos.mp
    simpa only [Finset.sum_sub_distrib] using hlogs.trans hweighted
  exact (Real.log_le_log_iff (prefixProd_pos y n hy) (prefixProd_pos x n hx)).mp hlogprod

/-- Trimming the last entry at the first prefix overshoot permits exact-total comparison. -/
theorem product_at_first_overshoot (x y : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i < n+1, 0 < x i) (hy : ∀ i < n+1, 0 < y i)
    (hxsort : ∀ i, i + 1 < n+1 → x (i+1) ≤ x i)
    (hprefix : ∀ j ≤ n, prefixSum x j ≤ prefixSum y j)
    (hgt : prefixSum y (n+1) < prefixSum x (n+1)) :
    prefixProd y (n+1) ≤ prefixProd x (n+1) := by
  let a := prefixSum y (n+1) - prefixSum x n
  let z : ℕ → ℝ := fun i => if i = n then a else x i
  have ha0 : 0 < a := by
    unfold a
    rw [prefixSum_succ y]
    linarith [hprefix n le_rfl, hy n (by omega)]
  have ha1 : a ≤ x n := by
    rw [prefixSum_succ x] at hgt
    unfold a
    linarith
  have hz (i : ℕ) (hi : i < n+1) : 0 < z i := by
    by_cases he : i = n
    · simpa [z, he] using ha0
    · simpa [z, he] using hx i hi
  have hzx (i : ℕ) (hi : i < n+1) : z i ≤ x i := by
    by_cases he : i = n
    · simpa [z, he] using ha1
    · simp [z, he]
  have hzsort (i : ℕ) (hi : i+1 < n+1) : z (i+1) ≤ z i := by
    have hne : i ≠ n := by omega
    rw [show z i = x i by simp [z, hne]]
    exact (hzx (i+1) hi).trans (hxsort i hi)
  have hsum (j : ℕ) (hj : j ≤ n) : prefixSum z j = prefixSum x j := by
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp hi
    simp [z, show i ≠ n by omega]
  have hend : prefixSum z (n+1) = prefixSum y (n+1) := by
    rw [prefixSum_succ z, hsum n le_rfl]
    simp [z, a]
  have hprefix' (j : ℕ) (hj : j ≤ n+1) : prefixSum z j ≤ prefixSum y j := by
    by_cases he : j = n+1
    · simp [he, hend]
    · rw [hsum j (by omega)]
      exact hprefix j (by omega)
  have hzy := prefix_product_comparison z y (n+1) hz hy hzsort hprefix' hend
  exact hzy.trans (Finset.prod_le_prod
    (fun i hi => (hz i (Finset.mem_range.mp hi)).le)
    (fun i hi => hzx i (Finset.mem_range.mp hi)))

def fraction (weight denominator : ℕ → ℕ) (i : ℕ) : ℝ :=
  (weight i : ℝ) / (denominator i : ℝ)

private theorem residual_integral (target : ℤ) (weight denominator : ℕ → ℕ) (n : ℕ)
    (hden : ∀ i < n, 0 < denominator i) :
    ∃ z : ℤ, ((target : ℝ) - prefixSum (fraction weight denominator) n) *
      prefixProd (fun i => (denominator i : ℝ)) n = z := by
  induction n with
  | zero => exact ⟨target, by simp⟩
  | succ n ih =>
      obtain ⟨z,hz⟩ := ih (fun i hi => hden i (by omega))
      let Q := ∏ i ∈ Finset.range n, denominator i
      have hQ : prefixProd (fun i => (denominator i : ℝ)) n = (Q : ℝ) := by
        simp [Q, prefixProd]
      have hd : (denominator n : ℝ) ≠ 0 := by
        exact_mod_cast (hden n (by omega)).ne'
      refine ⟨z * (denominator n : ℤ) - (weight n : ℤ) * (Q : ℤ), ?_⟩
      rw [prefixSum_succ, prefixProd_succ]
      push_cast
      calc
        _ = (((target : ℝ) - prefixSum (fraction weight denominator) n) *
              prefixProd (fun i => (denominator i : ℝ)) n) * (denominator n : ℝ) -
            (weight n : ℝ) * prefixProd (fun i => (denominator i : ℝ)) n := by
              simp only [fraction]
              field_simp [hd]; ring
        _ = _ := by rw [hz, hQ]

theorem residual_gap (target : ℤ) (weight denominator : ℕ → ℕ) (n : ℕ)
    (hden : ∀ i < n, 0 < denominator i) (hweight : ∀ i < n, 0 < weight i)
    (hR : 0 < (target : ℝ) - prefixSum (fraction weight denominator) n) :
    prefixProd (fraction weight denominator) n /
        prefixProd (fun i => (weight i : ℝ)) n ≤
      (target : ℝ) - prefixSum (fraction weight denominator) n := by
  let D := prefixProd (fun i => (denominator i : ℝ)) n
  let W := prefixProd (fun i => (weight i : ℝ)) n
  have hD : 0 < D := prefixProd_pos _ _ (fun i hi => by exact_mod_cast hden i hi)
  have hW : 0 < W := prefixProd_pos _ _ (fun i hi => by exact_mod_cast hweight i hi)
  have hprod : prefixProd (fraction weight denominator) n = W/D := by
    simp [D, W, prefixProd, fraction, Finset.prod_div_distrib]
  obtain ⟨z,hz⟩ := residual_integral target weight denominator n hden
  have hz' : (0 : ℤ) < z := by
    exact_mod_cast (show (0 : ℝ) < (z : ℝ) from hz ▸ mul_pos hR hD)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  rw [hprod]
  change W / D / W ≤ _
  have hdiv : W / D / W = 1 / D := by field_simp [hD.ne',hW.ne']
  rw [hdiv]
  apply (div_le_iff₀ hD).mpr
  rw [hz]
  exact hz1

end

end A398550

namespace A398550

noncomputable section

/-- The descending list of weights from 1 to n with the reserved weight omitted. -/
def availableWeight (n w i : ℕ) : ℕ :=
  if w < n - i then n - i else n - i - 1

theorem availableWeight_mem {n w i : ℕ} (hi : i < n-1) :
    0 < availableWeight n w i ∧ availableWeight n w i ≤ n ∧ availableWeight n w i ≠ w := by
  unfold availableWeight
  split <;> omega

theorem availableWeight_strict {n w i j : ℕ} (hij : i < j) (hj : j < n-1) :
    availableWeight n w j < availableWeight n w i := by
  unfold availableWeight
  split <;> split <;> omega

theorem availableWeight_surj {n w v : ℕ} (hw : 0 < w) (hwn : w ≤ n)
    (hv : 0 < v) (hvn : v ≤ n) (hvw : v ≠ w) :
    ∃ i < n-1, availableWeight n w i = v := by
  by_cases h : w < v
  · refine ⟨n-v,by omega,?_⟩
    unfold availableWeight
    rw [show n-(n-v) = v by omega, if_pos h]
  · refine ⟨n-v-1,by omega,?_⟩
    unfold availableWeight
    rw [show n-(n-v-1) = v+1 by omega, if_neg (by omega : ¬w < v+1)]
    omega

/-- The reference starts with the second-largest available weight except when n is reserved. -/
def weightIndex (n w i : ℕ) : ℕ :=
  if w = n then i else if i = 0 then 1 else if i = 1 then 0 else i

def refWeight (n w i : ℕ) : ℕ := availableWeight n w (weightIndex n w i)

theorem weightIndex_involution (n w i : ℕ) :
    weightIndex n w (weightIndex n w i) = i := by
  by_cases h : w = n
  · simp [weightIndex,h]
  · by_cases h0 : i = 0
    · simp [weightIndex,h,h0]
    · by_cases h1 : i = 1
      · simp [weightIndex,h,h1]
      · simp [weightIndex,h,h0,h1]

theorem weightIndex_lt {n w j i : ℕ} (h : 2 ≤ j) (hi : i < j) :
    weightIndex n w i < j := by
  unfold weightIndex
  split_ifs <;> omega

theorem refWeight_mem {n w i : ℕ} (hn : 4 ≤ n) (hi : i < n-1) :
    0 < refWeight n w i ∧ refWeight n w i ≤ n ∧ refWeight n w i ≠ w :=
  availableWeight_mem (weightIndex_lt (by omega) hi)

theorem refWeight_first {n w : ℕ} (hn : 4 ≤ n) (hw : w ≤ n) :
    refWeight n w 0 = if w = n-1 then n-2 else n-1 := by
  unfold refWeight weightIndex availableWeight
  split
  · rename_i h
    subst w
    simp [show n ≠ n-1 by omega]
  · rename_i h
    by_cases he : w = n-1
    · simp [he]; omega
    · simp [he, show w < n-1 by omega]

theorem refWeight_second {n w : ℕ} (hn : 4 ≤ n) (hw : w ≤ n) :
    refWeight n w 1 = if w = n then n-2 else n := by
  by_cases h : w = n
  · simp [refWeight,weightIndex,availableWeight,h,show ¬n < n-1 by omega]; omega
  · simp [refWeight,weightIndex,availableWeight,h,show w<n by omega]

theorem refWeight_tail {n w i : ℕ} (hi : 2 ≤ i) :
    refWeight n w i = if w < n-i then n-i else n-i-1 := by
  unfold refWeight weightIndex availableWeight
  by_cases h : w=n
  · simp [h]
  · simp [h,show i≠0 by omega,show i≠1 by omega]

def baseProduct (n w : ℕ) : ℝ :=
  ((refWeight n w 1 : ℝ) + 1) / ((n : ℝ) - (refWeight n w 0 : ℝ))

theorem baseProduct_cases {n w : ℕ} (hn : 4 ≤ n) (hw : w ≤ n) :
    baseProduct n w =
      if w = n then (n : ℝ)-1 else if w = n-1 then ((n : ℝ)+1)/2 else (n : ℝ)+1 := by
  unfold baseProduct
  rw [refWeight_first hn hw, refWeight_second hn hw]
  have h1 : (((n-1 : ℕ) : ℝ)) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have h2 : (((n-2 : ℕ) : ℝ)) = (n : ℝ)-2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat]
  by_cases h : w = n
  · subst w
    simp [show n ≠ n-1 by omega,h1,h2]
    ring
  · by_cases h' : w = n-1
    · simp [h',h2,show n-1 ≠ n by omega]
    · simp [h,h',h1]

def growth (weight : ℕ) (q : ℝ) : ℝ := q * ((weight : ℝ)*q+1)

/-- Product of the first j reference denominators. -/
def refProduct (n w : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => baseProduct n w
  | j+3 => growth (refWeight n w (j+2)) (refProduct n w (j+2))

def refDenominator (n w : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => baseProduct n w
  | j+2 => (refWeight n w (j+2) : ℝ) * refProduct n w (j+2) + 1

def refFraction (n w : ℕ) (i : ℕ) : ℝ :=
  (refWeight n w i : ℝ) / refDenominator n w i

theorem refProduct_succ {n w j : ℕ} (hj : 2 ≤ j) :
    refProduct n w (j+1) = growth (refWeight n w j) (refProduct n w j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

theorem refProduct_ge_one {n w : ℕ} (hn : 4 ≤ n) (hw : w ≤ n) (j : ℕ) :
    1 ≤ refProduct n w j := by
  induction j with
  | zero => norm_num [refProduct]
  | succ j ih =>
      by_cases h : 2 ≤ j
      · rw [refProduct_succ h]
        unfold growth
        have hnonneg : 0 ≤ (refWeight n w j : ℝ) := by positivity
        exact ih.trans (le_mul_of_one_le_right (zero_le_one.trans ih)
          (le_add_of_nonneg_left (mul_nonneg hnonneg (zero_le_one.trans ih))))
      · have hj : j = 0 ∨ j = 1 := by omega
        rcases hj with rfl | rfl
        · norm_num [refProduct]
        · change 1 ≤ baseProduct n w
          rw [baseProduct_cases hn hw]
          have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
          split_ifs <;> linarith

theorem refDenominator_pos {n w : ℕ} (hn : 4 ≤ n) (hw : w ≤ n) (i : ℕ) :
    0 < refDenominator n w i := by
  cases i with
  | zero => norm_num [refDenominator]
  | succ i =>
      cases i with
      | zero =>
          have h := refProduct_ge_one hn hw 2
          change 0 < baseProduct n w
          change 1 ≤ baseProduct n w at h
          linarith
      | succ i =>
          change 0 < (refWeight n w (i+2) : ℝ) * refProduct n w (i+2) + 1
          have h := refProduct_ge_one hn hw (i+2)
          exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (zero_le_one.trans h)) zero_lt_one

theorem refFraction_pos {n w i : ℕ} (hn : 4 ≤ n) (hw : w ≤ n) (hi : i < n-1) :
    0 < refFraction n w i :=
  div_pos (by exact_mod_cast (refWeight_mem hn hi).1) (refDenominator_pos hn hw i)

theorem ref_denominator_product (n w j : ℕ) :
    prefixProd (refDenominator n w) j = refProduct n w j := by
  induction j with
  | zero => simp [refProduct]
  | succ j ih =>
      rw [prefixProd_succ, ih]
      cases j with
      | zero => norm_num [refProduct,refDenominator]
      | succ j =>
          cases j with
          | zero => simp [refProduct,refDenominator]
          | succ j => rfl

theorem ref_fraction_product (n w j : ℕ) :
    prefixProd (refFraction n w) j =
      prefixProd (fun i => (refWeight n w i : ℝ)) j / refProduct n w j := by
  unfold refFraction
  simp only [prefixProd, Finset.prod_div_distrib]
  change _ / prefixProd (refDenominator n w) j = _
  rw [ref_denominator_product]

theorem ref_gap {n w j : ℕ} (hn : 4 ≤ n) (hw : w ≤ n) (hj : 2 ≤ j) :
    (n : ℝ) - prefixSum (refFraction n w) j = 1 / refProduct n w j := by
  induction j, hj using Nat.le_induction with
  | base =>
      rw [prefixSum_succ, prefixSum_succ, prefixSum_zero,zero_add]
      change (n : ℝ) - (((refWeight n w 0 : ℝ) / 1) +
        (refWeight n w 1 : ℝ) / baseProduct n w) = 1 / baseProduct n w
      rw [div_one]
      have hsub : (n : ℝ) - (refWeight n w 0 : ℝ) ≠ 0 := by
        have h := refWeight_first hn hw
        have hne : n ≠ refWeight n w 0 := by split_ifs at h <;> omega
        exact sub_ne_zero.mpr (by exact_mod_cast hne)
      unfold baseProduct
      field_simp [hsub,show (refWeight n w 1 : ℝ)+1 ≠ 0 by positivity]
      ; ring
  | succ j hj ih =>
      rw [prefixSum_succ, refProduct_succ hj]
      have hden : refDenominator n w j =
          (refWeight n w j : ℝ) * refProduct n w j + 1 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hj
        rfl
      rw [show (n : ℝ) - (prefixSum (refFraction n w) j + refFraction n w j) =
          ((n : ℝ) - prefixSum (refFraction n w) j) - refFraction n w j by ring,
        ih,refFraction,hden]
      have hq : 0 < refProduct n w j := (by norm_num : (0 : ℝ) < 1).trans_le
        (refProduct_ge_one hn hw j)
      have hD : 0 < (refWeight n w j : ℝ)*refProduct n w j+1 :=
        add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hq.le) zero_lt_one
      unfold growth
      field_simp [hq.ne',hD.ne']
      ; ring

end

end A398550

namespace A398550

noncomputable section

open scoped BigOperators

theorem available_injOn {n w j : ℕ} (hj : j ≤ n-1) :
    Set.InjOn (availableWeight n w) ↑(Finset.range j) := by
  intro a ha b hb he
  have ha' : a < j := Finset.mem_range.mp ha
  have hb' : b < j := Finset.mem_range.mp hb
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact ((availableWeight_strict hab (hb'.trans_le hj)).ne he.symm).elim
  · rfl
  · exact ((availableWeight_strict hba (ha'.trans_le hj)).ne he).elim

theorem reference_injOn {n w j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n-1) :
    Set.InjOn (refWeight n w) ↑(Finset.range j) := by
  intro a ha b hb he
  have hab := available_injOn hjn
    (Finset.mem_range.mpr (weightIndex_lt hj (Finset.mem_range.mp ha)))
    (Finset.mem_range.mpr (weightIndex_lt hj (Finset.mem_range.mp hb))) he
  have := congrArg (weightIndex n w) hab
  simpa only [weightIndex_involution] using this

theorem reference_image {n w j : ℕ} (hj : 2 ≤ j) :
    (Finset.range j).image (refWeight n w) = (Finset.range j).image (availableWeight n w) := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨weightIndex n w i,Finset.mem_range.mpr (weightIndex_lt hj (Finset.mem_range.mp hi)),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨weightIndex n w i,Finset.mem_range.mpr (weightIndex_lt hj (Finset.mem_range.mp hi)),?_⟩
    simp only [refWeight,weightIndex_involution]

def weightProduct (n w : ℕ) (j : ℕ) : ℝ :=
  prefixProd (fun i => (refWeight n w i : ℝ)) j

/-- Among subsets of equal size, the decreasing available list has the greatest product. -/
theorem weight_product_le {n w j : ℕ} (hw : 0 < w) (hwn : w ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n-1) (v : ℕ → ℕ)
    (hvinj : Set.InjOn v ↑(Finset.range j))
    (hv : ∀ i < j, 0 < v i ∧ v i ≤ n ∧ v i ≠ w) :
    prefixProd (fun i => (v i : ℝ)) j ≤ weightProduct n w j := by
  let A := (Finset.range j).image v
  let B := (Finset.range j).image (availableWeight n w)
  let c : ℝ := (availableWeight n w (j-1) : ℝ)
  have hA : A.card = j := (Finset.card_image_of_injOn hvinj).trans (Finset.card_range j)
  have hB : B.card = j := (Finset.card_image_of_injOn (available_injOn hjn)).trans (Finset.card_range j)
  have hcard : (A \ B).card = (B \ A).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm B A,hA,hB]
  have hlow : ∀ a ∈ A \ B, (a : ℝ) ≤ c := by
    intro a ha
    obtain ⟨haA,haB⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp haA
    have hvi := hv i (Finset.mem_range.mp hi)
    obtain ⟨t,ht,htval⟩ := availableWeight_surj hw hwn (he ▸ hvi.1)
      (he ▸ hvi.2.1) (he ▸ hvi.2.2)
    have ht' : j ≤ t := by
      by_contra! ht'
      exact haB (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr ht',htval⟩)
    unfold c
    rw [← htval]
    exact_mod_cast (availableWeight_strict (by omega : j-1<t) ht).le
  have hhigh : ∀ b ∈ B \ A, c ≤ (b : ℝ) := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hb).1
    have ht' := Finset.mem_range.mp ht
    have hmono : availableWeight n w (j-1) ≤ availableWeight n w t := by
      rcases lt_or_eq_of_le (by omega : t ≤ j-1) with hlt | rfl
      · exact (availableWeight_strict hlt (by omega : j-1<n-1)).le
      · rfl
    unfold c
    exact_mod_cast hmono
  have hlo : (∏ v ∈ A \ B, (v : ℝ)) ≤ c ^ (A \ B).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) hlow
  have hhi : c ^ (B \ A).card ≤ (∏ v ∈ B \ A, (v : ℝ)) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by unfold c; positivity) hhigh
  rw [hcard] at hlo
  have hsame := mul_le_mul_of_nonneg_right (hlo.trans hhi)
    (show 0 ≤ ∏ v ∈ A ∩ B, (v : ℝ) from Finset.prod_nonneg (fun _ _ => by positivity))
  have hleft : A \ (A ∩ B) = A \ B := by ext a; simp
  have hright : B \ (A ∩ B) = B \ A := by ext a; simp
  rw [← hleft,← hright,Finset.prod_sdiff Finset.inter_subset_left,
    Finset.prod_sdiff Finset.inter_subset_right] at hsame
  unfold weightProduct prefixProd
  rw [← Finset.prod_image hvinj, ← Finset.prod_image (reference_injOn hj hjn), reference_image hj]
  exact hsame

def totalWeight (n : ℕ) : ℝ := ∏ w ∈ Finset.Icc 1 n, (w : ℝ)

theorem totalWeight_pos (n : ℕ) : 0 < totalWeight n := by
  unfold totalWeight
  apply Finset.prod_pos
  intro a ha
  have := (Finset.mem_Icc.mp ha).1
  exact_mod_cast (by omega : 0 < a)

theorem available_image_full {n w : ℕ} (hw : 0 < w) (hwn : w ≤ n) :
    (Finset.range (n-1)).image (availableWeight n w) = (Finset.Icc 1 n).erase w := by
  ext v
  simp only [Finset.mem_image,Finset.mem_range,Finset.mem_erase,Finset.mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hm := availableWeight_mem (w := w) hi
    omega
  · rintro ⟨hv,hl,hu⟩
    exact availableWeight_surj hw hwn (by omega) hu hv

theorem complete_weight_product {n w : ℕ} (hw : 0 < w) (hwn : w ≤ n)
    (v : ℕ → ℕ) (hvinj : Set.InjOn v ↑(Finset.range (n-1)))
    (himage : (Finset.range (n-1)).image v = (Finset.Icc 1 n).erase w) :
    prefixProd (fun i => (v i : ℝ)) (n-1) * (w : ℝ) = totalWeight n := by
  unfold prefixProd totalWeight
  rw [← Finset.prod_image hvinj,himage]
  exact Finset.prod_erase_mul _ _ (Finset.mem_Icc.mpr ⟨by omega,hwn⟩)

theorem reference_total_weight {n w : ℕ} (hn : 4 ≤ n) (hw : 0 < w) (hwn : w ≤ n) :
    weightProduct n w (n-2) * (if w ≤ 2 then 2 else (w : ℝ)) = totalWeight n := by
  have ht := complete_weight_product hw hwn (refWeight n w) (reference_injOn (by omega) le_rfl)
    ((reference_image (by omega : 2 ≤ n-1)).trans (available_image_full hw hwn))
  rw [show n-1 = n-2+1 by omega, prefixProd_succ] at ht
  have hlast : refWeight n w (n-2) = if w = 1 then 2 else 1 := by
    rw [refWeight_tail (by omega), show n-(n-2)=2 by omega]
    split_ifs <;> omega
  have hfactor : (refWeight n w (n-2) : ℝ) * (w : ℝ) =
      if w ≤ 2 then 2 else (w : ℝ) := by
    rw [hlast]
    by_cases h : w = 1
    · simp [h]
    · by_cases h2 : w = 2
      · simp [h2]
      · simp [h,show ¬w ≤ 2 by omega]
  unfold weightProduct
  rw [← hfactor,← mul_assoc]
  exact ht

end

end A398550

namespace A398550

theorem prefixSum_monotone_to (f : ℕ → ℝ) (n : ℕ) (hp : ∀ i < n, 0 ≤ f i)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : prefixSum f i ≤ prefixSum f j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
      rw [prefixSum_succ]
      exact (ih (by omega)).trans (le_add_of_nonneg_right (hp j (by omega)))

theorem positive_fraction {v d : ℕ → ℕ} {i : ℕ} (hv : 0 < v i) (hd : 0 < d i) :
    0 < fraction v d i := by
  unfold fraction
  exact div_pos (by exact_mod_cast hv) (by exact_mod_cast hd)

theorem first_dominated {n w X : ℕ} (hn : 4 ≤ n) (hw : 0 < w) (hwn : w ≤ n)
    (hX : 0 < X) (v d : ℕ → ℕ) (hv : ∀ i < n-1, 0 < v i ∧ v i ≤ n ∧ v i ≠ w)
    (hd : ∀ i < n-1, 0 < d i)
    (hsum : prefixSum (fraction v d) (n-1) + (w : ℝ)/(X : ℝ) = (n : ℝ)) :
    prefixSum (fraction v d) 1 ≤ prefixSum (refFraction n w) 1 := by
  have hv0 := hv 0 (by omega)
  have hd0 := hd 0 (by omega)
  have hreserve : 0 < (w : ℝ)/(X : ℝ) :=
    div_pos (by exact_mod_cast hw) (by exact_mod_cast hX)
  have hsingle : prefixSum (fraction v d) 1 ≤ prefixSum (fraction v d) (n-1) :=
    prefixSum_monotone_to _ _ (fun i hi => (positive_fraction (hv i hi).1 (hd i hi)).le)
      (by omega) le_rfl
  rw [prefixSum_succ (fraction v d) 0, prefixSum_zero,zero_add] at hsingle
  rw [prefixSum_succ (fraction v d) 0,prefixSum_succ (refFraction n w) 0,
    prefixSum_zero,prefixSum_zero,zero_add,zero_add]
  change fraction v d 0 ≤ (refWeight n w 0 : ℝ)/1
  rw [div_one, refWeight_first hn hwn]
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD : 0 < (d 0 : ℝ) := by exact_mod_cast hd0
  have hV : ((v 0 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hv0.2.1
  by_cases h0 : d 0 = 1
  · have hlt : v 0 < n := by
      have hh : fraction v d 0 < (n : ℝ) := by linarith
      have hcast : (v 0 : ℝ) < (n : ℝ) := by simpa [fraction,h0] using hh
      exact_mod_cast hcast
    simp only [fraction,h0,Nat.cast_one,div_one]
    split_ifs with h
    · exact_mod_cast (show v 0 ≤ n-2 by omega)
    · exact_mod_cast (show v 0 ≤ n-1 by omega)
  · have hD2 : (2 : ℝ) ≤ d 0 := by exact_mod_cast (show 2 ≤ d 0 by omega)
    have hh : fraction v d 0 ≤ (n : ℝ)/2 := by
      apply (div_le_iff₀ hD).mpr
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hD2)]
    apply hh.trans
    split_ifs
    · rw [Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast
      linarith
    · rw [Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      linarith

/-- A proper prefix cannot outrun a saturated reference with the largest available weights. -/
theorem prefix_dominance {n w X : ℕ} (hn : 4 ≤ n) (hw : 0 < w) (hwn : w ≤ n)
    (hX : 0 < X) (v d : ℕ → ℕ) (hv : ∀ i < n-1, 0 < v i ∧ v i ≤ n ∧ v i ≠ w)
    (hvinj : Set.InjOn v ↑(Finset.range (n-1))) (hd : ∀ i < n-1, 0 < d i)
    (hsort : ∀ i, i+1 < n-1 → fraction v d (i+1) ≤ fraction v d i)
    (hsum : prefixSum (fraction v d) (n-1) + (w : ℝ)/(X : ℝ) = (n : ℝ)) :
    ∀ j ≤ n-2, prefixSum (fraction v d) j ≤ prefixSum (refFraction n w) j := by
  let f := fraction v d
  have hp : ∀ i < n-1, 0 < f i := fun i hi => positive_fraction (hv i hi).1 (hd i hi)
  have hreserve : 0 < (w : ℝ)/(X : ℝ) :=
    div_pos (by exact_mod_cast hw) (by exact_mod_cast hX)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hJ
      cases j with
      | zero => simp
      | succ k =>
          by_cases hk : k = 0
          · subst k
            exact first_dominated hn hw hwn hX v d hv hd hsum
          · have h2 : 2 ≤ k+1 := by omega
            by_contra! he
            have hpre := product_at_first_overshoot f (refFraction n w) k
              (fun i hi => hp i (by omega)) (fun i hi => refFraction_pos hn hwn (by omega))
              (fun i hi => hsort i (by omega)) (fun i hi => ih i (by omega) (by omega)) he
            have hweight := weight_product_le hw hwn h2 (by omega) v
              (fun a ha b hb => hvinj
                (Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega))
                (Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega)))
              (fun i hi => hv i (by omega))
            have hR : 0 < (n : ℝ) - prefixSum f (k+1) := by
              have hle := prefixSum_monotone_to f (n-1)
                (fun i hi => (hp i hi).le) (show k+1 ≤ n-1 by omega) le_rfl
              change prefixSum f (n-1) + (w : ℝ)/(X : ℝ) = (n : ℝ) at hsum
              linarith
            have hRint := residual_gap (n : ℤ) v d (k+1)
              (fun i hi => hd i (by omega)) (fun i hi => (hv i (by omega)).1)
              (by simpa only [Int.cast_natCast] using hR)
            rw [Int.cast_natCast] at hRint
            let Q := refProduct n w (k+1)
            have hQ : 0 < Q := zero_lt_one.trans_le (refProduct_ge_one hn hwn _)
            have hW : 0 < prefixProd (fun i => (v i : ℝ)) (k+1) :=
              prefixProd_pos _ _ (fun i hi => by exact_mod_cast (hv i (by omega)).1)
            have hjoin : 1/Q ≤ prefixProd f (k+1) / prefixProd (fun i => (v i : ℝ)) (k+1) := by
              apply (le_div_iff₀ hW).mpr
              rw [ref_fraction_product] at hpre
              exact (show 1/Q * prefixProd (fun i => (v i : ℝ)) (k+1) ≤ weightProduct n w (k+1)/Q
                from by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hweight hQ.le).trans hpre
            have hRef : (n : ℝ) - prefixSum (refFraction n w) (k+1) = 1/Q := ref_gap hn hwn h2
            linarith [hjoin.trans hRint]

/-- Clearing the last reserve inequality after the product comparison. -/
private theorem reserve_algebra (X w Q K A W : ℝ)
    (hX : 0 < X) (hw : 0 < w) (hQ : 0 < Q) (hK : 0 < K) (hW : 0 < W)
    (hprod : A*w = W*K) (h : ((W/Q)*(1/Q-w/X))/A ≤ w/X) :
    X ≤ K*Q^2+w*Q := by
  have ha : A = W*K/w := (eq_div_iff hw.ne').mpr hprod
  rw [ha] at h
  have he : (W / Q * (1 / Q - w / X)) / (W * K / w) = (1/Q-w/X)*w/(K*Q) := by
    field_simp [hX.ne',hw.ne',hQ.ne',hK.ne',hW.ne']
  rw [he] at h
  have h' := (div_le_iff₀ (mul_pos hK hQ)).mp h
  have lhs : (1 / Q - w / X) * w * (X*Q) = (X-w*Q)*w := by
    field_simp [hX.ne',hQ.ne']
  have rhs : w / X * (K * Q) * (X*Q) = (K*Q^2)*w := by
    field_simp [hX.ne']
  have h'' := mul_le_mul_of_nonneg_right h' (mul_pos hX hQ).le
  rw [lhs,rhs] at h''
  linarith [le_of_mul_le_mul_right h'' hw]

theorem reserve_bound {n w X : ℕ} (hn : 4 ≤ n) (hw : 0 < w) (hwn : w ≤ n)
    (hX : 0 < X) (v d : ℕ → ℕ) (hv : ∀ i < n-1, 0 < v i ∧ v i ≤ n ∧ v i ≠ w)
    (hvinj : Set.InjOn v ↑(Finset.range (n-1)))
    (himage : (Finset.range (n-1)).image v = (Finset.Icc 1 n).erase w)
    (hd : ∀ i < n-1, 0 < d i)
    (hsort : ∀ i, i+1 < n-1 → fraction v d (i+1) ≤ fraction v d i)
    (hsum : prefixSum (fraction v d) (n-1) + (w : ℝ)/(X : ℝ) = (n : ℝ)) :
    (X : ℝ) ≤ (if w ≤ 2 then 2 else (w : ℝ)) * (refProduct n w (n-2))^2 +
      (w : ℝ) * refProduct n w (n-2) := by
  let f := fraction v d
  let Q := refProduct n w (n-2)
  let K : ℝ := if w ≤ 2 then 2 else (w : ℝ)
  let W := weightProduct n w (n-2)
  let A := prefixProd (fun i => (v i : ℝ)) (n-1)
  let r := (w : ℝ)/(X : ℝ)
  have hX' : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hw' : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hr : 0 < r := div_pos hw' hX'
  have hQ : 0 < Q := zero_lt_one.trans_le (refProduct_ge_one hn hwn _)
  have hK : 0 < K := by unfold K; split <;> positivity
  have hW : 0 < W := prefixProd_pos _ _ (fun i hi => by
    exact_mod_cast (refWeight_mem (w := w) hn (show i<n-1 by omega)).1)
  have hA : 0 < A := prefixProd_pos _ _ (fun i hi => by exact_mod_cast (hv i hi).1)
  change (X : ℝ) ≤ K*Q^2 + (w : ℝ)*Q
  change prefixSum f (n-1) + r = (n : ℝ) at hsum
  by_cases h : 1/Q ≤ r
  · have hx : (X : ℝ) ≤ (w : ℝ)*Q := by
      have hXQ := (le_div_iff₀ hX').mp h
      apply (div_le_iff₀ hQ).mp
      simpa only [one_div_mul_eq_div] using hXQ
    linarith [show 0 ≤ K*Q^2 by positivity]
  · have ht : 0 < 1/Q-r := sub_pos.mpr (lt_of_not_ge h)
    let g : ℕ → ℝ := fun i => if i = n-2 then 1/Q-r else refFraction n w i
    have hg (i : ℕ) (hi : i < n-1) : 0 < g i := by
      unfold g
      split
      · exact ht
      · exact refFraction_pos hn hwn hi
    have hex (i : ℕ) (hi : i < n-2) : g i = refFraction n w i := by
      simp [g, show i ≠ n-2 by omega]
    have hpresum (j : ℕ) (hj : j ≤ n-2) :
        prefixSum g j = prefixSum (refFraction n w) j := by
      unfold prefixSum
      exact Finset.sum_congr rfl (fun i hi => hex i ((Finset.mem_range.mp hi).trans_le hj))
    have hpreprod : prefixProd g (n-2) = prefixProd (refFraction n w) (n-2) := by
      unfold prefixProd
      exact Finset.prod_congr rfl (fun i hi => hex i (Finset.mem_range.mp hi))
    have hfull : prefixSum f (n-1) = prefixSum g (n-1) := by
      have hgap : (n : ℝ)-prefixSum (refFraction n w) (n-2) = 1/Q := ref_gap hn hwn (by omega)
      conv_rhs => rw [show n-1=n-2+1 by omega,prefixSum_succ,hpresum _ le_rfl]
      have htail : g (n-2) = 1/Q-r := if_pos rfl
      linarith
    have hcomp := prefix_product_comparison f g (n-1)
      (fun i hi => positive_fraction (hv i hi).1 (hd i hi)) hg hsort
      (fun j hj => by
        by_cases hj' : j ≤ n-2
        · rw [hpresum j hj']
          exact prefix_dominance hn hw hwn hX v d hv hvinj hd hsort hsum j hj'
        · rw [show j=n-1 by omega,hfull]) hfull
    have hcomp' : (W/Q)*(1/Q-r) ≤ prefixProd f (n-1) := by
      have htail : g (n-2) = 1/Q-r := if_pos rfl
      conv_lhs at hcomp =>
        rw [show n-1 = n-2+1 by omega,prefixProd_succ,hpreprod,htail,
          ref_fraction_product]
      exact hcomp
    have hgap := residual_gap (n : ℤ) v d (n-1) hd (fun i hi => (hv i hi).1)
      (by rw [Int.cast_natCast]; change 0 < (n : ℝ)-prefixSum f (n-1); linarith)
    rw [Int.cast_natCast] at hgap
    have hgap' : prefixProd f (n-1)/A ≤ r :=
      hgap.trans_eq (by change prefixSum f (n-1)+r=(n : ℝ) at hsum; linarith)
    have hprod : A*(w : ℝ)=W*K :=
      (complete_weight_product hw hwn v hvinj himage).trans (reference_total_weight hn hw hwn).symm
    exact reserve_algebra _ _ _ _ _ _ hX' hw' hQ hK hW hprod
      ((div_le_div_of_nonneg_right hcomp' hA.le).trans hgap')

end A398550

namespace A398550

theorem reference_agrees {n w j : ℕ} (hn : 4 ≤ n) (_hw : w ≤ n-2)
    (hj : j ≤ n-2) (hjw : j ≤ n-w) :
    refProduct n w j = refProduct n 2 j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      by_cases h : 2 ≤ j
      · rw [refProduct_succ h,refProduct_succ h,ih (by omega) (by omega),
          refWeight_tail h,refWeight_tail h,if_pos (by omega : w < n-j),
          if_pos (by omega : 2 < n-j)]
      · rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
        · rfl
        · change baseProduct n w = baseProduct n 2
          rw [baseProduct_cases hn (by omega),baseProduct_cases hn (by omega)]
          simp [show w ≠ n by omega,show w ≠ n-1 by omega,
            show 2 ≠ n by omega,show 2 ≠ n-1 by omega]

/-- Advancing by one weight lowers the denominator of the comparison ratio by one. -/
private theorem growth_ratio_step (a : ℕ) (u q t : ℝ) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hscale : 1 ≤ u/((a : ℝ)+1)) (hq : u/((a : ℝ)+1)*t ≤ q) :
    u/(a : ℝ) * growth (a-1) t ≤ growth a q := by
  let z : ℝ := u/((a : ℝ)+1)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hz0 : 0 ≤ z := zero_le_one.trans hscale
  have hzt : 0 ≤ z*t := mul_nonneg hz0 ht0
  have htq : t ≤ q := (le_mul_of_one_le_left ht0 hscale).trans hq
  have he : u/(a : ℝ) = z * (((a : ℝ)+1)/(a : ℝ)) := by
    unfold z
    field_simp [ha0.ne',show (a : ℝ)+1 ≠ 0 by linarith]
  rw [he]
  unfold growth
  have hs : (((a : ℝ)+1)/(a : ℝ)) * (((a-1 : ℕ) : ℝ)*t+1) ≤ (a : ℝ)*t+1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha0,Nat.cast_sub ha]
    push_cast
    nlinarith
  calc
    _ = z*t * ((((a : ℝ)+1)/(a : ℝ)) * (((a-1 : ℕ) : ℝ)*t+1)) := by ring
    _ ≤ z*t * ((a : ℝ)*t+1) := mul_le_mul_of_nonneg_left hs hzt
    _ ≤ q * ((a : ℝ)*q+1) := mul_le_mul hq (by gcongr) (by positivity) (hzt.trans hq)

theorem reference_shift_ratio {n w : ℕ} (hn : 4 ≤ n) (hw : 3 ≤ w) (hwn : w ≤ n) :
    ((w : ℝ)+1)/3 * refProduct n w (n-2) ≤ refProduct n 2 (n-2) := by
  let s := max 2 (n-w)
  have hs2 : 2 ≤ s := le_max_left _ _
  have hsw : n-w ≤ s := le_max_right _ _
  have hsn : s ≤ n-2 := max_le (by omega) (by omega)
  have hbase : ((w : ℝ)+1)/(((n-s : ℕ) : ℝ)+1) * refProduct n w s ≤ refProduct n 2 s := by
    by_cases hs : w ≤ n-2
    · have he : s = n-w := max_eq_right (by omega)
      rw [he,show n-(n-w) = w by omega,div_self (by positivity),one_mul]
      exact (reference_agrees hn hs (by omega) le_rfl).le
    · have he : s = 2 := max_eq_left (by omega)
      rw [he]
      change ((w : ℝ)+1)/(((n-2 : ℕ) : ℝ)+1) * baseProduct n w ≤ baseProduct n 2
      rw [baseProduct_cases hn hwn,baseProduct_cases hn (by omega)]
      simp only [if_neg (show 2 ≠ n by omega),if_neg (show 2 ≠ n-1 by omega)]
      rw [Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast
      have hN : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hp : (0 : ℝ) < (n : ℝ)-2+1 := by linarith
      by_cases hh : w=n
      · subst w
        simp only [ite_true]
        have he' : (n : ℝ)-2+1 = (n : ℝ)-1 := by ring
        rw [he',div_mul_cancel₀ _ (by linarith)]
      · have h' : w=n-1 := by omega
        simp [h',show n-1 ≠ n by omega]
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        rw [div_mul_eq_mul_div, div_le_iff₀ hp]
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)+1 by linarith)
          (show 0 ≤ (n : ℝ)-2 by linarith)]
  have hratio (j : ℕ) (hsj : s ≤ j) (hjn : j ≤ n-2) :
      ((w : ℝ)+1)/(((n-j : ℕ) : ℝ)+1) * refProduct n w j ≤ refProduct n 2 j := by
    induction j, hsj using Nat.le_induction with
    | base => exact hbase
    | succ j hj ih =>
        have h2 : 2 ≤ j := hs2.trans hj
        have hh : n-j ≤ w := by omega
        have hpos : 1 ≤ n-j := by omega
        have hscale : 1 ≤ ((w : ℝ)+1)/(((n-j : ℕ) : ℝ)+1) := by
          apply (le_div_iff₀ (by positivity)).mpr
          have hh' : ((n-j : ℕ) : ℝ) ≤ w := by exact_mod_cast hh
          linarith
        rw [refProduct_succ h2,refProduct_succ h2,refWeight_tail h2,refWeight_tail h2,
          if_neg (by omega : ¬w < n-j),if_pos (by omega : 2 < n-j),
          show n-(j+1) = n-j-1 by omega,Nat.cast_sub hpos]
        push_cast
        rw [show ((n-j : ℕ) : ℝ)-1+1 = ((n-j : ℕ) : ℝ) by ring]
        exact growth_ratio_step (n-j) ((w : ℝ)+1) _ _ hpos
          (refProduct_ge_one hn hwn _) hscale (ih (by omega))
  simpa only [show n-(n-2)=2 by omega,Nat.cast_ofNat,show (2 : ℝ)+1=3 by norm_num] using
    hratio (n-2) hsn le_rfl

private theorem refProduct_mono {n w i j : ℕ} (hn : 4 ≤ n) (hw : w ≤ n)
    (hi : 2 ≤ i) (hij : i ≤ j) : refProduct n w i ≤ refProduct n w j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
      rw [refProduct_succ (hi.trans hij)]
      exact ih.trans (le_mul_of_one_le_right
        (zero_le_one.trans (refProduct_ge_one hn hw j))
        (le_add_of_nonneg_left (mul_nonneg (by positivity)
          (zero_le_one.trans (refProduct_ge_one hn hw j)))))

private theorem reference_at_least_six {n w : ℕ} (hn : 5 ≤ n) (hw : w ≤ n) :
    6 ≤ refProduct n w (n-2) := by
  apply le_trans _ (refProduct_mono (by omega) hw (i := 3) (by omega) (by omega))
  rw [refProduct_succ (j := 2) (by omega)]
  have hq : 3 ≤ refProduct n w 2 := by
    change 3 ≤ baseProduct n w
    rw [baseProduct_cases (by omega) hw]
    have hN : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    split_ifs <;> linarith
  have hweight : 2 ≤ refWeight n w 2 := by rw [refWeight_tail (by omega)]; split <;> omega
  have hv : (2 : ℝ) ≤ (refWeight n w 2 : ℝ) := by exact_mod_cast hweight
  unfold growth
  have hm : (2 : ℝ)*3 ≤ (refWeight n w 2 : ℝ) * refProduct n w 2 :=
    mul_le_mul hv hq (by norm_num) (by positivity)
  have hr : (3 : ℝ)*7 ≤ refProduct n w 2 * ((refWeight n w 2 : ℝ)*refProduct n w 2+1) :=
    mul_le_mul hq (by linarith) (by norm_num) (by linarith)
  linarith

theorem shifted_reference_bound {n w : ℕ} (hn : 4 ≤ n) (hw : 3 ≤ w) (hwn : w ≤ n) :
    (w : ℝ) * refProduct n w (n-2) * (refProduct n w (n-2)+1) ≤
      2*refProduct n 2 (n-2)*(refProduct n 2 (n-2)+1) := by
  by_cases hh : n=4
  · subst n
    interval_cases w <;>
      change _ * baseProduct 4 _ * (baseProduct 4 _ + 1) ≤
        2*baseProduct 4 2*(baseProduct 4 2+1) <;>
      rw [baseProduct_cases (by omega) (by omega),baseProduct_cases (by omega) (by omega)] <;>
      norm_num
  · let Q := refProduct n w (n-2)
    let q := refProduct n 2 (n-2)
    change (w : ℝ)*Q*(Q+1) ≤ 2*q*(q+1)
    have hQ : 6 ≤ Q := reference_at_least_six (by omega) hwn
    have hratio : ((w : ℝ)+1)/3 * Q ≤ q := reference_shift_ratio hn hw hwn
    have hw' : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have hc : (7*(w : ℝ))/6 ≤ 2*(((w : ℝ)+1)/3)^2 := by
      nlinarith [sq_nonneg ((w : ℝ)-3)]
    have h6 : Q+1 ≤ (7:ℝ)/6*Q := by linarith
    have hmul : (w : ℝ)*Q*(Q+1) ≤ (7*(w : ℝ))/6*Q^2 := by
      calc
        _ ≤ (w : ℝ)*Q*((7:ℝ)/6*Q) := mul_le_mul_of_nonneg_left h6 (mul_nonneg (by positivity) (by linarith))
        _ = _ := by ring
    have hsq : (((w : ℝ)+1)/3*Q)^2 ≤ q^2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) hratio 2
    have hq : 0 ≤ q := zero_le_one.trans (refProduct_ge_one hn (by omega) _)
    calc
      _ ≤ (7*(w : ℝ))/6*Q^2 := hmul
      _ ≤ (2*(((w : ℝ)+1)/3)^2)*Q^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg Q)
      _ = 2*(((w : ℝ)+1)/3*Q)^2 := by ring
      _ ≤ 2*q^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ _ := by nlinarith

theorem all_reserves_bound {n w : ℕ} (hn : 4 ≤ n) (hw : 0 < w) (hwn : w ≤ n) :
    (if w ≤ 2 then 2 else (w : ℝ)) * (refProduct n w (n-2))^2 +
        (w : ℝ) * refProduct n w (n-2) ≤
      2*refProduct n 2 (n-2)*(refProduct n 2 (n-2)+1) := by
  by_cases hw' : w ≤ 2
  · rw [if_pos hw',reference_agrees hn (by omega) le_rfl (by omega)]
    have hwR : (w : ℝ) ≤ 2 := by exact_mod_cast hw'
    have hq : 0 ≤ refProduct n 2 (n-2) := zero_le_one.trans (refProduct_ge_one hn (by omega) _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hwR) hq]
  · rw [if_neg hw']
    have h := shifted_reference_bound hn (by omega : 3 ≤ w) hwn
    convert h using 1; ring

end A398550

namespace A398550

open scoped BigOperators

/-- Convert exact rational sums to the real ordered-field interface for the inequalities. -/
theorem admissible_sum_real {n : ℕ} (x : Fin n → ℕ)
    (h : (∑ i, ((i.val+1 : ℕ) : ℚ)/(x i : ℚ)) = (n : ℚ)) :
    (∑ i, ((i.val+1 : ℕ) : ℝ)/(x i : ℝ)) = (n : ℝ) := by
  have hc := congrArg (fun q : ℚ => (q : ℝ)) h
  simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_natCast] using hc

theorem admissible_sum_rat {n : ℕ} (x : Fin n → ℕ)
    (h : (∑ i, ((i.val+1 : ℕ) : ℝ)/(x i : ℝ)) = (n : ℝ)) :
    (∑ i, ((i.val+1 : ℕ) : ℚ)/(x i : ℚ)) = (n : ℚ) := by
  exact Rat.cast_injective (α := ℝ) (by
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_natCast] using h)

theorem upper_bound {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ℕ) (hpos : ∀ i, 0 < x i)
    (hfull : (∑ i, ((i.val+1 : ℕ) : ℝ)/(x i : ℝ)) = (n : ℝ)) (r : Fin n) :
    (x r : ℝ) ≤ 2*refProduct n 2 (n-2)*(refProduct n 2 (n-2)+1) := by
  classical
  let rows := (Finset.univ : Finset (Fin n)).erase r
  have hr : rows.card = n-1 := by simp [rows,Finset.card_erase_of_mem]
  let e0 : Fin (n-1) ≃ rows := (Finset.equivFinOfCardEq hr).symm
  let f : Fin n → ℝ := fun i => ((i.val+1 : ℕ) : ℝ)/(x i : ℝ)
  let dualScore : Fin (n-1) → ℝᵒᵈ := fun i => f (e0 i).val
  let e : Fin (n-1) ≃ rows := (Tuple.sort dualScore).trans e0
  let w := r.val+1
  let v : ℕ → ℕ := fun i => if hi : i < n-1 then (e ⟨i,hi⟩).val.val+1 else 1
  let d : ℕ → ℕ := fun i => if hi : i < n-1 then x (e ⟨i,hi⟩).val else 1
  have hw : 0 < w := by unfold w; omega
  have hwn : w ≤ n := by unfold w; have := r.isLt; omega
  have hne (i : Fin (n-1)) : (e i).val ≠ r := (Finset.mem_erase.mp (e i).property).1
  have hv (i : ℕ) (hi : i<n-1) : 0 < v i ∧ v i ≤ n ∧ v i ≠ w := by
    simp only [v,dif_pos hi,w]
    have hlt := (e ⟨i,hi⟩).val.isLt
    exact ⟨by omega,by omega, fun h => hne ⟨i,hi⟩ (Fin.ext (by omega))⟩
  have hvinj : Set.InjOn v ↑(Finset.range (n-1)) := by
    intro i hi j hj h
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    simp only [v,dif_pos hi',dif_pos hj'] at h
    exact congrArg Fin.val (e.injective (Subtype.ext (Fin.ext (Nat.succ.inj h))))
  have himage : (Finset.range (n-1)).image v = (Finset.Icc 1 n).erase w := by
    ext a
    simp only [Finset.mem_image,Finset.mem_range,Finset.mem_erase,Finset.mem_Icc]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h := hv i hi
      exact ⟨h.2.2,by omega,h.2.1⟩
    · rintro ⟨haW,ha1,han⟩
      let j : Fin n := ⟨a-1,by omega⟩
      have hj : j ∈ rows := Finset.mem_erase.mpr ⟨fun h => by
        have hv := congrArg Fin.val h
        change a-1 = r.val at hv
        exact haW (by unfold w; omega),Finset.mem_univ _⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      refine ⟨i.val,i.isLt,?_⟩
      rw [show v i.val = (e i).val.val+1 by simp [v,i.isLt],hi]
      change a-1+1=a
      omega
  have hd (i : ℕ) (hi : i<n-1) : 0 < d i := by simp only [d,dif_pos hi]; exact hpos _
  have hscore (i : Fin (n-1)) : fraction v d i.val = f (e i).val := by
    simp [fraction,v,d,f,i.isLt]
  have hsort (i : ℕ) (hi : i+1<n-1) : fraction v d (i+1) ≤ fraction v d i := by
    let i0 : Fin (n-1) := ⟨i,by omega⟩
    let i1 : Fin (n-1) := ⟨i+1,hi⟩
    change fraction v d i1.val ≤ fraction v d i0.val
    rw [hscore,hscore]
    exact Tuple.monotone_sort dualScore (show i0 ≤ i1 by exact Nat.le_succ i)
  have hsum : prefixSum (fraction v d) (n-1) + (w : ℝ)/(x r : ℝ) = (n : ℝ) := by
    have hsum' : prefixSum (fraction v d) (n-1) = ∑ i ∈ rows, f i := by
      unfold prefixSum
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [hscore]
      rw [e.sum_comp (fun i : rows => f i.val)]
      exact Finset.sum_attach _ _
    rw [hsum']
    change (∑ i ∈ rows, f i)+f r=(n : ℝ)
    unfold rows
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ r)]
    exact hfull
  exact (reserve_bound hn hw hwn (hpos r) v d hv hvinj himage hd hsort hsum).trans
    (all_reserves_bound hn hw hwn)

end A398550

namespace A398550

noncomputable section

open scoped BigOperators
open OMA.S_oeis_a398550

def canonicalProduct (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => n+1
  | j+3 => canonicalProduct n (j+2) *
      (refWeight n 2 (j+2) * canonicalProduct n (j+2) + 1)

def canonicalDenominator (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n+1
  | j+2 => refWeight n 2 (j+2) * canonicalProduct n (j+2) + 1

def attainingWeight (n i : ℕ) : ℕ := if i < n-1 then refWeight n 2 i else 2

def attainingDenominator (n i : ℕ) : ℕ :=
  if i < n-1 then canonicalDenominator n i else 2*canonicalProduct n (n-1)

theorem canonical_step (n : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    canonicalProduct n (j+1) = canonicalProduct n j *
      (refWeight n 2 j * canonicalProduct n j+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

theorem canonical_product_cast {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    (canonicalProduct n j : ℝ) = refProduct n 2 j := by
  induction j with
  | zero => norm_num [canonicalProduct,refProduct]
  | succ j ih =>
      by_cases hj : 2 ≤ j
      · rw [canonical_step n hj,refProduct_succ hj]
        push_cast
        rw [ih]
        rfl
      · rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
        · norm_num [canonicalProduct,refProduct]
        · change ((n+1 : ℕ) : ℝ) = baseProduct n 2
          rw [baseProduct_cases hn (by omega)]
          simp [show 2≠n by omega,show 2≠n-1 by omega]

theorem canonical_denominator_cast {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    (canonicalDenominator n j : ℝ) = refDenominator n 2 j := by
  cases j with
  | zero => norm_num [canonicalDenominator,refDenominator]
  | succ j =>
      cases j with
      | zero =>
          change ((n+1 : ℕ) : ℝ) = baseProduct n 2
          rw [baseProduct_cases hn (by omega)]
          simp [show 2≠n by omega,show 2≠n-1 by omega]
      | succ j =>
          change ((refWeight n 2 (j+2)*canonicalProduct n (j+2)+1 : ℕ) : ℝ) =
            (refWeight n 2 (j+2) : ℝ)*refProduct n 2 (j+2)+1
          push_cast
          rw [canonical_product_cast hn]

private theorem canonical_product_pos {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    0 < canonicalProduct n j := by
  have h : (0 : ℝ) < (canonicalProduct n j : ℝ) := by
    rw [canonical_product_cast hn]
    exact zero_lt_one.trans_le (refProduct_ge_one hn (by omega) j)
  exact_mod_cast h

private theorem denominator_le_product {n : ℕ} (hn : 4 ≤ n) (i : ℕ) :
    canonicalDenominator n i ≤ canonicalProduct n (i+1) := by
  by_cases h : 2 ≤ i
  · have hd : canonicalDenominator n i = refWeight n 2 i*canonicalProduct n i+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
      rfl
    rw [canonical_step n h,← hd]
    exact Nat.le_mul_of_pos_left _ (canonical_product_pos hn _)
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

theorem attaining_denom_pos {n : ℕ} (hn : 4 ≤ n) (i : ℕ) : 0 < attainingDenominator n i := by
  unfold attainingDenominator
  split
  · have h : (0 : ℝ) < (canonicalDenominator n i : ℝ) := by
      rw [canonical_denominator_cast hn]
      exact refDenominator_pos hn (by omega) i
    exact_mod_cast h
  · exact Nat.mul_pos (by omega) (canonical_product_pos hn _)

private theorem attaining_denom_step {n : ℕ} (hn : 4 ≤ n) {i : ℕ} (hi : i+1 < n) :
    attainingDenominator n i < attainingDenominator n (i+1) := by
  rw [attainingDenominator,if_pos (by omega : i<n-1)]
  by_cases h : i+1<n-1
  · rw [attainingDenominator,if_pos h]
    by_cases hi0 : i=0
    · subst i
      change 1 < n+1
      omega
    · have hD : canonicalDenominator n (i+1) =
          refWeight n 2 (i+1)*canonicalProduct n (i+1)+1 := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i+1 by omega)
        rw [hk]
        rfl
      rw [hD]
      have ht := (refWeight_mem (w := 2) hn h).1
      exact lt_of_le_of_lt (denominator_le_product hn i)
        (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ ht))
  · have hi' : i+1=n-1 := by omega
    rw [attainingDenominator,if_neg h]
    have hc := denominator_le_product hn i
    rw [hi'] at hc
    have hp := canonical_product_pos hn (n-1)
    omega

theorem attaining_denom_injective {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (fun i : Fin n => attainingDenominator n i.val) := by
  apply StrictMono.injective
  intro i j hij
  change attainingDenominator n i.val < attainingDenominator n j.val
  have hg (a b : ℕ) (hab : a+1 ≤ b) (hb : b<n) :
      attainingDenominator n a < attainingDenominator n b := by
    induction b, hab using Nat.le_induction with
    | base => exact attaining_denom_step hn hb
    | succ b _ ih => exact (ih (by omega)).trans (attaining_denom_step hn hb)
  exact hg _ _ (Nat.succ_le_of_lt hij) j.isLt

theorem attaining_weight_range {n : ℕ} (hn : 4 ≤ n) {i : ℕ} (_hi : i<n) :
    0 < attainingWeight n i ∧ attainingWeight n i ≤ n := by
  unfold attainingWeight
  split
  · exact ⟨(refWeight_mem hn ‹_›).1,(refWeight_mem hn ‹_›).2.1⟩
  · omega

theorem attaining_weight_injective {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (fun i : Fin n => attainingWeight n i.val) := by
  intro i j he
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi' : i.val<n-1 <;> by_cases hj' : j.val<n-1 <;>
    simp [attainingWeight,hi',hj'] at he
  · exact Fin.ext (reference_injOn (by omega : 2≤n-1) le_rfl
      (Finset.mem_range.mpr hi') (Finset.mem_range.mpr hj') he)
  · exact ((refWeight_mem hn hi').2.2 he).elim
  · exact ((refWeight_mem hn hj').2.2 he.symm).elim
  · exact Fin.ext (by omega)

private theorem canonical_fold (n k : ℕ) :
    canonicalProduct n (k+2) =
      ((List.range k).map (fun i => refWeight n 2 (i+2))).foldl
        (fun q w => q*(w*q+1)) (n+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show k+1+2=k+2+1 by omega,canonical_step n (by omega),List.range_succ,
        List.map_append,List.foldl_append]
      simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
      rw [ih]

private theorem canonical_tail {n : ℕ} (hn : 4 ≤ n) :
    (List.range (n-3)).map (fun i => refWeight n 2 (i+2)) =
      ((List.range (n-4)).reverse.map (fun i => i+3)) ++ [1] := by
  have he : n-3=n-4+1 := by omega
  rw [he,List.range_succ,List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi hj
      have hpos : i<n-4 := by simpa using hi
      simp only [List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range]
      rw [refWeight_tail (by omega),if_pos (by omega : 2 < n-(i+2))]
      omega
  · simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
    rw [refWeight_tail (by omega)]
    split <;> omega

theorem attaining_last {n : ℕ} (hn : 4 ≤ n) :
    attainingDenominator n (n-1) = greedyMaximum n := by
  rw [attainingDenominator,if_neg (not_lt_of_ge le_rfl)]
  unfold greedyMaximum
  rw [show n-1=n-3+2 by omega,canonical_fold,canonical_tail hn]

theorem greedy_cast {n : ℕ} (hn : 4 ≤ n) :
    (greedyMaximum n : ℝ) = 2*refProduct n 2 (n-2)*(refProduct n 2 (n-2)+1) := by
  rw [← attaining_last hn,attainingDenominator,if_neg (not_lt_of_ge le_rfl)]
  push_cast
  rw [canonical_product_cast hn,show n-1=n-2+1 by omega,refProduct_succ (by omega)]
  have hlast : refWeight n 2 (n-2)=1 := by rw [refWeight_tail (by omega)]; split <;> omega
  rw [hlast]
  unfold growth
  push_cast
  ring

private theorem attaining_real_sum {n : ℕ} (hn : 4 ≤ n) :
    (∑ i : Fin n, (attainingWeight n i.val : ℝ)/(attainingDenominator n i.val : ℝ)) =
      (n : ℝ) := by
  let f : ℕ → ℝ := fun i => (attainingWeight n i : ℝ)/(attainingDenominator n i : ℝ)
  change (∑ i : Fin n, f i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  change prefixSum f n = _
  conv_lhs => rw [show n=n-1+1 by omega,prefixSum_succ]
  have hprefix : prefixSum f (n-1) = prefixSum (refFraction n 2) (n-1) := by
    unfold prefixSum
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [f,attainingWeight,attainingDenominator,if_pos hi',canonical_denominator_cast hn,
      refFraction]
  rw [hprefix]
  have hgap := ref_gap (w := 2) hn (by omega) (show 2 ≤ n-1 by omega)
  have hlast : f (n-1) = 1 / refProduct n 2 (n-1) := by
    simp only [f,attainingWeight,attainingDenominator,lt_irrefl,if_false,Nat.cast_mul,
      Nat.cast_ofNat,canonical_product_cast hn]
    have hQ : 0 < refProduct n 2 (n-1) := zero_lt_one.trans_le (refProduct_ge_one hn (by omega) _)
    field_simp [hQ.ne']
  linarith

theorem greedy_attained {n : ℕ} (hn : 4 ≤ n) :
    ∃ x : Fin n → ℕ, Admissible x ∧ ∃ i, x i = greedyMaximum n := by
  let index : Fin n → Fin n := fun i => ⟨attainingWeight n i.val-1,
    by have := attaining_weight_range hn i.isLt; omega⟩
  have hindex (i : Fin n) : (index i).val+1 = attainingWeight n i.val := by
    have := (attaining_weight_range hn i.isLt).1
    change attainingWeight n i.val-1+1=attainingWeight n i.val
    omega
  have hi : Function.Injective index := by
    intro i j h
    have hv : (index i).val+1=(index j).val+1 := congrArg (fun k : Fin n => k.val+1) h
    rw [hindex,hindex] at hv
    exact attaining_weight_injective hn hv
  let e : Fin n ≃ Fin n := Equiv.ofBijective index hi.bijective_of_finite
  let d : Fin n → ℕ := fun i => attainingDenominator n i.val
  let x := d ∘ e.symm
  refine ⟨x,⟨(attaining_denom_injective hn).comp e.symm.injective,fun i => attaining_denom_pos hn _,?_⟩,?_⟩
  · apply admissible_sum_rat
    let f : Fin n → ℝ := fun i => ((i.val+1 : ℕ) : ℝ)/(x i : ℝ)
    change (∑ i, f i) = _
    rw [← e.sum_comp f]
    have hterm (i : Fin n) :
        f (e i) = (attainingWeight n i.val : ℝ)/(attainingDenominator n i.val : ℝ) := by
      change ((((index i).val+1 : ℕ) : ℝ)/(d (e.symm (e i)) : ℝ)) = _
      rw [e.symm_apply_apply,hindex]
    simp_rw [hterm]
    exact attaining_real_sum hn
  · let last : Fin n := ⟨n-1,by omega⟩
    refine ⟨e last,?_⟩
    change d (e.symm (e last)) = greedyMaximum n
    rw [e.symm_apply_apply]
    exact attaining_last hn

end

end A398550

theorem OMA.solution : type_of% @OMA.S_oeis_a398550.main := by
  intro n hn
  constructor
  · exact A398550.greedy_attained hn
  · rintro m ⟨x,hx,i,rfl⟩
    have h := A398550.upper_bound hn x hx.2.1 (A398550.admissible_sum_real x hx.2.2) i
    rw [← A398550.greedy_cast hn] at h
    exact_mod_cast h
