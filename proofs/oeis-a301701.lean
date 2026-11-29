import OMAStatements.S_oeis_a301701
import Mathlib

-- Credit: @jsnider3

namespace OMAproof
open OMA.S_oeis_a301701 Finset PowerSeries Filter

def F : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | m+1, k => F m k - if m+1 ≤ k then F m (k-(m+1)) else 0

def E (k : ℕ) := F k k
def S (k : ℕ) : ℤ := ∑ j ∈ range k, E j
def W : ℕ → ℤ
  | 0 => 0
  | t+1 => W t + S (2*t+1)

lemma stepF (m k : ℕ) : F (m+1) k = F m k - if m+1 ≤ k then F m (k-(m+1)) else 0 := by
  rfl

lemma as_series (m k : ℕ) : F m k = coeff k (∏ i ∈ range m, (1 - X^(i+1) : PowerSeries ℤ)) := by
  induction m generalizing k with
  | zero => simp [F,coeff_one]
  | succ m ih => simp [stepF,ih,prod_range_succ,mul_sub,coeff_mul_X_pow']

lemma stable (k m : ℕ) (h : k ≤ m) : F m k = F k k := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih => simpa [stepF,show ¬ m+1 ≤ k by omega] using ih

lemma topF (m k : ℕ) (h : k ≤ m) : F m k = E k := by
  exact stable k m h

lemma euler (k : ℕ) : E k = coeff k (pentagonalSeries ℤ) := by
  have he := tendsto_finset_range.eventually (coeff_prod_one_sub_X_pow_eventually_eq ℤ k)
  obtain ⟨t,ht,hh⟩ := (he.and (eventually_ge_atTop k)).exists
  exact (stable k t hh).symm.trans ((as_series t k).trans ht)

lemma firstF (m k : ℕ) (h : k ≤ 2*m+1) : F m k = E k + S (k-m) := by
  generalize hd : k-m = d
  induction d generalizing m with
  | zero => simpa [S] using topF m k (by omega)
  | succ d ih =>
    have hle : m+1 ≤ k := by omega
    have h1 := ih (m+1) (by omega) (by omega)
    have h2 := stepF m k
    rw [if_pos hle,topF m (k-(m+1)) (by omega)] at h2
    rw [show k-(m+1) = d by omega] at h2
    simp only [S,sum_range_succ] at *
    omega

lemma twiceF (t m : ℕ) (h : 2*t ≤ m) :
    F m (2*m+2*t) = E (2*m+2*t) + S (m+2*t) + W t := by
  induction t generalizing m with
  | zero => simpa [W,show 2*m-m=m by omega] using firstF m (2*m) (by omega)
  | succ t ih =>
    let k := 2*m+2*(t+1)
    have h1 := ih (m+1) (by omega)
    have e : 2*(m+1)+2*t = k := by dsimp [k]; omega
    rw [e] at h1
    have h2 := stepF m k
    rw [if_pos (show m+1 ≤ k by dsimp [k]; omega)] at h2
    have e' : k-(m+1) = m+2*t+1 := by dsimp [k]; omega
    rw [e',firstF m (m+2*t+1) (by omega),show m+2*t+1-m=2*t+1 by omega] at h2
    change F m k = E k + S (m+2*(t+1)) + _
    rw [show m+2*(t+1)=(m+2*t+1)+1 by omega]
    have hs : S ((m+2*t+1)+1) = S (m+2*t+1) + E (m+2*t+1) := sum_range_succ ..
    rw [hs,W]
    rw [show m+1+2*t=m+2*t+1 by omega] at h1
    omega

lemma poly_cast (m : ℕ) : ((P m : Polynomial ℤ) : PowerSeries ℤ) = (-1)^m * (∏ i ∈ range m, (1-X^(i+1) : PowerSeries ℤ)) := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [show P (m+1) = P m * (Polynomial.X^(m+1)-1) from prod_Icc_succ_top (by omega) _]
    rw [Polynomial.coe_mul,ih]
    simp [prod_range_succ,pow_succ,Polynomial.coe_sub,Polynomial.coe_pow]
    ring

lemma poly_coeff (m k : ℕ) : (P m).coeff k = (-1)^m * F m k := by
  rw [← Polynomial.coeff_coe,poly_cast]
  rw [show ((-1 : PowerSeries ℤ)^m) = C ((-1:ℤ)^m) by simp,coeff_C_mul,as_series]

def A (j : ℕ) := pentagonal (j : ℤ)
def B (j : ℕ) := pentagonal (-(j : ℤ))

lemma gapA (j : ℕ) : B j = A j + j := by
  have h := two_mul_natCast_pentagonal (j : ℤ)
  have h' := two_mul_natCast_pentagonal_neg (j : ℤ)
  unfold A B
  zify
  nlinarith only [h,h']

lemma gapB (j : ℕ) : A (j+1) = B j + (2*j+1) := by
  have h := two_mul_natCast_pentagonal ((j:ℤ)+1)
  have h' := two_mul_natCast_pentagonal_neg (j : ℤ)
  unfold A B
  push_cast
  zify
  nlinarith only [h,h']

lemma monoA : StrictMono A := strictMono_nat_of_lt_succ (fun n => by
  have := gapA n; have := gapB n; omega)
lemma monoB : StrictMono B := strictMono_nat_of_lt_succ (fun n => by
  have := gapA (n+1); have := gapB n; omega)

lemma E_zero (n : ℕ) (h : ∀ j, n ≠ A j ∧ n ≠ B j) : E n = 0 := by
  rw [euler]
  apply coeff_pentagonalSeries_eq_zero
  rintro ⟨(j | j),rfl⟩
  · exact (h j).1 rfl
  · exact (h (j+1)).2 (by simp [B,Int.negSucc_eq])

lemma E_gapA {n j : ℕ} (lo : A j < n) (hi : n < B j) : E n = 0 := by
  apply E_zero
  intro i
  rcases lt_trichotomy i j with h | rfl | h
  · have hb := monoB.monotone (show i ≤ j by omega)
    have ha := monoA.monotone (show i ≤ j by omega)
    have hh := monoA.monotone (show i+1 ≤ j by omega)
    have := gapB i
    omega
  · omega
  · have ha := monoA.monotone (show j+1 ≤ i by omega)
    have := gapB j
    have := gapA i
    omega

lemma E_gapB {n j : ℕ} (lo : B j < n) (hi : n < A (j+1)) : E n = 0 := by
  apply E_zero
  intro i
  by_cases hh : i ≤ j
  · have := monoB.monotone hh; have := gapA i; omega
  · have := monoA.monotone (show j+1 ≤ i by omega); have := gapA i; omega

lemma E_A (j : ℕ) : E (A j) = (-1)^j := by simp [euler,A]
lemma E_B (j : ℕ) : E (B j) = (-1)^j := by simp [euler,B]

lemma S_step (k : ℕ) : S (k+1) = S k + E k := sum_range_succ ..
lemma S_flat {a b : ℕ} (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → E i = 0) :
    S b = S a := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => rw [S_step,h b hb (by omega),add_zero,ih (by intros; apply h <;> omega)]

lemma S_after (j : ℕ) : S (B j+1) = (-1)^j := by
  induction j with
  | zero => change S (0+1) = 1; rw [S_step,show E 0 = 1 from E_A 0]; simp [S]
  | succ j ih =>
    have g1 := gapB j
    have g2 := gapA (j+1)
    have e1 := S_flat (a := B j+1) (b := A (j+1)) (by omega)
      (fun i hi hj => E_gapB (by omega) hj)
    have e2 := S_flat (a := A (j+1)+1) (b := B (j+1)) (by omega)
      (fun i hi hj => E_gapA (by omega) hj)
    rw [S_step,E_B,e2,S_step,E_A,e1,ih,pow_succ]
    ring

lemma S_gapA {n j : ℕ} (lo : A j < n) (hi : n ≤ B j) : S n = 0 := by
  have g := gapA j
  obtain ⟨j,rfl⟩ : ∃ t, j=t+1 := ⟨j-1,by omega⟩
  have g1 := gapB j
  rw [S_flat (a := A (j+1)+1) (by omega) (fun i hi hj => E_gapA (j := j+1) (by omega) (by omega)),
    S_step,E_A,S_flat (a := B j+1) (by omega) (fun i hi hj => E_gapB (by omega) hj),
    S_after,pow_succ]
  ring

lemma S_gapB {n j : ℕ} (lo : B j < n) (hi : n ≤ A (j+1)) : S n = (-1)^j := by
  rw [S_flat (a := B j+1) (by omega) (fun i hi hj => E_gapB (j := j) (by omega) (by omega)), S_after]

lemma S_bound (n : ℕ) : |S n| ≤ 1 := by
  classical
  have hlarge : ∃ j, n ≤ B j := ⟨n,(monoB.id_le n)⟩
  let j := Nat.find hlarge
  have hj : n ≤ B j := Nat.find_spec hlarge
  by_cases h : A j < n
  · rw [S_gapA h hj]; norm_num
  by_cases hz : j=0
  · have he : B j = 0 := by rw [hz]; rfl
    have hn : n=0 := by omega
    simp [hn,S]
  have hl : B (j-1) < n := by
    have := Nat.find_min hlarge (show j-1 < j by omega)
    omega
  rw [S_gapB hl (show n ≤ A ((j-1)+1) by rw [Nat.sub_add_cancel (by omega)]; omega)]
  simp

lemma runW (j d : ℕ) (hj : Even j) (hd : d ≤ j) :
    W ((B j+1)/2 + d) = W ((B j+1)/2) + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,W,ih (by omega)]
    have h := gapB j
    rw [S_gapB (j := j) (by omega) (by omega),hj.neg_one_pow]
    push_cast
    ring

lemma reach (u : ℕ) : ∃ t, (W t).natAbs = u := by
  classical
  let j := 2*(2*u+1)
  have he : Even j := ⟨2*u+1,by dsimp [j]; omega⟩
  have h := runW j j he le_rfl
  have hx : ∃ t, u ≤ (W t).natAbs := by
    by_contra! hn
    have ha := hn ((B j+1)/2+j)
    have hb := hn ((B j+1)/2)
    dsimp [j] at h ha hb
    omega
  let t := Nat.find hx
  have ht : u ≤ (W t).natAbs := Nat.find_spec hx
  refine ⟨t,?_⟩
  by_cases hh : t=0
  · rw [hh] at ht ⊢; simpa [W] using Nat.le_antisymm (Nat.zero_le u) ht
  obtain ⟨k,hk⟩ : ∃ k, t=k+1 := ⟨t-1,by omega⟩
  have hl := Nat.find_min hx (show k<t by omega)
  have hb := abs_le.mp (S_bound (2*k+1))
  rw [hk,W] at ht ⊢
  omega

lemma zero_choice (k : ℕ) (hk : 100 ≤ k) : E k = 0 ∨ E (k+4) = 0 := by
  classical
  by_cases h : ∀ i, k ≠ A i ∧ k ≠ B i
  · exact Or.inl (E_zero _ h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hbig : 5 ≤ i := by
    by_contra! hh
    have ha := monoA.monotone (show i≤4 by omega)
    have hb := monoB.monotone (show i≤4 by omega)
    have aa : A 4 = 22 := by decide
    have bb : B 4 = 26 := by decide
    by_cases he : k = A i <;> simp_all <;> omega
  apply Or.inr
  by_cases he : k=A i
  · exact E_gapA (j := i) (by omega) (by have := gapA i; omega)
  · have hb : k = B i := by tauto
    exact E_gapB (j := i) (by omega) (by have := gapB i; omega)

lemma realize (t b : ℕ) (hb : b ≤ 1) :
    ∃ m, 1 ≤ m ∧ IsCoeffOf ((-1:ℤ)^b * W t) m := by
  let j := 2*t+110
  let m := 2*((A j)/2+1)+b
  have ha : j ≤ A j := monoA.id_le j
  have hg := gapA j
  have hm : A j < m := by dsimp [m]; omega
  have hm' : m ≤ A j+3 := by dsimp [m]; omega
  have hj : j = 2*t+110 := rfl
  have finish (v : ℕ) (hv : v=m ∨ v=m+2) (hzero : E (2*v+2*t)=0) :
      1 ≤ v ∧ IsCoeffOf ((-1:ℤ)^b * W t) v := by
    have hge : 2*t ≤ v := by omega
    have he : (-1:ℤ)^v = (-1:ℤ)^b := by
      have hbase : (-1:ℤ)^m = (-1:ℤ)^b := by simp [m,pow_add,pow_mul]
      rcases hv with rfl | rfl <;> simp [hbase,pow_add]
    refine ⟨by omega,2*v+2*t,?_,?_⟩
    · apply (Nat.le_div_iff_mul_le (by decide)).mpr
      have hh : 6 ≤ v+1 := by omega
      nlinarith only [Nat.mul_le_mul_left v hh,hge]
    · rw [poly_coeff,he,twiceF t v hge,hzero,S_gapA (j := j) (by omega) (by omega)]
      ring
  rcases zero_choice (2*m+2*t) (by omega) with h | h
  · exact ⟨m,finish m (Or.inl rfl) h⟩
  · exact ⟨m+2,finish (m+2) (Or.inr rfl) (by rwa [show 2*(m+2)+2*t=2*m+2*t+4 by omega])⟩

end OMAproof

open OMAproof in
theorem OMA.solution : type_of% @OMA.S_oeis_a301701.main := by
  intro z
  obtain ⟨t,ht⟩ := reach z.natAbs
  by_cases h : z=W t
  · simpa [h] using realize t 0 (by decide)
  · have he : z = -W t := by omega
    simpa [he] using realize t 1 (by decide)
