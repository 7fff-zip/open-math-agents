import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1

/-!
# Consecutive forced prime factors in the exponent-eleven, 37-present branch

The exponent-eleven census is by @kaleidoKurt, commit
d2b15779c116fcfd970663586039ca67860f14ee. This proof verifies the
specific arithmetic continuation from the registered 31,61 branch.
The finite catalogs are suggestions and are checked in the Lean kernel.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private lemma mCheck_all : (List.range 62).all mCheck = true := by decide
private lemma mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private lemma mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private lemma mValues_nodup : mValues.Nodup := by decide
private lemma mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private lemma mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private lemma aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private lemma aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private lemma bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private lemma bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private lemma val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private lemma val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private lemma fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private lemma mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private lemma mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private lemma five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private lemma four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private lemma ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private lemma initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private lemma aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private lemma aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private lemma bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private lemma bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private lemma child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private lemma rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1

end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private lemma ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private lemma first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private lemma supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private lemma smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private lemma smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private lemma inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private lemma fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private lemma tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private lemma smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private lemma slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private lemma cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private lemma smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private lemma cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private lemma old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private lemma true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private lemma parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private lemma open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private lemma shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private lemma erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 262≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; positivity : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head

theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private lemma encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private lemma encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private lemma encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private lemma initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
    (r : State a z b opens.toFinset S) (den : denominator b opens.toFinset = D)
    (nd : opens.Nodup) (small : b≤5) (exc : Disjoint (excluded present).toFinset S) :
    Realizes present a ⟨opens,encode (partition S),D,z,4⟩ S := by
  have costSmall := r.total.le.trans small
  have sum : (encode (partition S)).sum=b :=
    (encode_sum _).trans ((partition_value _ (bounded_cost costSmall)).trans r.total)
  refine ⟨?_,?_,nd,encode_positive _,encode_counts costSmall,?_,?_,exc,(show (2:ℕ)≤4 by decide)⟩
  · simpa only [sum] using r
  · simpa only [sum] using den.symm
  · simpa only [sum] using small
  · intro p hp
    exact (by decide : 4≤5).trans (r.future p hp).2

theorem present_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    let parts := encode (partition (T.erase 37))
    parts∈jobs true ∧ Realizes true a (start true parts) (T.erase 37) := by
  obtain ⟨s,mem⟩ := present_state h bal no257 budget h37
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([37]:List ℕ).toFinset=({37}:Finset ℕ) := by decide
  apply initialNode (opens:=[37]) (b:=5)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded true).toFinset=fixedPresent by decide] using present_exclusions h

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

end OMA.ElevenReplaySound

namespace OMA.SixtyOne
open ElevenCensusReplay

def splitPrimes (present : Bool) (s : Node) : Option (List ℕ) :=
  let N := 2^s.twos
  let D := s.denominator
  if 2*D≤N then some [] else
  if threshold*(2*D-N)≤N then none else
  let hi := ceiling s
  let lo := floor s
  if hi+1 ≥ 2^128 then none else
  if hi<lo then some [] else
  let ps := choices present s lo hi
  match ps with
  | [] => some []
  | first::_ =>
    let v := cap ps s first hi
    if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then some [] else some ps

theorem run_split (present : Bool) (fuel : ℕ) (s : Node) :
    run present (fuel+1) s =
      match splitPrimes present s with
      | none => false
      | some ps => ps.all (fun p => run present fuel (after s p)) := by
  cases h : choices present s (floor s) (ceiling s) with
  | nil =>
    simp only [run,splitPrimes,h]
    split_ifs <;> rfl
  | cons c cs =>
    simp only [run,splitPrimes,h]
    split_ifs <;> rfl

theorem join_verified {present : Bool} {fuel : ℕ} {s : Node} {ps : List ℕ}
    (cut : splitPrimes present s=some ps)
    (children : ∀ p∈ps, run present fuel (after s p)=true) :
    run present (fuel+1) s=true := by
  rw [run_split,cut]
  exact List.all_eq_true.mpr children

end OMA.SixtyOne

namespace OMA.SixtyOne
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

def along (parts ps : List ℕ) : Node := ps.foldl after (start true parts)

def safeWindow (s : Node) : Prop := 2^s.twos < 2*s.denominator ∧
  2^s.twos < threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1 < 2^128

instance (s : Node) : Decidable (safeWindow s) := by unfold safeWindow; infer_instance

def Begins (S : Finset ℕ) : List ℕ → Prop
  | [] => True
  | p::ps => p∈S ∧ (∀ q∈S,p≤q) ∧ Begins (S.erase p) ps

theorem next_kept {a : ℕ} {s : Node} {S : Finset ℕ} (r : Realizes true a s S) (ha : 262≤a)
    {ps good : List ℕ} (window : safeWindow s)
    (tab : choices true s (floor s) (ceiling s)=ps)
    (rest : ∀ q∈ps, q∈good ∨ ∃ fuel, run true fuel (after s q)=true) :
    ∃ p∈good, p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after s p) (S.erase p) := by
  obtain ⟨upper,gap,lim⟩:=window
  obtain ⟨p,choice,hp,least,short⟩:=next_live r ha upper gap lim
  have child:=after_realizes r hp least short
  rcases rest p (tab ▸ choice) with hk|⟨fuel,dead⟩
  · exact ⟨p,hk,hp,least,child⟩
  · exact (ElevenReplayCap.closed_of_replay ha fuel _ _ dead child).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_5_at_31_61 : run true 2 (along [5] [31,61])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_4_1_at_31_61 : run true 3 (along [4,1] [31,61])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_3995647 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,524287,3995647])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_9492991 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,524287,9492991])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_14022991 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,524287,14022991])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_16777183 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,524287,16777183])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_28049407 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,524287,28049407])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,524287])=true := by
  apply join_verified (ps:=[3995647,9492991,14022991,16777183,28049407]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_3995647
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_9492991
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_14022991
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_16777183
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287_28049407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_2373247 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,579583,2373247])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_3995647 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,579583,3995647])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_4636663 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,579583,4636663])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_9492991 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,579583,9492991])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_14022991 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,579583,14022991])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_28049407 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,579583,28049407])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,579583])=true := by
  apply join_verified (ps:=[2373247,3995647,4636663,9492991,14022991,28049407]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_2373247
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_3995647
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_4636663
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_9492991
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_14022991
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583_28049407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_1048447 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,1048447])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_2373247 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,2373247])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_3995647 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541,3995647])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,8191,18541])=true := by
  apply join_verified (ps:=[524287,579583,1048447,2373247,3995647]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_524287
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_579583
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_1048447
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_2373247
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541_3995647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503_219133 : run true 6 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071,149503,219133])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503_249727 : run true 6 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071,149503,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503_262111 : run true 6 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071,149503,262111])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503_524287 : run true 6 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071,149503,524287])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071,149503])=true := by
  apply join_verified (ps:=[219133,249727,262111,524287]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503_219133
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503_262111
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503_524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_219133 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071,219133])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_249727 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_262111 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071,262111])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_524287 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071,524287])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,131071])=true := by
  apply join_verified (ps:=[149503,219133,249727,262111,524287]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_149503
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_219133
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_262111
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071_524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_149503 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,149503])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_219133 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,219133])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_249727 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_262111 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567,262111])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,109567])=true := by
  apply join_verified (ps:=[131071,149503,219133,249727,262111]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_131071
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_149503
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_219133
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567_262111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_131071 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,131071])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_149503 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,149503])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_249727 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_262111 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881,262111])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,8191,71881])=true := by
  apply join_verified (ps:=[109567,131071,149503,249727,262111]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_109567
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_131071
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_149503
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881_262111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_219133 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567,131071,219133])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_249727 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567,131071,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_262111 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567,131071,262111])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_524287 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567,131071,524287])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_579583 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567,131071,579583])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567,131071])=true := by
  apply join_verified (ps:=[219133,249727,262111,524287,579583]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_219133
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_262111
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_524287
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071_579583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_219133 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567,219133])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_249727 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_262111 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567,262111])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,109567])=true := by
  apply join_verified (ps:=[131071,219133,249727,262111]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_131071
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_219133
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567_262111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_121123 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,121123])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_131071 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,131071])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_249727 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_262111 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167,262111])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,8191,74167])=true := by
  apply join_verified (ps:=[109567,121123,131071,249727,262111]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_109567
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_121123
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_131071
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167_262111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503_219133 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,131071,149503,219133])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503_249727 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,131071,149503,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503_262111 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,131071,149503,262111])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503_524287 : run true 7 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,131071,149503,524287])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,131071,149503])=true := by
  apply join_verified (ps:=[219133,249727,262111,524287]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503_219133
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503_262111
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503_524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_219133 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,131071,219133])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_249727 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,131071,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_262111 : run true 8 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,131071,262111])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,131071])=true := by
  apply join_verified (ps:=[149503,219133,249727,262111]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_149503
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_219133
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071_262111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_149503 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,149503])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_219133 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,219133])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_249727 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_262111 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567,262111])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,8191,109567])=true := by
  apply join_verified (ps:=[131071,149503,219133,249727,262111]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_131071
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_149503
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_219133
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567_262111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_121123 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,8191,121123])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_131071 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,8191,131071])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_149503 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,8191,149503])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_249727 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,8191,249727])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191_262111 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,8191,262111])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_8191 : run true 11 (along [3,2] [31,61,71,73,107,127,283,1951,8191])=true := by
  apply join_verified (ps:=[18541,71881,74167,109567,121123,131071,149503,249727,262111]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_18541
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_71881
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_74167
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_109567
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_121123
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_131071
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_149503
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_249727
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191_262111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607_438271 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,9343,15607,438271])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607_499423 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,9343,15607,499423])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607_524287 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,9343,15607,524287])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607_579583 : run true 9 (along [3,2] [31,61,71,73,107,127,283,1951,9343,15607,579583])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,9343,15607])=true := by
  apply join_verified (ps:=[438271,499423,524287,579583]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607_438271
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607_499423
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607_524287
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607_579583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343_71881 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,9343,71881])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343_109567 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,9343,109567])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343_121123 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,9343,121123])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343_131071 : run true 10 (along [3,2] [31,61,71,73,107,127,283,1951,9343,131071])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_9343 : run true 11 (along [3,2] [31,61,71,73,107,127,283,1951,9343])=true := by
  apply join_verified (ps:=[15607,71881,109567,121123,131071]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343_15607
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343_71881
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343_109567
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343_121123
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343_131071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_15607 : run true 11 (along [3,2] [31,61,71,73,107,127,283,1951,15607])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_18541 : run true 11 (along [3,2] [31,61,71,73,107,127,283,1951,18541])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_71881 : run true 11 (along [3,2] [31,61,71,73,107,127,283,1951,71881])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951_74167 : run true 11 (along [3,2] [31,61,71,73,107,127,283,1951,74167])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283_1951 : run true 12 (along [3,2] [31,61,71,73,107,127,283,1951])=true := by
  apply join_verified (ps:=[8191,9343,15607,18541,71881,74167]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_8191
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_9343
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_15607
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_18541
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_71881
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951_74167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_8191 : run true 12 (along [3,2] [31,61,71,73,107,127,283,8191])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_9343 : run true 12 (along [3,2] [31,61,71,73,107,127,283,9343])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_15493 : run true 12 (along [3,2] [31,61,71,73,107,127,283,15493])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_283_18541 : run true 12 (along [3,2] [31,61,71,73,107,127,283,18541])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127_283 : run true 13 (along [3,2] [31,61,71,73,107,127,283])=true := by
  apply join_verified (ps:=[1951,8191,9343,15493,18541]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283_1951
  · exact dead_3_2_at_31_61_71_73_107_127_283_8191
  · exact dead_3_2_at_31_61_71_73_107_127_283_9343
  · exact dead_3_2_at_31_61_71_73_107_127_283_15493
  · exact dead_3_2_at_31_61_71_73_107_127_283_18541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_487 : run true 13 (along [3,2] [31,61,71,73,107,127,487])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_127_1951 : run true 13 (along [3,2] [31,61,71,73,107,127,1951])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107_127 : run true 14 (along [3,2] [31,61,71,73,107,127])=true := by
  apply join_verified (ps:=[283,487,1951]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127_283
  · exact dead_3_2_at_31_61_71_73_107_127_487
  · exact dead_3_2_at_31_61_71_73_107_127_1951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_283 : run true 14 (along [3,2] [31,61,71,73,107,283])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_107_487 : run true 14 (along [3,2] [31,61,71,73,107,487])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73_107 : run true 15 (along [3,2] [31,61,71,73,107])=true := by
  apply join_verified (ps:=[127,283,487]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107_127
  · exact dead_3_2_at_31_61_71_73_107_283
  · exact dead_3_2_at_31_61_71_73_107_487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_127 : run true 15 (along [3,2] [31,61,71,73,127])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_283 : run true 15 (along [3,2] [31,61,71,73,283])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_431 : run true 15 (along [3,2] [31,61,71,73,431])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_73_487 : run true 15 (along [3,2] [31,61,71,73,487])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71_73 : run true 16 (along [3,2] [31,61,71,73])=true := by
  apply join_verified (ps:=[107,127,283,431,487]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73_107
  · exact dead_3_2_at_31_61_71_73_127
  · exact dead_3_2_at_31_61_71_73_283
  · exact dead_3_2_at_31_61_71_73_431
  · exact dead_3_2_at_31_61_71_73_487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_107 : run true 16 (along [3,2] [31,61,71,107])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_127 : run true 16 (along [3,2] [31,61,71,127])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_71_283 : run true 16 (along [3,2] [31,61,71,283])=true := by decide +kernel
private lemma dead_3_2_at_31_61_71 : run true 17 (along [3,2] [31,61,71])=true := by
  apply join_verified (ps:=[73,107,127,283]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71_73
  · exact dead_3_2_at_31_61_71_107
  · exact dead_3_2_at_31_61_71_127
  · exact dead_3_2_at_31_61_71_283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_73 : run true 17 (along [3,2] [31,61,73])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_107 : run true 17 (along [3,2] [31,61,107])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_2_at_31_61_127 : run true 17 (along [3,2] [31,61,127])=true := by decide +kernel
private lemma dead_3_2_at_31_61 : run true 18 (along [3,2] [31,61])=true := by
  apply join_verified (ps:=[71,73,107,127]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_3_2_at_31_61_71
  · exact dead_3_2_at_31_61_73
  · exact dead_3_2_at_31_61_107
  · exact dead_3_2_at_31_61_127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_1_1_at_31_61_73_107 : run true 5 (along [3,1,1] [31,61,73,107])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_1_1_at_31_61_73_127 : run true 5 (along [3,1,1] [31,61,73,127])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_1_1_at_31_61_73_191 : run true 5 (along [3,1,1] [31,61,73,191])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_1_1_at_31_61_73_383 : run true 5 (along [3,1,1] [31,61,73,383])=true := by decide +kernel
private lemma dead_3_1_1_at_31_61_73 : run true 6 (along [3,1,1] [31,61,73])=true := by
  apply join_verified (ps:=[107,127,191,383]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_3_1_1_at_31_61_73_107
  · exact dead_3_1_1_at_31_61_73_127
  · exact dead_3_1_1_at_31_61_73_191
  · exact dead_3_1_1_at_31_61_73_383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_1_1_at_31_61_107 : run true 6 (along [3,1,1] [31,61,107])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_1_1_at_31_61_127 : run true 6 (along [3,1,1] [31,61,127])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_3_1_1_at_31_61_191 : run true 6 (along [3,1,1] [31,61,191])=true := by decide +kernel
private lemma dead_3_1_1_at_31_61 : run true 7 (along [3,1,1] [31,61])=true := by
  apply join_verified (ps:=[73,107,127,191]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_3_1_1_at_31_61_73
  · exact dead_3_1_1_at_31_61_107
  · exact dead_3_1_1_at_31_61_127
  · exact dead_3_1_1_at_31_61_191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_127_191 : run true 5 (along [2,2,1] [31,61,71,73,127,191])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_127_283 : run true 5 (along [2,2,1] [31,61,71,73,127,283])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_127_383 : run true 5 (along [2,2,1] [31,61,71,73,127,383])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_127_487 : run true 5 (along [2,2,1] [31,61,71,73,127,487])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_127_761 : run true 5 (along [2,2,1] [31,61,71,73,127,761])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_127_1097 : run true 5 (along [2,2,1] [31,61,71,73,127,1097])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_127_1151 : run true 5 (along [2,2,1] [31,61,71,73,127,1151])=true := by decide +kernel
private lemma dead_2_2_1_at_31_61_71_73_127 : run true 6 (along [2,2,1] [31,61,71,73,127])=true := by
  apply join_verified (ps:=[191,283,383,487,761,1097,1151]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_2_2_1_at_31_61_71_73_127_191
  · exact dead_2_2_1_at_31_61_71_73_127_283
  · exact dead_2_2_1_at_31_61_71_73_127_383
  · exact dead_2_2_1_at_31_61_71_73_127_487
  · exact dead_2_2_1_at_31_61_71_73_127_761
  · exact dead_2_2_1_at_31_61_71_73_127_1097
  · exact dead_2_2_1_at_31_61_71_73_127_1151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_191 : run true 6 (along [2,2,1] [31,61,71,73,191])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_283 : run true 6 (along [2,2,1] [31,61,71,73,283])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_383 : run true 6 (along [2,2,1] [31,61,71,73,383])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_73_487 : run true 6 (along [2,2,1] [31,61,71,73,487])=true := by decide +kernel
private lemma dead_2_2_1_at_31_61_71_73 : run true 7 (along [2,2,1] [31,61,71,73])=true := by
  apply join_verified (ps:=[127,191,283,383,487]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_2_2_1_at_31_61_71_73_127
  · exact dead_2_2_1_at_31_61_71_73_191
  · exact dead_2_2_1_at_31_61_71_73_283
  · exact dead_2_2_1_at_31_61_71_73_383
  · exact dead_2_2_1_at_31_61_71_73_487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_127 : run true 7 (along [2,2,1] [31,61,71,127])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_191 : run true 7 (along [2,2,1] [31,61,71,191])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_283 : run true 7 (along [2,2,1] [31,61,71,283])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_71_383 : run true 7 (along [2,2,1] [31,61,71,383])=true := by decide +kernel
private lemma dead_2_2_1_at_31_61_71 : run true 8 (along [2,2,1] [31,61,71])=true := by
  apply join_verified (ps:=[73,127,191,283,383]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_2_2_1_at_31_61_71_73
  · exact dead_2_2_1_at_31_61_71_127
  · exact dead_2_2_1_at_31_61_71_191
  · exact dead_2_2_1_at_31_61_71_283
  · exact dead_2_2_1_at_31_61_71_383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_73 : run true 8 (along [2,2,1] [31,61,73])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_127 : run true 8 (along [2,2,1] [31,61,127])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_2_1_at_31_61_191 : run true 8 (along [2,2,1] [31,61,191])=true := by decide +kernel
private lemma dead_2_2_1_at_31_61 : run true 9 (along [2,2,1] [31,61])=true := by
  apply join_verified (ps:=[71,73,127,191]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_2_2_1_at_31_61_71
  · exact dead_2_2_1_at_31_61_73
  · exact dead_2_2_1_at_31_61_127
  · exact dead_2_2_1_at_31_61_191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_1_1_1_1_1_at_31_61 : run true 5 (along [1,1,1,1,1] [31,61])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_73 : run true 3 (along [2,1,1,1] [31,61,73])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_127 : run true 1 (along [2,1,1,1] [31,61,127])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_191 : run true 1 (along [2,1,1,1] [31,61,191])=true := by decide +kernel
private lemma next_0 {a : ℕ} {S : Finset ℕ} (r : Realizes true a (along [2,1,1,1] [31,61]) S) (ha : 262≤a) :
    ∃ p∈([71] : List ℕ), p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after (along [2,1,1,1] [31,61]) p) (S.erase p) := by
  apply next_kept r ha (ps:=[71,73,127,191]) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_73⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_127⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_191⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_127_191 : run true 4 (along [2,1,1,1] [31,61,71,127,191])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_127_283 : run true 4 (along [2,1,1,1] [31,61,71,127,283])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_127_383 : run true 4 (along [2,1,1,1] [31,61,71,127,383])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_127_443 : run true 4 (along [2,1,1,1] [31,61,71,127,443])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_127_487 : run true 4 (along [2,1,1,1] [31,61,71,127,487])=true := by decide +kernel
private lemma dead_2_1_1_1_at_31_61_71_127 : run true 5 (along [2,1,1,1] [31,61,71,127])=true := by
  apply join_verified (ps:=[191,283,383,443,487]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_2_1_1_1_at_31_61_71_127_191
  · exact dead_2_1_1_1_at_31_61_71_127_283
  · exact dead_2_1_1_1_at_31_61_71_127_383
  · exact dead_2_1_1_1_at_31_61_71_127_443
  · exact dead_2_1_1_1_at_31_61_71_127_487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_191 : run true 1 (along [2,1,1,1] [31,61,71,191])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_283 : run true 1 (along [2,1,1,1] [31,61,71,283])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_383 : run true 1 (along [2,1,1,1] [31,61,71,383])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_443 : run true 1 (along [2,1,1,1] [31,61,71,443])=true := by decide +kernel
private lemma next_1 {a : ℕ} {S : Finset ℕ} (r : Realizes true a (along [2,1,1,1] [31,61,71]) S) (ha : 262≤a) :
    ∃ p∈([73] : List ℕ), p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after (along [2,1,1,1] [31,61,71]) p) (S.erase p) := by
  apply next_kept r ha (ps:=[73,127,191,283,383,443]) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_127⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_191⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_283⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_383⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_443⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_191 : run true 4 (along [2,1,1,1] [31,61,71,73,191])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_283 : run true 2 (along [2,1,1,1] [31,61,71,73,283])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_383 : run true 1 (along [2,1,1,1] [31,61,71,73,383])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_487 : run true 1 (along [2,1,1,1] [31,61,71,73,487])=true := by decide +kernel
private lemma next_2 {a : ℕ} {S : Finset ℕ} (r : Realizes true a (along [2,1,1,1] [31,61,71,73]) S) (ha : 262≤a) :
    ∃ p∈([127] : List ℕ), p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after (along [2,1,1,1] [31,61,71,73]) p) (S.erase p) := by
  apply next_kept r ha (ps:=[127,191,283,383,487]) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_191⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_283⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_383⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_487⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_383_487 : run true 4 (along [2,1,1,1] [31,61,71,73,127,283,383,487])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_383_761 : run true 4 (along [2,1,1,1] [31,61,71,73,127,283,383,761])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_383_1523 : run true 4 (along [2,1,1,1] [31,61,71,73,127,283,383,1523])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_383_1531 : run true 4 (along [2,1,1,1] [31,61,71,73,127,283,383,1531])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_383_1697 : run true 4 (along [2,1,1,1] [31,61,71,73,127,283,383,1697])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_383_1951 : run true 4 (along [2,1,1,1] [31,61,71,73,127,283,383,1951])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_383_2297 : run true 4 (along [2,1,1,1] [31,61,71,73,127,283,383,2297])=true := by decide +kernel
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_383 : run true 5 (along [2,1,1,1] [31,61,71,73,127,283,383])=true := by
  apply join_verified (ps:=[487,761,1523,1531,1697,1951,2297]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_383_487
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_383_761
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_383_1523
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_383_1531
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_383_1697
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_383_1951
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_383_2297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_487 : run true 5 (along [2,1,1,1] [31,61,71,73,127,283,487])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_761 : run true 5 (along [2,1,1,1] [31,61,71,73,127,283,761])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_1523 : run true 5 (along [2,1,1,1] [31,61,71,73,127,283,1523])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_283_1697 : run true 5 (along [2,1,1,1] [31,61,71,73,127,283,1697])=true := by decide +kernel
private lemma dead_2_1_1_1_at_31_61_71_73_127_283 : run true 6 (along [2,1,1,1] [31,61,71,73,127,283])=true := by
  apply join_verified (ps:=[383,487,761,1523,1697]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_383
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_487
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_761
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_1523
  · exact dead_2_1_1_1_at_31_61_71_73_127_283_1697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_383 : run true 3 (along [2,1,1,1] [31,61,71,73,127,383])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_487 : run true 1 (along [2,1,1,1] [31,61,71,73,127,487])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_761 : run true 1 (along [2,1,1,1] [31,61,71,73,127,761])=true := by decide +kernel
private lemma next_3 {a : ℕ} {S : Finset ℕ} (r : Realizes true a (along [2,1,1,1] [31,61,71,73,127]) S) (ha : 262≤a) :
    ∃ p∈([191] : List ℕ), p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after (along [2,1,1,1] [31,61,71,73,127]) p) (S.erase p) := by
  apply next_kept r ha (ps:=[191,283,383,487,761]) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_283⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_383⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_487⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_761⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_487_761 : run true 5 (along [2,1,1,1] [31,61,71,73,127,191,383,487,761])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_487_1523 : run true 5 (along [2,1,1,1] [31,61,71,73,127,191,383,487,1523])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_487_1531 : run true 5 (along [2,1,1,1] [31,61,71,73,127,191,383,487,1531])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_487_2297 : run true 5 (along [2,1,1,1] [31,61,71,73,127,191,383,487,2297])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_487_3407 : run true 5 (along [2,1,1,1] [31,61,71,73,127,191,383,487,3407])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_487_4583 : run true 5 (along [2,1,1,1] [31,61,71,73,127,191,383,487,4583])=true := by decide +kernel
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_487 : run true 6 (along [2,1,1,1] [31,61,71,73,127,191,383,487])=true := by
  apply join_verified (ps:=[761,1523,1531,2297,3407,4583]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_487_761
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_487_1523
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_487_1531
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_487_2297
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_487_3407
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_487_4583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_761 : run true 6 (along [2,1,1,1] [31,61,71,73,127,191,383,761])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_1523 : run true 6 (along [2,1,1,1] [31,61,71,73,127,191,383,1523])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_1531 : run true 6 (along [2,1,1,1] [31,61,71,73,127,191,383,1531])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_1951 : run true 6 (along [2,1,1,1] [31,61,71,73,127,191,383,1951])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_2297 : run true 6 (along [2,1,1,1] [31,61,71,73,127,191,383,2297])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383_2927 : run true 6 (along [2,1,1,1] [31,61,71,73,127,191,383,2927])=true := by decide +kernel
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_383 : run true 7 (along [2,1,1,1] [31,61,71,73,127,191,383])=true := by
  apply join_verified (ps:=[487,761,1523,1531,1951,2297,2927]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_487
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_761
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_1523
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_1531
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_1951
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_2297
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_383_2927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_487 : run true 2 (along [2,1,1,1] [31,61,71,73,127,191,487])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_761 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,761])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_1523 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,1523])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_1951 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,1951])=true := by decide +kernel
private lemma next_4 {a : ℕ} {S : Finset ℕ} (r : Realizes true a (along [2,1,1,1] [31,61,71,73,127,191]) S) (ha : 262≤a) :
    ∃ p∈([283] : List ℕ), p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after (along [2,1,1,1] [31,61,71,73,127,191]) p) (S.erase p) := by
  apply next_kept r ha (ps:=[283,383,487,761,1523,1951]) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_383⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_487⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_761⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_1523⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_1951⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_487_761 : run true 4 (along [2,1,1,1] [31,61,71,73,127,191,283,487,761])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_487_1523 : run true 4 (along [2,1,1,1] [31,61,71,73,127,191,283,487,1523])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_487_1697 : run true 4 (along [2,1,1,1] [31,61,71,73,127,191,283,487,1697])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_487_4583 : run true 4 (along [2,1,1,1] [31,61,71,73,127,191,283,487,4583])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_487_5843 : run true 4 (along [2,1,1,1] [31,61,71,73,127,191,283,487,5843])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_487_6143 : run true 4 (along [2,1,1,1] [31,61,71,73,127,191,283,487,6143])=true := by decide +kernel
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_487 : run true 5 (along [2,1,1,1] [31,61,71,73,127,191,283,487])=true := by
  apply join_verified (ps:=[761,1523,1697,4583,5843,6143]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_283_487_761
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_283_487_1523
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_283_487_1697
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_283_487_4583
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_283_487_5843
  · exact dead_2_1_1_1_at_31_61_71_73_127_191_283_487_6143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_761 : run true 3 (along [2,1,1,1] [31,61,71,73,127,191,283,761])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_1523 : run true 2 (along [2,1,1,1] [31,61,71,73,127,191,283,1523])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_1697 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,283,1697])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_1951 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,283,1951])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_2927 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,283,2927])=true := by decide +kernel
private lemma next_5 {a : ℕ} {S : Finset ℕ} (r : Realizes true a (along [2,1,1,1] [31,61,71,73,127,191,283]) S) (ha : 262≤a) :
    ∃ p∈([383] : List ℕ), p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after (along [2,1,1,1] [31,61,71,73,127,191,283]) p) (S.erase p) := by
  apply next_kept r ha (ps:=[383,487,761,1523,1697,1951,2927]) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_487⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_761⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_1523⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_1697⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_1951⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_2927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_383_1697 : run true 3 (along [2,1,1,1] [31,61,71,73,127,191,283,383,1697])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_383_1951 : run true 3 (along [2,1,1,1] [31,61,71,73,127,191,283,383,1951])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_383_2297 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,283,383,2297])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_383_2927 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,283,383,2927])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_383_4583 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,283,383,4583])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_383_6143 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,283,383,6143])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_383_6791 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,283,383,6791])=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma dead_2_1_1_1_at_31_61_71_73_127_191_283_383_8191 : run true 1 (along [2,1,1,1] [31,61,71,73,127,191,283,383,8191])=true := by decide +kernel
private lemma next_6 {a : ℕ} {S : Finset ℕ} (r : Realizes true a (along [2,1,1,1] [31,61,71,73,127,191,283,383]) S) (ha : 262≤a) :
    ∃ p∈([487,761,1523,1531] : List ℕ), p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after (along [2,1,1,1] [31,61,71,73,127,191,283,383]) p) (S.erase p) := by
  apply next_kept r ha (ps:=[487,761,1523,1531,1697,1951,2297,2927,4583,6143,6791,8191]) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_383_1697⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_383_1951⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_383_2297⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_383_2927⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_383_4583⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_383_6143⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_383_6791⟩
  · exact Or.inr ⟨_,dead_2_1_1_1_at_31_61_71_73_127_191_283_383_8191⟩
theorem forced_run {parts : List ℕ} {a : ℕ} {R : Finset ℕ}
    (ha : 262≤a) (hj : parts∈jobs true)
    (r0 : Realizes true a (along parts [31,61]) R) :
    parts=[2,1,1,1] ∧ ∃ q∈([487,761,1523,1531] : List ℕ), Begins R [71,73,127,191,283,383,q] := by
  rw [job_names.1] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ElevenReplayCap.closed_of_replay ha _ _ _ dead_5_at_31_61 r0).elim
  · exact (ElevenReplayCap.closed_of_replay ha _ _ _ dead_4_1_at_31_61 r0).elim
  · exact (ElevenReplayCap.closed_of_replay ha _ _ _ dead_3_2_at_31_61 r0).elim
  · exact (ElevenReplayCap.closed_of_replay ha _ _ _ dead_3_1_1_at_31_61 r0).elim
  · exact (ElevenReplayCap.closed_of_replay ha _ _ _ dead_2_2_1_at_31_61 r0).elim
  · refine ⟨rfl,?_⟩
    obtain ⟨p0,h,m0,l0,r1⟩ := next_0 r0 ha
    simp only [List.mem_singleton] at h
    subst p0
    obtain ⟨p1,h,m1,l1,r2⟩ := next_1 r1 ha
    simp only [List.mem_singleton] at h
    subst p1
    obtain ⟨p2,h,m2,l2,r3⟩ := next_2 r2 ha
    simp only [List.mem_singleton] at h
    subst p2
    obtain ⟨p3,h,m3,l3,r4⟩ := next_3 r3 ha
    simp only [List.mem_singleton] at h
    subst p3
    obtain ⟨p4,h,m4,l4,r5⟩ := next_4 r4 ha
    simp only [List.mem_singleton] at h
    subst p4
    obtain ⟨p5,h,m5,l5,r6⟩ := next_5 r5 ha
    simp only [List.mem_singleton] at h
    subst p5
    obtain ⟨q,h,m6,l6,_⟩ := next_6 r6 ha
    exact ⟨q,h,m0,l0,m1,l1,m2,l2,m3,l3,m4,l4,m5,l5,m6,l6,True.intro⟩
  · exact (ElevenReplayCap.closed_of_replay ha _ _ _ dead_1_1_1_1_1_at_31_61 r0).elim
end OMA.SixtyOne

namespace OMA.SixtyOne
open Finset ElevenPartitionBridge ElevenReplaySound ElevenCensusReplay

theorem restore {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(61+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*61)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (61+1 : ℕ).factorization 3 = 5) :
    let T := insert 37 (insert 31 (insert 61 R))
    InitialPrime T ∧ ElevenPartitionStart.balance a T ∧
    (∀ p∈T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧
    (∃! p, p∈T ∧ 19∣p+1) ∧ (∑ p∈T,cost p) = 5 := by
  dsimp only
  have absent {x : ℕ} (hx : x≤61) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h61 : 61∉R := absent (by decide)
  have h31 : 31∉insert 61 R := by simp [absent (by decide : 31≤61)]
  have h37 : 37∉insert 31 (insert 61 R) := by simp [absent (by decide : 37≤61)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · obtain ⟨_,pp,p2,off⟩ := pr p hp
      refine ⟨pp,p2,?_⟩
      simp only [mem_insert,mem_singleton,not_or] at off ⊢
      tauto
  · unfold ElevenPartitionStart.balance
    simp only [prod_insert h37,prod_insert h31,prod_insert h61]
    calc
      _ = 19*((2^a+1)*2^27*(61+1)*(∏ r ∈ R,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · exact ⟨(unused p hp).1,(unused p hp).2.2⟩
  · refine ⟨37,⟨by simp,by decide⟩,?_⟩
    rintro p ⟨hp,hd⟩
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · rfl
    · exact ((by decide : ¬19∣31+1) hd).elim
    · exact ((by decide : ¬19∣61+1) hd).elim
    · exact ((unused p hp).2.1 hd).elim
  · simp only [sum_insert h37,sum_insert h31,sum_insert h61,cost,
      show (37+1 : ℕ).factorization 3=0 by decide +kernel,
      show (31+1 : ℕ).factorization 3=0 by decide +kernel,
      show (61+1 : ℕ).factorization 3=0 by decide +kernel,zero_add]
    simpa only [show (61+1 : ℕ).factorization 3=0 by decide +kernel,add_zero] using budget

theorem forced_from_h4 {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(61+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*61)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (61+1 : ℕ).factorization 3 = 5) :
    encode (partition (insert 31 (insert 61 R))) = [2,1,1,1] ∧
    ∃ q∈([487,761,1523,1531] : List ℕ), Begins R [71,73,127,191,283,383,q] := by
  let T := insert 37 (insert 31 (insert 61 R))
  have absent {x : ℕ} (hx : x≤61) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h61 : 61∉R := absent (by decide)
  have h31 : 31∉insert 61 R := by simp [absent (by decide : 31≤61)]
  have h37 : 37∉insert 31 (insert 61 R) := by simp [absent (by decide : 37≤61)]
  obtain ⟨prT,balT,noT,_,sumT⟩ := restore pr bal unused budget
  obtain ⟨hj,r⟩ := present_start (T:=T) prT balT (fun p hp => (noT p hp).2) sumT (by simp [T])
  have e37 : T.erase 37 = insert 31 (insert 61 R) := erase_insert h37
  rw [e37] at hj r
  have l31 (p : ℕ) (hp : p∈insert 31 (insert 61 R)) : 31≤p := by
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|hr
    · decide
    · decide
    · have := (pr p hr).1; omega
  have r31 := after_realizes r (mem_insert_self 31 _) l31 (by decide)
  rw [erase_insert h31] at r31
  have l61 (p : ℕ) (hp : p∈insert 61 R) : 61≤p := by
    rcases mem_insert.mp hp with rfl|hr
    · exact le_rfl
    · exact (pr p hr).1.le
  have r61 := after_realizes r31 (mem_insert_self 61 _) l61 (by decide)
  rw [erase_insert h61] at r61
  exact forced_run ha hj r61

end OMA.SixtyOne

namespace OMA.SixtyOne
open Finset

end OMA.SixtyOne

namespace OMA.SixtyOne
open Finset ElevenPartitionBridge ElevenReplaySound ElevenCensusReplay
theorem live_from_h4 {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(61+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*61)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (61+1 : ℕ).factorization 3 = 5) :
    Realizes true a (along [2,1,1,1] [31,61]) R := by
  let T := insert 37 (insert 31 (insert 61 R))
  have absent {x : ℕ} (hx : x≤61) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h61 : 61∉R := absent (by decide)
  have h31 : 31∉insert 61 R := by simp [absent (by decide : 31≤61)]
  have h37 : 37∉insert 31 (insert 61 R) := by simp [absent (by decide : 37≤61)]
  obtain ⟨prT,balT,noT,_,sumT⟩ := restore pr bal unused budget
  obtain ⟨hj,r⟩ := present_start (T:=T) prT balT (fun p hp => (noT p hp).2) sumT (by simp [T])
  have e37 : T.erase 37 = insert 31 (insert 61 R) := erase_insert h37
  rw [e37] at hj r
  have l31 (p : ℕ) (hp : p∈insert 31 (insert 61 R)) : 31≤p := by
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|hr
    · decide
    · decide
    · have := (pr p hr).1; omega
  have r31 := after_realizes r (mem_insert_self 31 _) l31 (by decide)
  rw [erase_insert h31] at r31
  have l61 (p : ℕ) (hp : p∈insert 61 R) : 61≤p := by
    rcases mem_insert.mp hp with rfl|hr
    · exact le_rfl
    · exact (pr p hr).1.le
  have r61 := after_realizes r31 (mem_insert_self 61 _) l61 (by decide)
  rw [erase_insert h61] at r61
  have ⟨profile,_⟩ := forced_run ha hj r61
  rw [profile] at r61
  exact r61

theorem follow_prefix {a : ℕ} {s : Node} {R : Finset ℕ} {ps : List ℕ}
    (r : Realizes true a s R) (h : Begins R ps) (small : ∀p∈ps,p+1<2^128) :
    Realizes true a (ps.foldl after s) (ps.foldl Finset.erase R) := by
  induction ps generalizing s R with
  | nil => exact r
  | cons p ps ih =>
    obtain ⟨hp,least,rest⟩ := h
    exact ih (after_realizes r hp least (small p List.mem_cons_self)) rest
      (fun q hq => small q (List.mem_cons_of_mem p hq))

end OMA.SixtyOne

namespace OMA.SixtyOneWindow
open Finset ElevenReplaySound ElevenPartitionBridge ElevenCensusReplay

theorem raise_floor {side a s S} (r : Realizes side a s S) {k : ℕ}
    (hs : ∀ p∈S,k≤p) : Realizes side a {s with first:=max s.first k} S :=
  {r with lower := fun p hp => max_le (r.lower p hp) (hs p hp),
          first_two := r.first_two.trans (le_max_left _ _)}

private lemma from_slots {side a s S} (r : Realizes side a s S)
    {slots : List ℕ} {p L H : ℕ} (hp : p∈S)
    (incl : used p ⊆ slots.toFinset) (nd : slots.Nodup) (pos : ∀ x∈slots, 0<x)
    (low : L≤p) (high : p≤H) (limit : H+1<2^128) :
    p∈Core243Event.candidates 128 s.parts.sum (L-1) H slots := by
  let choose := fun c => decide (c∈used p)
  have selected : (slots.filter choose).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (incl hc),hc⟩⟩
  have prodEq : (slots.filter choose).prod = ∏ c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := r.state.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans r.state.total.le
  apply Core243Event.candidate_of_form choose pos twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph r.state).2.2 p hp)

theorem catalog_complete {side a s S} (r : Realizes side a s S)
    (K : List ℕ) {L H : ℕ} (lower : ∀ p∈S,L≤p) (limit : H+1<2^128)
    (nd : (s.openPrimes++K).Nodup) (positive : ∀ p∈K,0<p)
    (closure : ∀ p∈Core243Event.candidates 128 s.parts.sum (L-1) H (s.openPrimes++K),
      p.Prime → p∉excluded side → p∈K) :
    ∀ p∈S,p≤H → p∈K := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp bound
    have inc : used p ⊆ (s.openPrimes++K).toFinset := by
      intro c hc
      obtain ⟨pc,c2,c3,dvd⟩ := used_iff.mp hc
      rcases mem_union.mp ((graph r.state).1 p hp c pc c2 c3 dvd) with old | future
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp old))
      · have pp := (r.state.future p hp).1
        have five := (r.state.future p hp).2
        have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have coprime : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr c2.symm
        have grow := Nat.le_of_dvd (Nat.succ_pos p) (coprime.mul_dvd_of_dvd_of_dvd even dvd)
        have less : c<p := by omega
        exact List.mem_toFinset.mpr (List.mem_append_right _ (ih c less future (less.le.trans bound)))
    have pos (c : ℕ) (hc : c∈s.openPrimes++K) : 0<c := by
      rcases List.mem_append.mp hc with h|h
      · exact (r.state.old c (List.mem_toFinset.mpr h)).1.pos
      · exact positive c h
    exact closure p (from_slots r hp inc nd pos (lower p hp) bound limit)
      (r.state.future p hp).1 (fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp)

end OMA.SixtyOneWindow

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem empty_budget_window_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card) * (((W:ℚ)+1)/(W-3))) := by
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let O := s.openPrimes.toFinset ∪ small
  have subS : small⊆S := filter_subset _ _
  have subK : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp hp with old | sm
    · exact disjoint_left.mp r.state.disjoint old (mem_sdiff.mp hf).1
    · exact (mem_sdiff.mp hf).2 sm
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,le⟩)
  have hpos (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp hp with h|h
    · exact r.state.old p h
    · exact r.state.future p (subS h)
  have htotal : ∑ p∈S,cost p = 0 := by simpa only [parts,List.sum_nil] using r.state.total
  have none : (far.filter (fun p => 3∣p+1)).card ≤ 0 := by
    suffices far.filter (fun p => 3∣p+1) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨hf,hd⟩ := mem_filter.mp h
    have one := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    have zero := (single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) ((mem_sdiff.mp hf).1)).trans htotal.le
    exact (Nat.not_lt_of_ge zero) one
  obtain ⟨edges,unique,_⟩ := graph r.state
  have ht := geometric_far_weight O far W 0 hw hpos
    (fun p hp => r.state.future p (mem_sdiff.mp hp).1) dis
    (by
      intro p hp c pc c2 c3 dvd
      rcases mem_union.mp (edges p (mem_sdiff.mp hp).1 c pc c2 c3 dvd) with old|future
      · exact mem_union_left _ (mem_union_left _ old)
      · by_cases sm : c∈small
        · exact mem_union_left _ (mem_union_right _ sm)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨future,sm⟩))
    (fun p hp q hq c pc c2 c3 hd he => unique p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1 c pc c2 c3 hd he)
    none tail
  have cards : O.card ≤ s.openPrimes.toFinset.card+K.card :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_le_card subK) _)
  have wpos : 0 < (W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ) ≤ ((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0 ≤ ((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ base (by simpa only [Nat.add_zero] using cards)) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have fpos : (0:ℚ)≤∏p∈far,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have spos : 0≤∏p∈K,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le subK (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) subS,mul_comm]
  exact mul_le_mul smallCap farCap fpos spos

theorem excludes_coarse {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card) * (((W:ℚ)+1)/(W-3))) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := empty_budget_window_bound r hw parts K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)

end OMA.SixtyOneWindow

namespace OMA.SixtyOneWindow
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def raised (s : Node) (W : ℕ) : Node := {s with first:=max s.first (W+1)}

def may_take (s : Node) (p : ℕ) : Bool :=
  s.denominator % ((p+1)/2^(valuation 2 128 (p+1))) == 0

theorem may_take_true {side a s S p} (r : Realizes side a s S) (hp : p∈S)
    (least : ∀ q∈S,p≤q) (limit : p+1<2^128) : may_take s p=true := by
  obtain ⟨_,_,shape,dvd,_,_⟩ := advance r.state hp least
  have v := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have eq : (p+1)/2^((p+1).factorization 2)=oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  simpa only [may_take,v,eq,r.den,beq_iff_eq] using Nat.mod_eq_zero_of_dvd dvd

def scan (W : ℕ) (cut : Node → List ℕ → Bool) (finish : Node → Bool) :
    List ℕ → Node → Bool
  | [], s => cut s [] || finish (raised s W)
  | p::ps, s => cut s (p::ps) ||
      (scan W cut finish ps s && (!may_take s p || scan W cut finish ps (after s p)))

theorem scan_sound {side : Bool} {a W : ℕ} {cut : Node→List ℕ→Bool} {finish : Node→Bool}
    (limit : W+1<2^128)
    (hcut : ∀ s ps S, Realizes side a s S → (∀ p∈S,p≤W → p∈ps) → cut s ps=true → False)
    (hfinish : ∀ s S, Realizes side a s S → finish s=true → False)
    (ps : List ℕ) (s : Node) (S : Finset ℕ) (r : Realizes side a s S)
    (sorted : ps.Pairwise (·≤·)) (below : ∀p∈ps,p≤W)
    (complete : ∀ p∈S,p≤W → p∈ps) (yes : scan W cut finish ps s=true) : False := by
  induction ps generalizing s S with
  | nil =>
    simp only [scan,Bool.or_eq_true] at yes
    rcases yes with dead|done
    · exact hcut s [] S r complete dead
    · have future (p : ℕ) (hp : p∈S) : W+1≤p := by
        by_contra! h
        exact List.not_mem_nil (complete p hp (by omega))
      exact hfinish (raised s W) S (raise_floor r future) done
  | cons p ps ih =>
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true] at yes
    rcases yes with dead|more
    · exact hcut s (p::ps) S r complete dead
    · obtain ⟨skipped,took⟩ := more
      obtain ⟨head,ord⟩ := List.pairwise_cons.mp sorted
      have subbound (q : ℕ) (hq : q∈ps) := below q (List.mem_cons_of_mem p hq)
      by_cases hp : p∈S
      · have least (q : ℕ) (hq : q∈S) : p≤q := by
          by_cases small : q≤W
          · rcases List.mem_cons.mp (complete q hq small) with rfl|h
            · exact le_rfl
            · exact head q h
          · exact (below p List.mem_cons_self).trans (by omega)
        have short : p+1<2^128 := (Nat.succ_le_succ (below p List.mem_cons_self)).trans_lt limit
        have alive := may_take_true r hp least short
        simp only [alive,Bool.not_true,Bool.false_eq_true,false_or] at took
        apply ih (after s p) (S.erase p) (after_realizes r hp least short) ord subbound _ took
        intro q hq small
        exact (List.mem_cons.mp (complete q (mem_of_mem_erase hq) small)).resolve_left (mem_erase.mp hq).1
      · apply ih s S r ord subbound _ skipped
        intro q hq small
        exact (List.mem_cons.mp (complete q hq small)).resolve_left (fun eq => hp (eq ▸ hq))

end OMA.SixtyOneWindow

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def hasWindow (s : Node) : Bool :=
  decide (2^s.twos<2*s.denominator ∧ 2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128)

theorem window_data {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (safe : hasWindow s=true) :
    (∀ p∈S,floor s≤p) ∧ ∃ p∈S,p≤ceiling s := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos<2*s.denominator ∧
      2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128 := of_decide_eq_true safe
  obtain ⟨p,hp,hs,least,_⟩ := next_live r ha up gap limit
  obtain ⟨lo,hi⟩ := choice_bounds hp
  exact ⟨fun q hq => lo.trans (least q hq),p,hs,hi⟩

def wideReject (side : Bool) (s : Node) (hi : ℕ) : Bool :=
  hasWindow s && decide (ceiling s≤hi ∧ hi+1<2^128) &&
    match choices side s (floor s) hi with
    | [] => false
    | head::tail =>
      let v := cap (head::tail) s head hi
      decide (2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold))

theorem wide_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (hi : ℕ) (yes : wideReject side s hi=true) : False := by
  simp only [wideReject,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨safe,cover,limit⟩,yes⟩ := yes
  obtain ⟨lower,p,hp,within⟩ := window_data r ha safe
  cases head : choices side s (floor s) hi with
  | nil => simp [head] at yes
  | cons h t =>
    let v := cap (h::t) s h hi
    have capQ : (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator :=
      ElevenReplayCap.choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lower
        limit ⟨p,hp,within.trans cover⟩ (bounded_cost (r.state.total.le.trans r.small))
        (fun j hj => r.counts j (mem_Icc.mp hj).1) (fun p hp raw lim => choice_mem r hp raw lim) head
    have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
    have bound : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤
        ((2^s.twos:ℕ):ℚ)*v.numerator*((threshold:ℚ)+1) := calc
      _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
      _ ≤ (v.denominator:ℚ)*(((2^s.twos:ℕ):ℚ)*(∏p∈S,AW p)*((threshold:ℚ)+1)) :=
        mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
      _ = (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*((v.denominator:ℚ)*(∏p∈S,AW p)) := by ring
      _ ≤ (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*v.numerator :=
        mul_le_mul_of_nonneg_left capQ (by positivity)
      _ = _ := by ring
    have islow : 2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) := by
      simpa only [head,decide_eq_true_eq] using yes
    exact (not_lt_of_ge (show s.denominator*v.denominator*(2*threshold) ≤
      2^s.twos*v.numerator*(threshold+1) by exact_mod_cast bound)) islow

end OMA.SixtyOneWindow

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private def closedCatalog (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) : Bool :=
  (Core243Event.candidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)).all
    (fun p => (excluded side).contains p || excludesComposite p || K.contains p)

def coarseCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (s.parts.isEmpty &&
    decide ((2^s.twos:ℕ)*(∏p∈K.toFinset,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.toFinset.card) * (((W:ℚ)+1)/(W-3))) <
       2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)))

private def eqNode (a b : Node) : Bool :=
  a.first==b.first && a.twos==b.twos && a.denominator==b.denominator &&
    a.parts==b.parts && a.openPrimes==b.openPrimes

def exits (side : Bool) (children : List Node) (s : Node) : Bool :=
  children.any (eqNode s) || run side 1 s || wideReject side s (ceiling s*64)

theorem exits_reordered (side : Bool) (children : List Node) (s : Node) :
    exits side children s = (run side 1 s || wideReject side s (ceiling s*64) || children.any (eqNode s)) := by
  simp only [exits,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

def windowCertificate (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    closedCatalog side s W K && scan W (coarseCut W) (exits side children) K s

theorem children_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    {ps : List ℕ} (safe : hasWindow s=true)
    (choicesEq : choices side s (floor s) (ceiling s)=ps)
    (closed : ∀ p∈ps, ∀ U, ¬Realizes side a (after s p) U) : False := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos<2*s.denominator ∧
      2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128 := of_decide_eq_true safe
  obtain ⟨p,hp,hs,least,short⟩ := next_live r ha up gap limit
  exact closed p (choicesEq ▸ hp) _ (after_realizes r hs least short)

end OMA.SixtyOneWindow

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private lemma cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private lemma ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

def integerCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (s.parts.isEmpty && !(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+V.card
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3)))

theorem integerCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : integerCut W s K=true) : False := by
  simp only [integerCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨⟨parts,nz⟩,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+V.card
  have pos (p : ℕ) (hp : p∈V) : 0<p := by
    by_contra! hp0
    have : p=0 := by omega
    have impossible : K.contains 0=true := List.contains_iff_mem.mpr (this ▸ List.mem_toFinset.mp hp)
    rw [nz] at impossible
    cases impossible
  have wd : 3≤W := by omega
  have c : 0<((∏p∈V,p : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos pos
  have e : 0<((W:ℚ)^k) := pow_pos (by exact_mod_cast (by omega : 0<W)) k
  have h : 0<(W:ℚ)-3 := sub_pos.mpr (by exact_mod_cast (by omega : 3<W))
  have low : ((2^s.twos:ℕ):ℚ)*(∏p∈V,(p+1):ℕ)*((W:ℚ)+2)^k*(W+1)*(threshold+1) <
      (2*(s.denominator:ℚ)*threshold)*(∏p∈V,p:ℕ)*(W:ℚ)^k*(W-3) := by
    have q := (show ((2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1):ℕ):ℚ) <
      (((2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3):ℕ):ℚ) by exact_mod_cast small)
    push_cast [Nat.cast_sub wd] at q
    push_cast
    exact q
  apply excludes_coarse r ha hw parts V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [ratio_prod V pos,div_pow]
  exact cross c e h (by positivity) low
end OMA.SixtyOneWindow

namespace Core243Event

def windowDoubles (H L fuel z : ℕ) : List ℕ :=
  if z=0 then [] else
    let k := if z≤L then (L/z).log2+1 else 0
    if fuel≤k then [] else doubles H (fuel-k) (z <<< k)

def fastCandidates (K b lo hi : ℕ) (slots : List ℕ) : List ℕ :=
  let js := List.range (b+1)
  (products (hi+1) slots).flatMap fun d =>
    js.flatMap fun j =>
      (windowDoubles (hi+1) (lo+1) K (2*(3^j*d))).map (fun z => z-1)

private lemma doubles_empty {H z : ℕ} (fuel : ℕ) (above : H<z) :
    doubles H fuel z=[] := by cases fuel <;> simp [doubles,Nat.not_le.mpr above]

private lemma doubles_bounds {H fuel z x : ℕ} (mem : x∈doubles H fuel z) :
    z≤x ∧ x≤H := by
  induction fuel generalizing z with
  | zero => simp [doubles] at mem
  | succ f ih =>
    rw [doubles] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|rest
      · omega
      · have := ih rest
        omega
    · contradiction

private lemma filter_skip {H L : ℕ} (fuel z k : ℕ)
    (skip : ∀ t<k, z*2^t≤L) :
    (doubles H fuel z).filter (fun x => decide (L<x)) =
      (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) := by
  induction k generalizing fuel z with
  | zero => simp
  | succ k ih =>
    have drop : z≤L := by simpa using skip 0 (Nat.succ_pos _)
    have tail : ∀ t<k, (2*z)*2^t≤L := by
      intro t ht
      have h := skip (t+1) (by omega)
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
    cases fuel with
    | zero => simp [doubles]
    | succ f =>
      have head : (doubles H (f+1) z).filter (fun x => decide (L<x)) =
          (doubles H f (2*z)).filter (fun x => decide (L<x)) := by
        by_cases hz : z≤H
        · simp [doubles,hz,show ¬L<z by omega]
        · rw [doubles_empty _ (by omega),doubles_empty _ (by omega)]
      rw [head,ih f (2*z) tail]
      simp only [Nat.succ_sub_succ_eq_sub,pow_succ,mul_assoc,mul_comm]

theorem windowDoubles_eq (H L fuel z : ℕ) :
    windowDoubles H L fuel z = (doubles H fuel z).filter (fun x => decide (L<x)) := by
  by_cases zero : z=0
  · subst z
    simp only [windowDoubles]
    induction fuel with
    | zero => rfl
    | succ n ih => simpa [doubles] using ih
  let k := if z≤L then (L/z).log2+1 else 0
  have pos : 0<z := Nat.pos_of_ne_zero zero
  have dropped : ∀ t<k, z*2^t ≤ L := by
    intro t ht
    by_cases low : z≤L
    · simp only [k,low,if_true] at ht
      have dp : L/z ≠ 0 := (Nat.div_pos low pos).ne'
      have le : 2^t ≤ L/z := (Nat.le_log2 dp).mp (by omega)
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le pos).mp le
    · simp [k,low] at ht
  have first : L<z*2^k := by
    by_cases low : z≤L
    · simp only [k,low,if_true]
      have lt : L/z < 2^((L/z).log2+1) := Nat.lt_log2_self
      simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp lt
    · simpa [k,low] using (Nat.lt_of_not_ge low)
  rw [filter_skip fuel z k dropped]
  have all : (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) =
      doubles H (fuel-k) (z*2^k) :=
    List.filter_eq_self.mpr fun x hx => by simpa using first.trans_le (doubles_bounds hx).1
  rw [all]
  unfold windowDoubles
  rw [if_neg zero]
  change (if fuel≤k then [] else doubles H (fuel-k) (z <<< k)) = _
  rw [Nat.shiftLeft_eq]
  split
  · rename_i short
    rw [Nat.sub_eq_zero_of_le short]
    rfl
  · rfl

private lemma window_pred (lo hi : ℕ) (xs : List ℕ) (upper : ∀ x∈xs, x≤hi+1) :
    (xs.filter (fun z => decide (lo+1<z))).map (fun z => z-1) =
      (xs.map (fun z => z-1)).filter (fun p => decide (lo<p ∧ p≤hi)) := by
  rw [List.filter_map]
  apply congrArg (List.map (fun z : ℕ => z-1))
  apply List.filter_congr
  intro x hx
  have ub := upper x hx
  have same : (lo+1<x) ↔ (lo<x-1 ∧ x-1≤hi) := by omega
  simp only [Function.comp_apply,same]

theorem fastCandidates_eq (K b lo hi : ℕ) (slots : List ℕ) :
    fastCandidates K b lo hi slots = candidates K b lo hi slots := by
  unfold fastCandidates candidates shifts
  simp only [List.map_flatMap,List.filter_flatMap]
  congr 1
  funext d
  congr 1
  funext j
  rw [windowDoubles_eq]
  exact window_pred lo hi _ (fun _ hx => (doubles_bounds hx).2)

end Core243Event

namespace OMA.SixtyOneWindow
open Finset ElevenCensusReplay ElevenReplaySound
private lemma small_product_coprime {p B : ℕ} (hp : p.Prime) (h : B < p) (xs : List ℕ)
    (bound : xs.all (fun n => decide (0 < n ∧ n ≤ B)) = true) : Nat.Coprime p xs.prod := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have lo : 0 < n ∧ n ≤ B := of_decide_eq_true (List.all_eq_true.mp bound n hn)
  exact Nat.coprime_of_lt_prime lo.1.ne' (lo.2.trans_lt h) hp

def wheel127 : ℕ := 4014476939333036189094441199026045136645885247730
private def factors127 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
set_option maxRecDepth 100000 in
private lemma wheel127_coprime {p : ℕ} (hp : p.Prime) (h : 127 < p) : Nat.Coprime p wheel127 := by
  have e : factors127.prod = wheel127 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors127 (by decide +kernel)
def wheel1021 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
private def factors1021 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021]
set_option maxRecDepth 100000 in
private lemma wheel1021_coprime {p : ℕ} (hp : p.Prime) (h : 1021 < p) : Nat.Coprime p wheel1021 := by
  have e : factors1021.prod = wheel1021 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors1021 (by decide +kernel)
def wheel8191 : ℕ := 16255178265053877384476057227203628360596426037712774238424901128382017272219718481680189944001603471361614497372026729071330276912666363905596937518451126264972166011215972518559136741738897083235675474633868732995335758866861881163272621901774166694814870499590268768968879145866618265294908328048113038869956550810611564107105605254604030808978555419838586876734612530993245604520077477858923073371640650665958734995577575314691979535074165021966765788768541058686364449086549124285976623209800850818847019225689360302265339395286248947605587045759434740073815282762189528414642504325605258289017326737679479990447260662939568930356828898799801647788083107178503742043976388972409835326468665417347658330163101456059365867331563801537462941685419893087707841254162921593613458604254612933964356300319288272776886587522371491308172906302038530486868082642950736829404992163662386988338568594329153458366132216390288298553213377389661351859584498644023931367739939674166403623325502067183846343629783651668929439887137020271570745611693110128996936952901897797159691665592631415531720210670582235794632053040945388096911228491550318039769504381975888755388432712659174066991213500517981813858989891897157745845267754190409169624829943727380155411917553612104019794378090124209597839277942193194598065201765781835968137879748000120393702721235572023796950662531803202935629184807053110378168317417682544516947721446491933324718474306684593011184736424097521846845138717107687104317495106765982941270054059761630950806097626439061696535501990066206453115955157514128671355118122714667438226942214955830541816620531067132522842907031465554017639496189289065899219793121626770457387105917377982731476348097083815709107484265710980565777236399104537865740351479267529615464505935271771997054365397019968177584200153592841649549373019524975351033560635001313054382445406358946736336819539068781450641914321187111958007863012829683076030767536938852214813317547870487964376903074285610560893230570665753348322493277432676481958657366185328074024907316968260695405502183553266811407879635266685429868894808136357932080246516714012606646316036916104315572111849176810796651720756120619468564791066810993618401839920064015042687995052187760241651508318572750675783064422411292927360618268844539118675316874865174360542447454584126237161412776127380324165951338325247226202212446423012582191528575321784117520230880388631228840165858563091023244864638851277814112751018782589055988345739237020951050218598888227833540010861599458893312578411457219026794056059197902656042194910219620637249105638327388342489041686681179980011859025368822604399806811534335486244738477024671776834662085994389150996627532935296047233514106131891076500508563985803602955458864466773912863370462608437306709273873707446148287830072103827576762937763360669584655797918069727017050331462505290184616306726894376828381198026409151185939162154691298356758070101783073039865184250604512019248733601709724912114448481184011039949291166425404786230718331247891911805125193879073101221707971734501593011162285929335931904039292661800813826651321625084468171508501867827160832607679511473282258856724826178724246868776920970482596550443277328522413635502598663652248369343022592222713629659282806128273654229865485861315089469126983291209348314202417004645676220196954138466343596836847312709608667801185237001319385724657760263230183318266553836195685030467438807572622451027429885228383543608531294475879343639676125007180695485871042482210
private def factors8191 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191]
set_option maxRecDepth 100000 in
private lemma wheel8191_coprime {p : ℕ} (hp : p.Prime) (h : 8191 < p) : Nat.Coprime p wheel8191 := by
  have e : factors8191.prod = wheel8191 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors8191 (by decide +kernel)
def wheel (p : ℕ) : ℕ := if 8191<p then wheel8191 else if 1021<p then wheel1021 else if 127<p then wheel127 else 1
theorem wheel_prime {p : ℕ} (prime : p.Prime) : Nat.Coprime p (wheel p) := by
  unfold wheel
  split
  · next h => exact wheel8191_coprime prime h
  · split
    · next h => exact wheel1021_coprime prime h
    · split
      · next h => exact wheel127_coprime prime h
      · exact Nat.coprime_one_right _

def wheelCatalog (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) : Bool :=
  (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)).all
    (fun p => (excluded side).contains p || K.contains p || Nat.gcd p (wheel p) != 1 || excludesComposite p)

theorem wheel_complete {side a s S} (r : Realizes side a s S) (K : List ℕ)
    {W : ℕ} (lower : ∀ p∈S,floor s≤p) (limit : W+1<2^128)
    (nd : (s.openPrimes++K).Nodup) (pos : ∀ p∈K,0<p) (hc : wheelCatalog side s W K=true) :
    ∀ p∈S,p≤W → p∈K := by
  apply catalog_complete r K lower limit nd pos
  intro p hp pr exc
  unfold wheelCatalog at hc
  rw [Core243Event.fastCandidates_eq] at hc
  have hit := List.all_eq_true.mp hc p hp
  have cop : Nat.gcd p (wheel p)=1 := wheel_prime pr
  simp only [Bool.or_eq_true,List.contains_iff_mem,bne_iff_ne,cop] at hit
  rcases hit with ((no|yes)|wrong)|bad
  · exact (exc no).elim
  · exact yes
  · exact (wrong rfl).elim
  · exact (excludesComposite_sound bad pr).elim

end OMA.SixtyOneWindow

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
private lemma sameNode {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def wheelWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (integerCut W) (exits side children) K s

theorem wheelWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : wheelWindow side s W K children=true) : False := by
  simp only [wheelWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => integerCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [exits_reordered,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameNode eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow

namespace OMA.SixtyOneDirect
open OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.SixtyOneWindow

def Dead (s : Node) : Prop := ∀ {a : ℕ}, 262 ≤ a → ∀ U, ¬Realizes true a s U
def Known (targets : List Node) : Prop := ∀ t ∈ targets, Dead t

theorem emptyKnown : Known [] := by intro p hp; exact (List.not_mem_nil hp).elim
theorem addKnown {s : Node} {ss : List Node} (h : Dead s) (hh : Known ss) : Known (s::ss) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|rest
  · exact h
  · exact hh p rest

theorem endRun {s : Node} (fuel : ℕ) (ok : run true fuel s = true) : Dead s :=
  fun {_} ha _ r => OMA.ElevenReplayCap.closed_of_replay ha fuel _ _ ok r

theorem endWide {s : Node} (ok : wideReject true s (ceiling s*64) = true) : Dead s :=
  fun {_} ha _ r => wide_sound r ha _ ok

theorem endWheel {s : Node} (W : ℕ) (K : List ℕ) {ss : List Node}
    (known : Known ss) (cert : wheelWindow true s W K ss = true) : Dead s :=
  fun {_} ha _ real => wheelWindow_sound real ha W K ss (fun n hn => known n hn ha) cert

theorem endNode {s : Node} (ps : List ℕ) (known : Known (ps.map (after s)))
    (safe : hasWindow s = true) (choicesCorrect : choices true s (floor s) (ceiling s) = ps) : Dead s :=
  fun {_} ha _ real => children_sound real ha safe choicesCorrect
    (fun p hp => known (after s p) (List.mem_map_of_mem hp) ha)

end OMA.SixtyOneDirect

namespace OMA.SixtyOneDirect
open OMA.ElevenCensusReplay
def point (os parts : List ℕ) (twos first : ℕ) : Node := ⟨os,parts,257*3^parts.sum*os.prod,twos,first⟩
end OMA.SixtyOneDirect


/- Verify independent groups of catalog choices while preserving the exact search. -/
namespace OMA.SixtyOneDivision
open Finset ElevenCensusReplay ElevenReplaySound SixtyOneWindow SixtyOneDirect

def windowHead (s : Node) (W : ℕ) (K : List ℕ) : Bool :=
  hasWindow s && decide (4 ≤ W ∧ W+1 < 2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (· ≤ ·) ∧ ∀ p∈K,p≤W) && wheelCatalog true s W K

theorem endByScan {s : Node} {W : ℕ} {K : List ℕ} {ss : List Node}
    (known : Known ss) (head : windowHead s W K = true)
    (checked : scan W (integerCut W) (exits true ss) K s = true) : Dead s := by
  apply endWheel W K known
  change (windowHead s W K && scan W (integerCut W) (exits true ss) K s) = true
  simp only [head,checked,Bool.true_and]

def scanSlice (W : ℕ) (cut : Node → List ℕ → Bool) (finish : Node → Bool) :
    ℕ → ℕ → List ℕ → Node → Bool
  | 0,_,K,s => scan W cut finish K s
  | _+1,_,[],s => scan W cut finish [] s
  | k+1,mask,p::ps,s => cut s (p::ps) ||
      if mask%2=0 then scanSlice W cut finish k (mask/2) ps s
      else !may_take s p || scanSlice W cut finish k (mask/2) ps (after s p)

theorem scan_of_slices (W : ℕ) (cut : Node → List ℕ → Bool) (finish : Node → Bool)
    (k : ℕ) (K : List ℕ) (s : Node)
    (checked : ∀ i < 2^k, scanSlice W cut finish k i K s = true) :
    scan W cut finish K s = true := by
  induction k generalizing K s with
  | zero => exact checked 0 (by decide)
  | succ k ih =>
    cases K with
    | nil => exact checked 0 (by positivity)
    | cons p ps =>
      by_cases cutHere : cut s (p::ps) = true
      · simp [scan,cutHere]
      have cf : cut s (p::ps) = false := Bool.eq_false_of_not_eq_true cutHere
      have skip : scan W cut finish ps s = true := by
        apply ih
        intro i hi
        have m := checked (2*i) (by rw [pow_succ]; omega)
        have even : (2*i)%2 = 0 := by omega
        have quotient : (2*i)/2 = i := by omega
        simpa only [scanSlice,cf,Bool.false_or,if_pos even,quotient] using m
      simp only [scan,cf,Bool.false_or,skip,Bool.true_and]
      by_cases take : may_take s p = true
      · simp only [take,Bool.not_true,Bool.false_or]
        apply ih
        intro i hi
        have m := checked (2*i+1) (by rw [pow_succ]; omega)
        have odd : (2*i+1)%2 ≠ 0 := by omega
        have div : (2*i+1)/2 = i := by omega
        simpa only [scanSlice,cf,Bool.false_or,if_neg odd,div,take,Bool.not_true] using m
      · simp [Bool.eq_false_of_not_eq_true take]

end OMA.SixtyOneDivision
/- Separately checked halves of large candidate windows. -/
namespace OMA.SixtyOneDivision
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow SixtyOneDirect

structure WindowCase where
  state : Node
  width : ℕ
  catalog : List ℕ
  ends : List Node

def header (c : WindowCase) := windowHead c.state c.width c.catalog
def piece (c : WindowCase) (k mask : ℕ) :=
  scanSlice c.width (integerCut c.width) (exits true c.ends) k mask c.catalog c.state

theorem close_halves (c : WindowCase) (known : Known c.ends) (h : header c = true)
    (left : piece c 1 0 = true) (right : piece c 1 1 = true) : Dead c.state := by
  apply endByScan known h
  apply scan_of_slices (k := 1)
  intro i hi
  have ih : i=0 ∨ i=1 := by omega
  rcases ih with rfl|rfl
  · exact left
  · exact right

theorem close_quarters (c : WindowCase) (known : Known c.ends) (h : header c = true)
    (a : piece c 2 0 = true) (b : piece c 2 1 = true)
    (d : piece c 2 2 = true) (e : piece c 2 3 = true) : Dead c.state := by
  apply endByScan known h
  apply scan_of_slices (k := 2)
  intro i hi
  have ih : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases ih with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact d
  · exact e
end OMA.SixtyOneDivision
/- Join two refinements of one fixed finite forest-prefix choice. -/
namespace OMA.SixtyOneDivision
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow

theorem join_slices (W : ℕ) (cut : Node → List ℕ → Bool) (finish : Node → Bool)
    (k i : ℕ) (hi : i < 2^k) (K : List ℕ) (s : Node)
    (left : scanSlice W cut finish (k+1) i K s = true)
    (right : scanSlice W cut finish (k+1) (i+2^k) K s = true) :
    scanSlice W cut finish k i K s = true := by
  induction k generalizing i K s with
  | zero =>
    have z : i=0 := by simpa using hi
    subst i
    apply scan_of_slices (k:=1)
    intro u hu
    have cases' : u=0 ∨ u=1 := by omega
    rcases cases' with rfl|rfl
    · exact left
    · exact right
  | succ k ih =>
    cases K with
    | nil => exact left
    | cons p ps =>
      by_cases cutHere : cut s (p::ps) = true
      · simp [scanSlice,cutHere]
      have cf := Bool.eq_false_of_not_eq_true cutHere
      have rem : (i+2^(k+1))%2 = i%2 := by rw [pow_succ]; omega
      have quo : (i+2^(k+1))/2 = i/2+2^k := by rw [pow_succ]; omega
      have less : i/2 < 2^k := by rw [pow_succ] at hi; omega
      simp only [scanSlice,cf,Bool.false_or,rem,quo] at left right ⊢
      split <;> rename_i h
      · rw [if_pos h] at left right
        exact ih _ less _ _ left right
      · rw [if_neg h] at left right
        by_cases can : may_take s p=true
        · simp only [can,Bool.not_true,Bool.false_or] at left right ⊢
          exact ih _ less _ _ left right
        · simp [Bool.eq_false_of_not_eq_true can]

theorem join_piece (c : WindowCase) (k i : ℕ) (bound : i < 2^k)
    (l : piece c (k+1) i = true) (r : piece c (k+1) (i+2^k) = true) :
    piece c k i = true :=
  join_slices _ _ _ k i bound _ _ l r

theorem end_piece (c : WindowCase) (known : SixtyOneDirect.Known c.ends)
    (h : header c = true) (ok : piece c 0 0 = true) : SixtyOneDirect.Dead c.state :=
  endByScan known h ok

end OMA.SixtyOneDivision
/- Finite certificates for an adaptively balanced partition of the binary forest scan. -/
namespace OMA.SixtyOneDivision
inductive PrefixTree where
  | leaf
  | fork (skip take : PrefixTree)

def PrefixTree.Evidence (c : WindowCase) (k i : ℕ) : PrefixTree → Prop
  | .leaf => piece c k i = true
  | .fork a b => a.Evidence c (k+1) i ∧ b.Evidence c (k+1) (i+2^k)

theorem PrefixTree.accept {c : WindowCase} {k i : ℕ} (ok : piece c k i = true) :
    PrefixTree.leaf.Evidence c k i := ok

theorem PrefixTree.checked (p : PrefixTree) (c : WindowCase) {k i : ℕ}
    (hi : i < 2^k) (cert : p.Evidence c k i) : piece c k i = true := by
  induction p generalizing k i with
  | leaf => exact cert
  | fork a b left right =>
    apply join_piece c k i hi
    · exact left (by rw [pow_succ]; omega) cert.1
    · exact right (by rw [pow_succ]; omega) cert.2

theorem end_tree (c : WindowCase) (known : SixtyOneDirect.Known c.ends)
    (guard : header c = true) (p : PrefixTree) (e : p.Evidence c 0 0) : SixtyOneDirect.Dead c.state :=
  end_piece c known guard (p.checked c (by decide) e)

end OMA.SixtyOneDivision
namespace OMA.QA487
open OMA.SixtyOneDivision
open OMA.SixtyOneDirect OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.SixtyOneWindow
def s0 := point [191,283,383,487,9343,195071] [] 73 195072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x0 : PLift (Dead s0) := ⟨endWheel 582405222 [23812351,25100287,27747583,36400327,50200573,55350271,71251021,72800653,105295243,285004087,306151423,442802167] emptyKnown (by decide +kernel)⟩
def s1 := point [127,383,487,9343,216211] [1] 66 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1 : PLift (Dead s1) := ⟨endRun 4 (by decide +kernel)⟩
def s2 := point [191,383,9343,275641,780287] [] 76 780288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x2 : PLift (Dead s2) := ⟨endRun 1 (by decide +kernel)⟩
def s3 := point [127,191,383,9343,275641,786431] [] 83 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x3 : PLift (Dead s3) := ⟨endRun 1 (by decide +kernel)⟩
def s4 := point [127,191,383,275641,896927] [] 70 896928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x4 : PLift (Dead s4) := ⟨endRun 3 (by decide +kernel)⟩
def s5 := point [127,191,9343,275641,1568767] [1] 77 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x5 : PLift (Dead s5) := ⟨endRun 2 (by decide +kernel)⟩
def s6 := point [191,9343,275641,2334767] [] 69 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x6 : PLift (Dead s6) := ⟨endRun 1 (by decide +kernel)⟩
def s7 := point [127,191,383,275641,3587711] [] 72 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x7 : PLift (Dead s7) := ⟨endRun 1 (by decide +kernel)⟩
def s8 := point [383,9343,275641,4657343] [] 71 4657344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x8 : PLift (Dead s8) := ⟨endRun 1 (by decide +kernel)⟩
def s9 := point [127,383,9343,275641,9388031] [] 79 9388032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x9 : PLift (Dead s9) := ⟨endRun 1 (by decide +kernel)⟩
def s10 := point [127,191,383,9343,275641] [1] 65 275642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x10 : PLift (Dead s10) := ⟨endNode [780287,786431,896927,1568767,2334767,3587711,4657343,9388031] (addKnown x2.down (addKnown x3.down (addKnown x4.down (addKnown x5.down (addKnown x6.down (addKnown x7.down (addKnown x8.down (addKnown x9.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s11 := point [127,283,383,9343,524287,2232401] [] 86 2232402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x11 : PLift (Dead s11) := ⟨endWheel 9421717470 [8929603,16777183,25100287,27747583,50200573,71436823,294428671,306151423,1177714687,2147483647,4261412863,4710858751] emptyKnown (by decide +kernel)⟩
def s12 := point [283,9343,372067,524287,2334767] [] 89 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x12 : PLift (Dead s12) := ⟨endWide (by decide +kernel)⟩
def s13 := point [127,283,383,9343,372067,3145721] [] 86 3145722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x13 : PLift (Dead s13) := ⟨endWheel 1177714686 [4600447,25100287,27747583,50200573,147214303,201326143,294428671,306151423] emptyKnown (by decide +kernel)⟩
def s14 := point [127,283,383,372067,524287,3587711] [] 92 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x14 : PLift (Dead s14) := ⟨endWheel 2147483646 [4600447,16777183,25100287,27747583,50200573,147214303,294428671,1177714687] emptyKnown (by decide +kernel)⟩
def s15 := point [383,9343,372067,524287,4600447] [1] 92 4600448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x15 : PLift (Dead s15) := ⟨endRun 2 (by decide +kernel)⟩
def s16 := point [127,9343,372067,524287,5202671] [] 89 5202672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x16 : PLift (Dead s16) := ⟨endRun 1 (by decide +kernel)⟩
def s17 := point [127,383,372067,524287,15864413] [] 86 15864414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x17 : PLift (Dead s17) := ⟨endRun 1 (by decide +kernel)⟩
def s18 := point [127,283,383,9343,372067,16777183] [1] 90 16777184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x18 : PLift (Dead s18) := ⟨endRun 1 (by decide +kernel)⟩
def s19 := point [127,283,9343,372067,524287,25100287] [1] 101 25100288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x19 : PLift (Dead s19) := ⟨endRun 1 (by decide +kernel)⟩
def s20 := point [127,9343,372067,524287,27747583] [1] 93 27747584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x20 : PLift (Dead s20) := ⟨endRun 1 (by decide +kernel)⟩
def s21 := point [127,283,383,9343,372067,524287] [1] 85 524288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x21 : PLift (Dead s21) := ⟨endNode [2232401,2334767,3145721,3587711,4600447,5202671,15864413,16777183,25100287,27747583] (addKnown x11.down (addKnown x12.down (addKnown x13.down (addKnown x14.down (addKnown x15.down (addKnown x16.down (addKnown x17.down (addKnown x18.down (addKnown x19.down (addKnown x20.down emptyKnown)))))))))) (by decide +kernel) (by decide +kernel)⟩
def s22 := point [127,9343,372067,579583,1568767] [1] 89 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x22 : PLift (Dead s22) := ⟨endRun 3 (by decide +kernel)⟩
def s23 := point [127,383,9343,579583,2232401] [] 78 2232402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x23 : PLift (Dead s23) := ⟨endWheel 306151422 [4636663,8929603,25100287,50200573,71436823] emptyKnown (by decide +kernel)⟩
def s24 := point [9343,372067,579583,2334767] [] 81 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x24 : PLift (Dead s24) := ⟨endRun 2 (by decide +kernel)⟩
def s25 := point [127,383,372067,579583,3587711] [] 84 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x25 : PLift (Dead s25) := ⟨endRun 2 (by decide +kernel)⟩
def s26 := point [127,383,9343,372067,4636663] [1] 80 4636664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x26 : PLift (Dead s26) := ⟨endRun 1 (by decide +kernel)⟩
def s27 := point [127,383,9343,372067,13909991] [] 80 13909992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x27 : PLift (Dead s27) := ⟨endRun 1 (by decide +kernel)⟩
def s28 := point [127,383,9343,372067,579583] [1] 77 579584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x28 : PLift (Dead s28) := ⟨endNode [1568767,2232401,2334767,3587711,4636663,13909991] (addKnown x22.down (addKnown x23.down (addKnown x24.down (addKnown x25.down (addKnown x26.down (addKnown x27.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s29 := point [283,383,9343,372067,780287] [] 77 780288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x29 : PLift (Dead s29) := ⟨endRun 2 (by decide +kernel)⟩
def s30 := point [127,283,383,9343,372067,786431] [] 84 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x30 : PLift (Dead s30) := ⟨endRun 3 (by decide +kernel)⟩
def s31 := point [383,9343,372067,862583] [] 69 862584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x31 : PLift (Dead s31) := ⟨endRun 2 (by decide +kernel)⟩
def s32 := point [127,283,383,372067,896927] [] 71 896928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x32 : PLift (Dead s32) := ⟨endWheel 50200542 [1568767,3587707,4600447,25100287,27747583] emptyKnown (by decide +kernel)⟩
def s33 := point [127,283,9343,372067,1568767] [1] 78 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x33 : PLift (Dead s33) := ⟨endRun 3 (by decide +kernel)⟩
def s34 := point [127,283,383,9343,2232401] [] 67 2232402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x34 : PLift (Dead s34) := ⟨endRun 1 (by decide +kernel)⟩
def s35 := point [283,9343,372067,2334767] [] 70 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x35 : PLift (Dead s35) := ⟨endRun 1 (by decide +kernel)⟩
def s36 := point [127,283,383,372067,3587711] [] 73 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x36 : PLift (Dead s36) := ⟨endRun 1 (by decide +kernel)⟩
def s37 := point [383,9343,372067,4600447] [1] 73 4600448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x37 : PLift (Dead s37) := ⟨endRun 1 (by decide +kernel)⟩
def s38 := point [127,9343,372067,5202671] [] 70 5202672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x38 : PLift (Dead s38) := ⟨endRun 1 (by decide +kernel)⟩
def s39 := point [127,283,383,9343,372067] [1] 66 372068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x39 : PLift (Dead s39) := ⟨endNode [524287,579583,780287,786431,862583,896927,1568767,2232401,2334767,3587711,4600447,5202671] (addKnown x21.down (addKnown x28.down (addKnown x29.down (addKnown x30.down (addKnown x31.down (addKnown x32.down (addKnown x33.down (addKnown x34.down (addKnown x35.down (addKnown x36.down (addKnown x37.down (addKnown x38.down emptyKnown)))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s40 := point [487,388111,524287,1568767,15864413] [] 100 15864414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x40 : PLift (Dead s40) := ⟨endWide (by decide +kernel)⟩
def s41 := point [487,9343,388111,16777183,50200543,1780482047] [] 130 1780482048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x41 : PLift (Dead s41) := ⟨endWheel 16733159671806 [96773149183,149095743487,261455619871,261456134143,464143497343] emptyKnown (by decide +kernel)⟩
def s42 := point [487,388111,16777183,50200543,2030644991] [] 117 2030644992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x42 : PLift (Dead s42) := ⟨endWheel 16733159671806 [12717621247,25435242493,96773149183,261455619871,261456134143] emptyKnown (by decide +kernel)⟩
def s43 := point [283,16777183,50200543,2147483647,25435242493,149095743487] [1] 171 149095743488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x43 : PLift (Dead s43) := ⟨endRun 2 (by decide +kernel)⟩
def s44 := point [283,487,9343,16777183,50200543,25435242493,206158430111] [] 161 206158430112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x44 : PLift (Dead s44) := ⟨endWheel 16733159671806 [261455619871,261456134143,346563411967,2637130962943,4624505372671] emptyKnown (by decide +kernel)⟩
def s45 := point [283,16777183,50200543,2147483647,25435242493,223643615231] [] 170 223643615232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x45 : PLift (Dead s45) := ⟨endRun 1 (by decide +kernel)⟩
def s46 := point [283,9343,50200543,2147483647,25435242493,261455619871] [1] 161 261455619872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x46 : PLift (Dead s46) := ⟨endRun 3 (by decide +kernel)⟩
def s47 := point [283,9343,16777183,50200543,2147483647,25435242493,261456134143] [1] 185 261456134144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x47 : PLift (Dead s47) := ⟨endRun 3 (by decide +kernel)⟩
def s48 := point [487,16777183,50200543,2147483647,25435242493,346563411967] [1] 173 346563411968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x48 : PLift (Dead s48) := ⟨endRun 2 (by decide +kernel)⟩
def s49 := point [487,16777183,50200543,2147483647,25435242493,519845117951] [] 172 519845117952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x49 : PLift (Dead s49) := ⟨endRun 1 (by decide +kernel)⟩
def s50 := point [283,487,9343,16777183,50200543,2147483647,610445819831] [] 159 610445819832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x50 : PLift (Dead s50) := ⟨endRun 1 (by decide +kernel)⟩
def s51 := point [283,487,9343,16777183,50200543,2147483647,25435242493,824633720831] [] 194 824633720832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x51 : PLift (Dead s51) := ⟨endRun 1 (by decide +kernel)⟩
def s52 := point [283,487,16777183,50200543,2147483647,25435242493,940497174527] [] 181 940497174528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x52 : PLift (Dead s52) := ⟨endRun 1 (by decide +kernel)⟩
def s53 := point [283,9343,16777183,50200543,2147483647,25435242493,1568736804863] [] 186 1568736804864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x53 : PLift (Dead s53) := ⟨endRun 1 (by decide +kernel)⟩
def s54 := point [283,487,9343,16777183,50200543,2147483647,25435242493] [1] 156 25435242494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x54 : PLift (Dead s54) := ⟨endNode [149095743487,206158430111,223643615231,261455619871,261456134143,346563411967,519845117951,610445819831,824633720831,940497174527,1568736804863] (addKnown x43.down (addKnown x44.down (addKnown x45.down (addKnown x46.down (addKnown x47.down (addKnown x48.down (addKnown x49.down (addKnown x50.down (addKnown x51.down (addKnown x52.down (addKnown x53.down emptyKnown))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s55 := point [16777183,2147483647,12717621247,28413507337,149095743487] [1] 171 149095743488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x55 : PLift (Dead s55) := ⟨endRun 3 (by decide +kernel)⟩
def s56 := point [487,9343,16777183,12717621247,28413507337,206158430111] [] 161 206158430112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x56 : PLift (Dead s56) := ⟨endWheel 133865277373950 [261455619871,261456134143,909232234783,16733159671807,33466385170303] emptyKnown (by decide +kernel)⟩
def s57 := point [16777183,2147483647,12717621247,28413507337,223643615231] [] 170 223643615232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x57 : PLift (Dead s57) := ⟨endRun 1 (by decide +kernel)⟩
def s58 := point [9343,2147483647,12717621247,28413507337,261455619871] [1] 161 261455619872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x58 : PLift (Dead s58) := ⟨endRun 2 (by decide +kernel)⟩
def s59 := point [9343,16777183,2147483647,12717621247,28413507337,261456134143] [1] 185 261456134144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x59 : PLift (Dead s59) := ⟨endRun 2 (by decide +kernel)⟩
def s60 := point [487,9343,16777183,2147483647,12717621247,28413507337,824633720831] [] 194 824633720832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x60 : PLift (Dead s60) := ⟨endRun 1 (by decide +kernel)⟩
def s61 := point [487,9343,16777183,2147483647,12717621247,909232234783] [1] 161 909232234784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x61 : PLift (Dead s61) := ⟨endRun 1 (by decide +kernel)⟩
def s62 := point [487,16777183,2147483647,12717621247,28413507337,940497174527] [] 181 940497174528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x62 : PLift (Dead s62) := ⟨endRun 1 (by decide +kernel)⟩
def s63 := point [487,9343,16777183,2147483647,12717621247,28413507337] [1] 156 28413507338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x63 : PLift (Dead s63) := ⟨endNode [149095743487,206158430111,223643615231,261455619871,261456134143,824633720831,909232234783,940497174527] (addKnown x55.down (addKnown x56.down (addKnown x57.down (addKnown x58.down (addKnown x59.down (addKnown x60.down (addKnown x61.down (addKnown x62.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s64 := point [283,487,9343,16777183,2147483647,12717621247,38554017023] [] 163 38554017024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x64 : PLift (Dead s64) := ⟨endWheel 4624505372670 [149095743487,261455619871,261456134143,346563411967,2637130962943] emptyKnown (by decide +kernel)⟩
def s65 := point [283,487,9343,16777183,50200543,2147483647,12717621247,51539607551] [] 189 51539607552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x65 : PLift (Dead s65) := ⟨endWheel 4624505372670 [149095743487,261455619871,261456134143,346563411967,2637130962943] emptyKnown (by decide +kernel)⟩
def s66 := point [283,16777183,50200543,2147483647,12717621247,149095743487] [1] 170 149095743488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x66 : PLift (Dead s66) := ⟨endRun 1 (by decide +kernel)⟩
def s67 := point [283,487,9343,16777183,50200543,12717621247,206158430111] [] 160 206158430112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x67 : PLift (Dead s67) := ⟨endRun 1 (by decide +kernel)⟩
def s68 := point [283,16777183,50200543,2147483647,12717621247,223643615231] [] 169 223643615232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x68 : PLift (Dead s68) := ⟨endRun 1 (by decide +kernel)⟩
def s69 := point [283,9343,50200543,2147483647,12717621247,261455619871] [1] 160 261455619872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x69 : PLift (Dead s69) := ⟨endRun 1 (by decide +kernel)⟩
def s70 := point [283,9343,16777183,50200543,2147483647,12717621247,261456134143] [1] 184 261456134144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x70 : PLift (Dead s70) := ⟨endRun 1 (by decide +kernel)⟩
def s71 := point [487,16777183,50200543,2147483647,12717621247,346563411967] [1] 172 346563411968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x71 : PLift (Dead s71) := ⟨endRun 1 (by decide +kernel)⟩
def s72 := point [283,487,9343,16777183,50200543,2147483647,12717621247] [1] 155 12717621248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x72 : PLift (Dead s72) := ⟨endNode [25435242493,28413507337,38554017023,51539607551,149095743487,206158430111,223643615231,261455619871,261456134143,346563411967] (addKnown x54.down (addKnown x63.down (addKnown x64.down (addKnown x65.down (addKnown x66.down (addKnown x67.down (addKnown x68.down (addKnown x69.down (addKnown x70.down (addKnown x71.down emptyKnown)))))))))) (by decide +kernel) (by decide +kernel)⟩
def s73 := point [283,9343,16777183,50200543,2147483647,18144965471] [] 145 18144965472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x73 : PLift (Dead s73) := ⟨endRun 2 (by decide +kernel)⟩
def s74 := point [487,9343,388111,16777183,2147483647,28413507337] [1] 141 28413507338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x74 : PLift (Dead s74) := ⟨endRun 3 (by decide +kernel)⟩
def s75 := point [283,487,9343,388111,16777183,2147483647,38554017023] [] 148 38554017024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x75 : PLift (Dead s75) := ⟨endRun 1 (by decide +kernel)⟩
def s76 := point [283,487,9343,388111,16777183,50200543,2147483647,51539607551] [] 174 51539607552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x76 : PLift (Dead s76) := ⟨endWide (by decide +kernel)⟩
def s77 := point [283,9343,16777183,50200543,2147483647,96773149183] [1] 149 96773149184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x77 : PLift (Dead s77) := ⟨endRun 1 (by decide +kernel)⟩
def s78 := point [283,388111,16777183,50200543,2147483647,149095743487] [1] 155 149095743488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x78 : PLift (Dead s78) := ⟨endRun 1 (by decide +kernel)⟩
def s79 := point [283,487,9343,388111,16777183,50200543,2147483647] [1] 140 2147483648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x79 : PLift (Dead s79) := ⟨endNode [12717621247,18144965471,28413507337,38554017023,51539607551,96773149183,149095743487] (addKnown x72.down (addKnown x73.down (addKnown x74.down (addKnown x75.down (addKnown x76.down (addKnown x77.down (addKnown x78.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s80 := point [283,16777183,50200543,2329620991,12717621247] [1] 133 12717621248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x80 : PLift (Dead s80) := ⟨endRun 3 (by decide +kernel)⟩
def s81 := point [283,388111,16777183,50200543,27955451891] [] 120 27955451892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x81 : PLift (Dead s81) := ⟨endRun 2 (by decide +kernel)⟩
def s82 := point [388111,16777183,2329620991,28413507337] [1] 119 28413507338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x82 : PLift (Dead s82) := ⟨endRun 1 (by decide +kernel)⟩
def s83 := point [283,388111,16777183,2329620991,38554017023] [] 126 38554017024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x83 : PLift (Dead s83) := ⟨endRun 1 (by decide +kernel)⟩
def s84 := point [283,388111,16777183,50200543,2329620991,51539607551] [] 152 51539607552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x84 : PLift (Dead s84) := ⟨endRun 1 (by decide +kernel)⟩
def s85 := point [283,388111,16777183,50200543,2329620991] [1] 118 2329620992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x85 : PLift (Dead s85) := ⟨endNode [12717621247,27955451891,28413507337,38554017023,51539607551] (addKnown x80.down (addKnown x81.down (addKnown x82.down (addKnown x83.down (addKnown x84.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s86 := point [283,388111,16777183,50200543,3494431487] [] 117 3494431488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x86 : PLift (Dead s86) := ⟨endWide (by decide +kernel)⟩
def s87 := point [487,388111,16777183,50200543,4061289983] [] 118 4061289984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x87 : PLift (Dead s87) := ⟨endWide (by decide +kernel)⟩
def s88 := point [9343,388111,16777183,50200543,6774177791] [] 123 6774177792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x88 : PLift (Dead s88) := ⟨endRun 1 (by decide +kernel)⟩
def s89 := point [283,487,9343,16777183,50200543,12717621247] [1] 124 12717621248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x89 : PLift (Dead s89) := ⟨endRun 1 (by decide +kernel)⟩
def s90 := point [283,9343,16777183,50200543,18144965471] [] 114 18144965472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x90 : PLift (Dead s90) := ⟨endRun 1 (by decide +kernel)⟩
def s91 := point [487,9343,388111,16777183,28413507337] [1] 110 28413507338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x91 : PLift (Dead s91) := ⟨endRun 1 (by decide +kernel)⟩
def s92 := point [283,487,9343,388111,16777183,50200543] [1] 109 50200544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x92 : PLift (Dead s92) := ⟨endNode [1780482047,2030644991,2147483647,2329620991,3494431487,4061289983,6774177791,12717621247,18144965471,28413507337] (addKnown x41.down (addKnown x42.down (addKnown x79.down (addKnown x85.down (addKnown x86.down (addKnown x87.down (addKnown x88.down (addKnown x89.down (addKnown x90.down (addKnown x91.down emptyKnown)))))))))) (by decide +kernel) (by decide +kernel)⟩
def s93 := point [9343,388111,1568767,16777183,52923263] [] 111 52923264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x93 : PLift (Dead s93) := ⟨endRun 2 (by decide +kernel)⟩
def s94 := point [487,9343,388111,1568767,16777183,55640063] [] 120 55640064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x94 : PLift (Dead s94) := ⟨endWheel 29313980160 [794851327,2147483647,2329620991,12717621247,25435242493] emptyKnown (by decide +kernel)⟩
def s95 := point [283,487,9343,388111,1568767,100663097] [] 105 100663098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x95 : PLift (Dead s95) := ⟨endWheel 2147483646 [198712831,306151423,397425661,794851327,878683303] emptyKnown (by decide +kernel)⟩
def s96 := point [9343,388111,1568767,16777183,105846527] [] 112 105846528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x96 : PLift (Dead s96) := ⟨endWheel 1693544430 [198712831,306151423,397425661,423386107,794851327] emptyKnown (by decide +kernel)⟩
def s97 := point [283,487,9343,1568767,16777183,198712831] [1] 113 198712832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x97 : PLift (Dead s97) := ⟨endRun 4 (by decide +kernel)⟩
def s98 := point [487,388111,1568767,16777183,253830623] [] 109 253830624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x98 : PLift (Dead s98) := ⟨endRun 1 (by decide +kernel)⟩
def s99 := point [283,487,388111,1568767,16777183,306151423] [1] 119 306151424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x99 : PLift (Dead s99) := ⟨endRun 1 (by decide +kernel)⟩
def s100 := point [283,487,9343,388111,16777183,602406527] [] 111 602406528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x100 : PLift (Dead s100) := ⟨endRun 1 (by decide +kernel)⟩
def s101 := point [283,487,9343,1568767,16777183,794851327] [1] 115 794851328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x101 : PLift (Dead s101) := ⟨endRun 1 (by decide +kernel)⟩
def s102 := point [283,388111,1568767,16777183,873607871] [] 110 873607872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x102 : PLift (Dead s102) := ⟨endRun 1 (by decide +kernel)⟩
def s103 := point [283,487,9343,388111,1568767,16777183] [1] 104 16777184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x103 : PLift (Dead s103) := ⟨endNode [50200543,52923263,55640063,100663097,105846527,198712831,253830623,306151423,602406527,794851327,873607871] (addKnown x92.down (addKnown x93.down (addKnown x94.down (addKnown x95.down (addKnown x96.down (addKnown x97.down (addKnown x98.down (addKnown x99.down (addKnown x100.down (addKnown x101.down (addKnown x102.down emptyKnown))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s104 := point [283,487,9343,524287,1568767,18629327] [] 103 18629328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x104 : PLift (Dead s104) := ⟨endWheel 28413507336 [50200543,306151423,2147483647,2329620991,8170488607] emptyKnown (by decide +kernel)⟩
def s105 := point [388111,524287,36400327,50200543,55640063] [] 123 55640064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x105 : PLift (Dead s105) := ⟨endWheel 56975424510 [72800653,198712831,397425661,582405223,794851327,2147483647,12717621247,25435242493] emptyKnown (by decide +kernel)⟩
def s106 := point [283,388111,524287,50200543,72800653] [1] 108 72800654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x106 : PLift (Dead s106) := ⟨endRun 5 (by decide +kernel)⟩
def s107 := point [283,524287,36400327,50200543,198712831] [1] 116 198712832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x107 : PLift (Dead s107) := ⟨endRun 2 (by decide +kernel)⟩
def s108 := point [283,388111,524287,50200543,218401961] [] 108 218401962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x108 : PLift (Dead s108) := ⟨endRun 1 (by decide +kernel)⟩
def s109 := point [283,388111,524287,36400327,50200543] [1] 107 50200544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x109 : PLift (Dead s109) := ⟨endNode [55640063,72800653,198712831,218401961] (addKnown x105.down (addKnown x106.down (addKnown x107.down (addKnown x108.down emptyKnown)))) (by decide +kernel) (by decide +kernel)⟩
def s110 := point [388111,524287,1568767,36400327,55640063] [] 118 55640064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x110 : PLift (Dead s110) := ⟨endWheel 2147483646 [72800653,198712831,397425661,582405223,794851327] emptyKnown (by decide +kernel)⟩
def s111 := point [283,388111,524287,1568767,72800653] [1] 103 72800654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x111 : PLift (Dead s111) := ⟨endRun 1 (by decide +kernel)⟩
def s112 := point [283,524287,1568767,36400327,198712831] [1] 111 198712832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x112 : PLift (Dead s112) := ⟨endRun 1 (by decide +kernel)⟩
def s113 := point [283,388111,524287,1568767,218401961] [] 103 218401962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x113 : PLift (Dead s113) := ⟨endRun 1 (by decide +kernel)⟩
def s114 := point [283,388111,524287,1568767,36400327] [1] 102 36400328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x114 : PLift (Dead s114) := ⟨endNode [50200543,55640063,72800653,198712831,218401961] (addKnown x109.down (addKnown x110.down (addKnown x111.down (addKnown x112.down (addKnown x113.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s115 := point [283,487,9343,388111,524287,50200543] [1] 104 50200544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x115 : PLift (Dead s115) := ⟨endRun 2 (by decide +kernel)⟩
def s116 := point [9343,388111,524287,1568767,52923263] [] 106 52923264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x116 : PLift (Dead s116) := ⟨endRun 1 (by decide +kernel)⟩
def s117 := point [487,9343,388111,524287,1568767,55640063] [] 115 55640064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x117 : PLift (Dead s117) := ⟨endRun 1 (by decide +kernel)⟩
def s118 := point [9343,388111,524287,1568767,105846527] [] 107 105846528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x118 : PLift (Dead s118) := ⟨endRun 1 (by decide +kernel)⟩
def s119 := point [283,487,9343,524287,1568767,198712831] [1] 108 198712832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x119 : PLift (Dead s119) := ⟨endRun 1 (by decide +kernel)⟩
def s120 := point [283,487,9343,388111,524287,1568767] [1] 99 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x120 : PLift (Dead s120) := ⟨endNode [15864413,16777183,18629327,36400327,50200543,52923263,55640063,105846527,198712831] (addKnown x40.down (addKnown x103.down (addKnown x104.down (addKnown x114.down (addKnown x115.down (addKnown x116.down (addKnown x117.down (addKnown x118.down (addKnown x119.down emptyKnown))))))))) (by decide +kernel) (by decide +kernel)⟩
def s121 := point [283,383,487,9343,3104887,3145721] [] 91 3145722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x121 : PLift (Dead s121) := ⟨endWheel 2147483646 [25100287,27747583,36400327,50200573,72800653,201326143,306151423,582405223] emptyKnown (by decide +kernel)⟩
def s122 := point [283,383,487,524287,3104887,3587711] [] 97 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x122 : PLift (Dead s122) := ⟨endWheel 6988861026 [16777183,25100287,27747583,50200573,2147483647] emptyKnown (by decide +kernel)⟩
def s123 := point [487,9343,524287,3104887,5202671] [] 94 5202672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x123 : PLift (Dead s123) := ⟨endWheel 332970942 [6209773,16777183,36400327,72800653,306151423] emptyKnown (by decide +kernel)⟩
def s124 := point [383,487,524287,6209773,15864413] [] 92 15864414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x124 : PLift (Dead s124) := ⟨endWheel 24447679536 [16777183,25100287,50200573,2147483647,8170488607] emptyKnown (by decide +kernel)⟩
def s125 := point [283,6209773,16777183,25100287,36400327] [1] 115 36400328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x125 : PLift (Dead s125) := ⟨endRun 3 (by decide +kernel)⟩
def s126 := point [283,487,9343,6209773,16777183,50200573] [1] 113 50200574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x126 : PLift (Dead s126) := ⟨endRun 2 (by decide +kernel)⟩
def s127 := point [9343,6209773,16777183,25100287,52923263] [] 119 52923264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x127 : PLift (Dead s127) := ⟨endRun 1 (by decide +kernel)⟩
def s128 := point [487,9343,6209773,16777183,25100287,55640063] [] 128 55640064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x128 : PLift (Dead s128) := ⟨endRun 1 (by decide +kernel)⟩
def s129 := point [283,487,9343,6209773,25100287,100663097] [] 113 100663098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x129 : PLift (Dead s129) := ⟨endRun 1 (by decide +kernel)⟩
def s130 := point [9343,6209773,16777183,25100287,105846527] [] 120 105846528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x130 : PLift (Dead s130) := ⟨endRun 1 (by decide +kernel)⟩
def s131 := point [283,487,9343,6209773,16777183,25100287] [1] 112 25100288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x131 : PLift (Dead s131) := ⟨endNode [36400327,50200573,52923263,55640063,100663097,105846527] (addKnown x125.down (addKnown x126.down (addKnown x127.down (addKnown x128.down (addKnown x129.down (addKnown x130.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s132 := point [487,9343,6209773,16777183,27747583] [1] 104 27747584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x132 : PLift (Dead s132) := ⟨endRun 2 (by decide +kernel)⟩
def s133 := point [283,9343,6209773,16777183,35812031] [] 102 35812032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x133 : PLift (Dead s133) := ⟨endRun 1 (by decide +kernel)⟩
def s134 := point [283,383,6209773,16777183,36400327] [1] 99 36400328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x134 : PLift (Dead s134) := ⟨endRun 1 (by decide +kernel)⟩
def s135 := point [283,487,6209773,16777183,42940427] [] 98 42940428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x135 : PLift (Dead s135) := ⟨endRun 1 (by decide +kernel)⟩
def s136 := point [383,9343,6209773,16777183,52923263] [] 103 52923264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x136 : PLift (Dead s136) := ⟨endRun 1 (by decide +kernel)⟩
def s137 := point [383,487,9343,6209773,16777183,55640063] [] 112 55640064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x137 : PLift (Dead s137) := ⟨endRun 1 (by decide +kernel)⟩
def s138 := point [283,383,487,9343,6209773,100663097] [] 97 100663098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x138 : PLift (Dead s138) := ⟨endRun 1 (by decide +kernel)⟩
def s139 := point [283,383,487,9343,6209773,16777183] [1] 96 16777184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x139 : PLift (Dead s139) := ⟨endNode [25100287,27747583,35812031,36400327,42940427,52923263,55640063,100663097] (addKnown x131.down (addKnown x132.down (addKnown x133.down (addKnown x134.down (addKnown x135.down (addKnown x136.down (addKnown x137.down (addKnown x138.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s140 := point [283,487,9343,524287,6209773,25100287] [1] 107 25100288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x140 : PLift (Dead s140) := ⟨endRun 2 (by decide +kernel)⟩
def s141 := point [487,9343,524287,6209773,27747583] [1] 99 27747584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x141 : PLift (Dead s141) := ⟨endRun 2 (by decide +kernel)⟩
def s142 := point [283,9343,524287,6209773,35812031] [] 97 35812032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x142 : PLift (Dead s142) := ⟨endRun 1 (by decide +kernel)⟩
def s143 := point [283,383,524287,6209773,36400327] [1] 94 36400328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x143 : PLift (Dead s143) := ⟨endRun 1 (by decide +kernel)⟩
def s144 := point [283,487,524287,6209773,42940427] [] 93 42940428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x144 : PLift (Dead s144) := ⟨endRun 1 (by decide +kernel)⟩
def s145 := point [383,9343,524287,6209773,52923263] [] 98 52923264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x145 : PLift (Dead s145) := ⟨endRun 1 (by decide +kernel)⟩
def s146 := point [383,487,9343,524287,6209773,55640063] [] 107 55640064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x146 : PLift (Dead s146) := ⟨endRun 1 (by decide +kernel)⟩
def s147 := point [283,383,487,9343,524287,6209773] [1] 91 6209774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x147 : PLift (Dead s147) := ⟨endNode [15864413,16777183,25100287,27747583,35812031,36400327,42940427,52923263,55640063] (addKnown x124.down (addKnown x139.down (addKnown x140.down (addKnown x141.down (addKnown x142.down (addKnown x143.down (addKnown x144.down (addKnown x145.down (addKnown x146.down emptyKnown))))))))) (by decide +kernel) (by decide +kernel)⟩
def s148 := point [383,487,524287,3104887,15864413] [] 91 15864414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x148 : PLift (Dead s148) := ⟨endWide (by decide +kernel)⟩
def s149 := point [283,383,487,9343,3104887,16777183] [1] 95 16777184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x149 : PLift (Dead s149) := ⟨endRun 2 (by decide +kernel)⟩
def s150 := point [283,487,9343,524287,3104887,25100287] [1] 106 25100288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x150 : PLift (Dead s150) := ⟨endRun 1 (by decide +kernel)⟩
def s151 := point [487,9343,524287,3104887,27747583] [1] 98 27747584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x151 : PLift (Dead s151) := ⟨endRun 1 (by decide +kernel)⟩
def s152 := point [283,9343,524287,3104887,35812031] [] 96 35812032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x152 : PLift (Dead s152) := ⟨endRun 1 (by decide +kernel)⟩
def s153 := point [283,383,524287,3104887,36400327] [1] 93 36400328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x153 : PLift (Dead s153) := ⟨endRun 1 (by decide +kernel)⟩
def s154 := point [283,487,524287,3104887,42940427] [] 92 42940428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x154 : PLift (Dead s154) := ⟨endRun 1 (by decide +kernel)⟩
def s155 := point [283,383,487,9343,524287,3104887] [1] 90 3104888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x155 : PLift (Dead s155) := ⟨endNode [3145721,3587711,5202671,6209773,15864413,16777183,25100287,27747583,35812031,36400327,42940427] (addKnown x121.down (addKnown x122.down (addKnown x123.down (addKnown x147.down (addKnown x148.down (addKnown x149.down (addKnown x150.down (addKnown x151.down (addKnown x152.down (addKnown x153.down (addKnown x154.down emptyKnown))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s156 := point [283,383,487,9343,388111,3145721] [] 88 3145722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x156 : PLift (Dead s156) := ⟨endRun 1 (by decide +kernel)⟩
def s157 := point [283,383,487,388111,524287,3587711] [] 94 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x157 : PLift (Dead s157) := ⟨endRun 1 (by decide +kernel)⟩
def s158 := point [487,9343,388111,524287,5202671] [] 91 5202672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x158 : PLift (Dead s158) := ⟨endRun 1 (by decide +kernel)⟩
def s159 := point [383,487,388111,524287,15864413] [] 88 15864414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x159 : PLift (Dead s159) := ⟨endRun 1 (by decide +kernel)⟩
def s160 := point [283,383,487,9343,388111,16777183] [1] 92 16777184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x160 : PLift (Dead s160) := ⟨endRun 1 (by decide +kernel)⟩
def s161 := point [283,383,487,9343,524287,18629327] [] 91 18629328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x161 : PLift (Dead s161) := ⟨endRun 1 (by decide +kernel)⟩
def s162 := point [283,383,487,9343,388111,524287] [1] 87 524288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x162 : PLift (Dead s162) := ⟨endNode [1568767,3104887,3145721,3587711,5202671,15864413,16777183,18629327] (addKnown x120.down (addKnown x155.down (addKnown x156.down (addKnown x157.down (addKnown x158.down (addKnown x159.down (addKnown x160.down (addKnown x161.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s163 := point [487,9343,388111,1568767,27819977] [] 95 27819978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x163 : PLift (Dead s163) := ⟨endWheel 2329620990 [198712831,306151423,397425661,794851327,2147483647] emptyKnown (by decide +kernel)⟩
def s164 := point [1568767,4636663,72800653,198712831] [1] 107 198712832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x164 : PLift (Dead s164) := ⟨endRun 2 (by decide +kernel)⟩
def s165 := point [388111,1568767,72800653,222559823] [] 102 222559824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x165 : PLift (Dead s165) := ⟨endWheel 14585680560126 [2147483647,12717621247,25435242493,205621428223,2385531797503] emptyKnown (by decide +kernel)⟩
def s166 := point [388111,1568767,582405223,593492863] [1] 108 593492864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x166 : PLift (Dead s166) := ⟨endRun 4 (by decide +kernel)⟩
def s167 := point [388111,4636663,582405223,602406527] [] 108 602406528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x167 : PLift (Dead s167) := ⟨endRun 3 (by decide +kernel)⟩
def s168 := point [1568767,4636663,582405223,794851327] [1] 112 794851328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x168 : PLift (Dead s168) := ⟨endRun 2 (by decide +kernel)⟩
def s169 := point [388111,1568767,4636663,582405223,2147483647] [1] 132 2147483648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x169 : PLift (Dead s169) := ⟨endRun 1 (by decide +kernel)⟩
def s170 := point [388111,1568767,4636663,582405223] [1] 101 582405224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x170 : PLift (Dead s170) := ⟨endNode [593492863,602406527,794851327,2147483647] (addKnown x166.down (addKnown x167.down (addKnown x168.down (addKnown x169.down emptyKnown)))) (by decide +kernel) (by decide +kernel)⟩
def s171 := point [388111,1568767,72800653,593492863] [1] 105 593492864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x171 : PLift (Dead s171) := ⟨endRun 4 (by decide +kernel)⟩
def s172 := point [388111,4636663,72800653,602406527] [] 105 602406528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x172 : PLift (Dead s172) := ⟨endWide (by decide +kernel)⟩
def s173 := point [1568767,4636663,72800653,794851327] [1] 109 794851328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x173 : PLift (Dead s173) := ⟨endRun 1 (by decide +kernel)⟩
def s174 := point [388111,1568767,4636663,72800653,2147483647] [1] 129 2147483648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x174 : PLift (Dead s174) := ⟨endRun 1 (by decide +kernel)⟩
def s175 := point [388111,1568767,4636663,72800653] [1] 98 72800654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x175 : PLift (Dead s175) := ⟨endNode [198712831,222559823,582405223,593492863,602406527,794851327,2147483647] (addKnown x164.down (addKnown x165.down (addKnown x170.down (addKnown x171.down (addKnown x172.down (addKnown x173.down (addKnown x174.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s176 := point [1568767,4636663,198712831,218401961] [] 107 218401962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x176 : PLift (Dead s176) := ⟨endWheel 3255711014910 [397425661,593492863,873607843,2147483647,205621428223] emptyKnown (by decide +kernel)⟩
def s177 := point [1568767,36400327,198712831,222559823] [] 110 222559824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x177 : PLift (Dead s177) := ⟨endWide (by decide +kernel)⟩
def s178 := point [1568767,4636663,36400327,397425661] [1] 107 397425662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x178 : PLift (Dead s178) := ⟨endRun 3 (by decide +kernel)⟩
def s179 := point [1568767,36400327,198712831,593492863] [1] 113 593492864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x179 : PLift (Dead s179) := ⟨endRun 1 (by decide +kernel)⟩
def s180 := point [4636663,36400327,198712831,602406527] [] 113 602406528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x180 : PLift (Dead s180) := ⟨endRun 1 (by decide +kernel)⟩
def s181 := point [1568767,4636663,36400327,198712831] [1] 106 198712832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x181 : PLift (Dead s181) := ⟨endNode [218401961,222559823,397425661,593492863,602406527] (addKnown x176.down (addKnown x177.down (addKnown x178.down (addKnown x179.down (addKnown x180.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s182 := point [388111,1568767,4636663,218401961] [] 98 218401962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x182 : PLift (Dead s182) := ⟨endRun 1 (by decide +kernel)⟩
def s183 := point [388111,1568767,36400327,222559823] [] 101 222559824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x183 : PLift (Dead s183) := ⟨endRun 1 (by decide +kernel)⟩
def s184 := point [388111,1568767,36400327,593492863] [1] 104 593492864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x184 : PLift (Dead s184) := ⟨endRun 1 (by decide +kernel)⟩
def s185 := point [388111,4636663,36400327,602406527] [] 104 602406528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x185 : PLift (Dead s185) := ⟨endRun 1 (by decide +kernel)⟩
def s186 := point [388111,1568767,4636663,36400327] [1] 97 36400328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x186 : PLift (Dead s186) := ⟨endNode [72800653,198712831,218401961,222559823,593492863,602406527] (addKnown x175.down (addKnown x181.down (addKnown x182.down (addKnown x183.down (addKnown x184.down (addKnown x185.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s187 := point [487,9343,388111,4636663,50200543] [1] 99 50200544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x187 : PLift (Dead s187) := ⟨endRun 5 (by decide +kernel)⟩
def s188 := point [487,9343,1568767,4636663,198712831] [1] 103 198712832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x188 : PLift (Dead s188) := ⟨endRun 1 (by decide +kernel)⟩
def s189 := point [487,9343,388111,1568767,222559823] [] 98 222559824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x189 : PLift (Dead s189) := ⟨endRun 1 (by decide +kernel)⟩
def s190 := point [487,388111,1568767,4636663,306151423] [1] 109 306151424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x190 : PLift (Dead s190) := ⟨endRun 1 (by decide +kernel)⟩
def s191 := point [487,9343,388111,1568767,4636663] [1] 94 4636664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x191 : PLift (Dead s191) := ⟨endNode [27819977,36400327,50200543,198712831,222559823,306151423] (addKnown x163.down (addKnown x186.down (addKnown x187.down (addKnown x188.down (addKnown x189.down (addKnown x190.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s192 := point [487,9343,388111,1568767,13909991] [] 94 13909992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x192 : PLift (Dead s192) := ⟨endWide (by decide +kernel)⟩
def s193 := point [487,9343,579583,1568767,18629327] [] 95 18629328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x193 : PLift (Dead s193) := ⟨endWide (by decide +kernel)⟩
def s194 := point [487,9343,388111,1568767,27819983] [] 95 27819984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x194 : PLift (Dead s194) := ⟨endRun 1 (by decide +kernel)⟩
def s195 := point [388111,579583,1568767,36400327] [1] 94 36400328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x195 : PLift (Dead s195) := ⟨endRun 1 (by decide +kernel)⟩
def s196 := point [487,9343,388111,579583,50200543] [1] 96 50200544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x196 : PLift (Dead s196) := ⟨endRun 1 (by decide +kernel)⟩
def s197 := point [487,9343,388111,579583,1568767] [1] 91 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x197 : PLift (Dead s197) := ⟨endNode [4636663,13909991,18629327,27819983,36400327,50200543] (addKnown x191.down (addKnown x192.down (addKnown x193.down (addKnown x194.down (addKnown x195.down (addKnown x196.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s198 := point [383,487,579583,3104887,3587711] [] 89 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x198 : PLift (Dead s198) := ⟨endWheel 1186985982 [4636663,6209773,25100287,50200573,593492863] emptyKnown (by decide +kernel)⟩
def s199 := point [383,487,9343,4636663,6209773] [1] 86 6209774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x199 : PLift (Dead s199) := ⟨endRun 5 (by decide +kernel)⟩
def s200 := point [487,9343,3104887,4636663,25100287] [1] 101 25100288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x200 : PLift (Dead s200) := ⟨endRun 1 (by decide +kernel)⟩
def s201 := point [383,487,9343,3104887,27819977] [] 86 27819978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x201 : PLift (Dead s201) := ⟨endRun 1 (by decide +kernel)⟩
def s202 := point [9343,3104887,4636663,35812031] [] 91 35812032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x202 : PLift (Dead s202) := ⟨endRun 1 (by decide +kernel)⟩
def s203 := point [383,3104887,4636663,36400327] [1] 88 36400328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x203 : PLift (Dead s203) := ⟨endRun 1 (by decide +kernel)⟩
def s204 := point [487,3104887,4636663,42940427] [] 87 42940428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x204 : PLift (Dead s204) := ⟨endRun 1 (by decide +kernel)⟩
def s205 := point [383,487,9343,3104887,4636663] [1] 85 4636664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x205 : PLift (Dead s205) := ⟨endNode [6209773,25100287,27819977,35812031,36400327,42940427] (addKnown x199.down (addKnown x200.down (addKnown x201.down (addKnown x202.down (addKnown x203.down (addKnown x204.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s206 := point [383,487,9343,579583,6209773] [1] 83 6209774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x206 : PLift (Dead s206) := ⟨endRun 2 (by decide +kernel)⟩
def s207 := point [383,487,9343,3104887,13909991] [] 85 13909992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x207 : PLift (Dead s207) := ⟨endRun 1 (by decide +kernel)⟩
def s208 := point [487,9343,579583,3104887,25100287] [1] 98 25100288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x208 : PLift (Dead s208) := ⟨endRun 1 (by decide +kernel)⟩
def s209 := point [383,487,9343,579583,3104887] [1] 82 3104888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x209 : PLift (Dead s209) := ⟨endNode [3587711,4636663,6209773,13909991,25100287] (addKnown x198.down (addKnown x205.down (addKnown x206.down (addKnown x207.down (addKnown x208.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s210 := point [383,487,388111,579583,3587711] [] 86 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x210 : PLift (Dead s210) := ⟨endWide (by decide +kernel)⟩
def s211 := point [383,487,9343,388111,4636663] [1] 82 4636664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x211 : PLift (Dead s211) := ⟨endRun 1 (by decide +kernel)⟩
def s212 := point [383,487,9343,388111,13909991] [] 82 13909992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x212 : PLift (Dead s212) := ⟨endRun 1 (by decide +kernel)⟩
def s213 := point [383,487,9343,388111,579583] [1] 79 579584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x213 : PLift (Dead s213) := ⟨endNode [1568767,3104887,3587711,4636663,13909991] (addKnown x197.down (addKnown x209.down (addKnown x210.down (addKnown x211.down (addKnown x212.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s214 := point [283,383,487,9343,776221,786431] [] 87 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x214 : PLift (Dead s214) := ⟨endWheel 12717604830 [25100287,27747583,36400327,50200573,72800653,99356287,306151423,397425151,582405223,2147483647,2329620991,3179401207] emptyKnown (by decide +kernel)⟩
def s215 := point [283,383,487,776221,896927] [] 74 896928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x215 : PLift (Dead s215) := ⟨endWide (by decide +kernel)⟩
def s216 := point [383,9343,776221,1102567] [1] 72 1102568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x216 : PLift (Dead s216) := ⟨endRun 3 (by decide +kernel)⟩
def s217 := point [283,487,9343,776221,1568767] [1] 81 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x217 : PLift (Dead s217) := ⟨endRun 2 (by decide +kernel)⟩
def s218 := point [283,383,487,776221,3587711] [] 76 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x218 : PLift (Dead s218) := ⟨endRun 1 (by decide +kernel)⟩
def s219 := point [487,9343,776221,5202671] [] 73 5202672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x219 : PLift (Dead s219) := ⟨endRun 1 (by decide +kernel)⟩
def s220 := point [283,383,487,9343,776221] [1] 69 776222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x220 : PLift (Dead s220) := ⟨endNode [786431,896927,1102567,1568767,3587711,5202671] (addKnown x214.down (addKnown x215.down (addKnown x216.down (addKnown x217.down (addKnown x218.down (addKnown x219.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s221 := point [283,383,487,9343,388111,786431] [] 86 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x221 : PLift (Dead s221) := ⟨endWheel 27747582 [1102567,1568767,3104887,6209773,25100287] emptyKnown (by decide +kernel)⟩
def s222 := point [283,383,487,388111,896927] [] 73 896928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x222 : PLift (Dead s222) := ⟨endWheel 25100286 [1102567,1568767,3104887,3587707,6209773] emptyKnown (by decide +kernel)⟩
def s223 := point [383,9343,388111,1102567] [1] 71 1102568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x223 : PLift (Dead s223) := ⟨endRun 5 (by decide +kernel)⟩
def s224 := point [283,487,9343,388111,1568767] [1] 80 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x224 : PLift (Dead s224) := ⟨endRun 3 (by decide +kernel)⟩
def s225 := point [283,383,487,9343,3104887] [1] 71 3104888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x225 : PLift (Dead s225) := ⟨endRun 1 (by decide +kernel)⟩
def s226 := point [283,383,487,388111,3587711] [] 75 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x226 : PLift (Dead s226) := ⟨endRun 1 (by decide +kernel)⟩
def s227 := point [487,9343,388111,5202671] [] 72 5202672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x227 : PLift (Dead s227) := ⟨endRun 1 (by decide +kernel)⟩
def s228 := point [283,383,487,9343,388111] [1] 68 388112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x228 : PLift (Dead s228) := ⟨endNode [524287,579583,776221,786431,896927,1102567,1568767,3104887,3587711,5202671] (addKnown x162.down (addKnown x213.down (addKnown x220.down (addKnown x221.down (addKnown x222.down (addKnown x223.down (addKnown x224.down (addKnown x225.down (addKnown x226.down (addKnown x227.down emptyKnown)))))))))) (by decide +kernel) (by decide +kernel)⟩
def s229 := point [191,383,487,9343,524287,579583,780287] [] 105 780288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x229 : PLift (Dead s229) := ⟨endWheel 35453918496 [4636663,16777183,23812351,25100287,36400327,50200573,71251021,72800653,199753471,285004087,306151423,582405223,593492863,597699841,1186985983,1523990527,2147483647,2329620991,3476231323,8170488607,9120130783,24447679537,27809849827,27809850583] emptyKnown (by decide +kernel)⟩
def s230 := point [127,191,524287,786431,4636663,25100287,72800653] [] 135 2147483647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x230 : PLift (Dead s230) := ⟨endWheel 6562697510910 [2147483647,4261412863,75373593727,306825908287,307626641407,410168594431,906857096191,2385531797503] emptyKnown (by decide +kernel)⟩
def s231 := point [127,191,383,487,9343,524287,579583,786431] [] 112 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x231 : PLift (Dead s231) := ⟨endWheel 2147483646 [4636663,16777183,23812351,25100287,36400327,50200573,71251021,72800653,94752667,99356671,285004087,306151423,582405223,593492863,1186985983,1189175167,1523990527] (addKnown x230.down emptyKnown) (by decide +kernel)⟩
def s232 := point [127,191,383,487,524287,579583,896927] [] 99 896928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x232 : PLift (Dead s232) := ⟨endWheel 1186985982 [3587707,4636663,16777183,23812351,25100287,50200573,71251021,94752667,99356671,114806623,285004087,593492863] emptyKnown (by decide +kernel)⟩
def s233 := point [191,487,9343,579583,1048573,2334767] [] 99 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x233 : PLift (Dead s233) := ⟨endRun 2 (by decide +kernel)⟩
def s234 := point [127,191,383,487,579583,1048573,3587711] [] 102 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x234 : PLift (Dead s234) := ⟨endWheel 94752666 [4636663,23812351,25100287,50200573,71251021] emptyKnown (by decide +kernel)⟩
def s235 := point [383,487,9343,1048573,4636663,4657343] [] 104 4657344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x235 : PLift (Dead s235) := ⟨endWheel 149034966 [18629371,25100287,36400327,50200573,72800653] emptyKnown (by decide +kernel)⟩
def s236 := point [127,191,383,487,9343,4636663,6291437] [] 99 6291438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x236 : PLift (Dead s236) := ⟨endWheel 72800652 [23812351,25100287,36400327,50200573,71251021] emptyKnown (by decide +kernel)⟩
def s237 := point [127,383,9343,1048573,4636663,8929631] [] 103 8929632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x237 : PLift (Dead s237) := ⟨endRun 1 (by decide +kernel)⟩
def s238 := point [127,383,487,9343,1048573,4636663,9388031] [] 112 9388032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x238 : PLift (Dead s238) := ⟨endWide (by decide +kernel)⟩
def s239 := point [127,383,487,1048573,4636663,10707077] [] 99 10707078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x239 : PLift (Dead s239) := ⟨endRun 1 (by decide +kernel)⟩
def s240 := point [127,383,9343,1048573,4636663,23812351] [1] 106 23812352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x240 : PLift (Dead s240) := ⟨endRun 2 (by decide +kernel)⟩
def s241 := point [127,191,487,9343,1048573,4636663,25100287] [1] 114 25100288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x241 : PLift (Dead s241) := ⟨endRun 2 (by decide +kernel)⟩
def s242 := point [127,191,383,487,9343,1048573,27819977] [] 99 27819978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x242 : PLift (Dead s242) := ⟨endRun 1 (by decide +kernel)⟩
def s243 := point [127,191,9343,1048573,4636663,35812031] [] 104 35812032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x243 : PLift (Dead s243) := ⟨endRun 1 (by decide +kernel)⟩
def s244 := point [127,191,383,1048573,4636663,36400327] [1] 101 36400328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x244 : PLift (Dead s244) := ⟨endRun 1 (by decide +kernel)⟩
def s245 := point [383,487,9343,1048573,4636663,37258751] [] 107 37258752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x245 : PLift (Dead s245) := ⟨endRun 1 (by decide +kernel)⟩
def s246 := point [191,487,9343,1048573,4636663,37356287] [] 106 37356288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x246 : PLift (Dead s246) := ⟨endRun 1 (by decide +kernel)⟩
def s247 := point [127,191,487,1048573,4636663,42940427] [] 100 42940428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x247 : PLift (Dead s247) := ⟨endRun 1 (by decide +kernel)⟩
def s248 := point [191,383,487,9343,1048573,4636663,49938431] [] 115 49938432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x248 : PLift (Dead s248) := ⟨endRun 1 (by decide +kernel)⟩
def s249 := point [127,191,383,487,9343,1048573,4636663] [1] 98 4636664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x249 : PLift (Dead s249) := ⟨endNode [4657343,6291437,8929631,9388031,10707077,23812351,25100287,27819977,35812031,36400327,37258751,37356287,42940427,49938431] (addKnown x235.down (addKnown x236.down (addKnown x237.down (addKnown x238.down (addKnown x239.down (addKnown x240.down (addKnown x241.down (addKnown x242.down (addKnown x243.down (addKnown x244.down (addKnown x245.down (addKnown x246.down (addKnown x247.down (addKnown x248.down emptyKnown)))))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s250 := point [383,487,9343,579583,1048573,4657343] [] 101 4657344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x250 : PLift (Dead s250) := ⟨endRun 1 (by decide +kernel)⟩
def s251 := point [127,191,383,487,9343,579583,6291437] [] 96 6291438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x251 : PLift (Dead s251) := ⟨endRun 1 (by decide +kernel)⟩
def s252 := point [127,383,9343,579583,1048573,8929631] [] 100 8929632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x252 : PLift (Dead s252) := ⟨endRun 1 (by decide +kernel)⟩
def s253 := point [127,383,487,9343,579583,1048573,9388031] [] 109 9388032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x253 : PLift (Dead s253) := ⟨endRun 1 (by decide +kernel)⟩
def s254 := point [127,383,487,579583,1048573,10707077] [] 96 10707078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x254 : PLift (Dead s254) := ⟨endRun 1 (by decide +kernel)⟩
def s255 := point [127,191,383,487,9343,1048573,13909991] [] 98 13909992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x255 : PLift (Dead s255) := ⟨endRun 1 (by decide +kernel)⟩
def s256 := point [127,383,9343,579583,1048573,23812351] [1] 103 23812352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x256 : PLift (Dead s256) := ⟨endRun 1 (by decide +kernel)⟩
def s257 := point [127,191,487,9343,579583,1048573,25100287] [1] 111 25100288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x257 : PLift (Dead s257) := ⟨endRun 1 (by decide +kernel)⟩
def s258 := point [127,191,383,487,9343,1048573,27819983] [] 99 27819984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x258 : PLift (Dead s258) := ⟨endRun 1 (by decide +kernel)⟩
def s259 := point [127,191,383,487,9343,579583,1048573] [1] 95 1048574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x259 : PLift (Dead s259) := ⟨endNode [2334767,3587711,4636663,4657343,6291437,8929631,9388031,10707077,13909991,23812351,25100287,27819983] (addKnown x233.down (addKnown x234.down (addKnown x249.down (addKnown x250.down (addKnown x251.down (addKnown x252.down (addKnown x253.down (addKnown x254.down (addKnown x255.down (addKnown x256.down (addKnown x257.down (addKnown x258.down emptyKnown)))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s260 := point [127,191,487,9343,579583,1568767,3145721] [] 107 3145722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x260 : PLift (Dead s260) := ⟨endWheel 99356670 [4636663,23812351,36400327,50200543,72800653] emptyKnown (by decide +kernel)⟩
def s261 := point [127,191,487,524287,579583,1568767,3587711] [] 113 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x261 : PLift (Dead s261) := ⟨endWheel 593492862 [4636663,16777183,23812351,50200543,99356671] emptyKnown (by decide +kernel)⟩
def s262 := point [127,191,487,9343,524287,1568767,4636663] [1] 109 4636664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x262 : PLift (Dead s262) := ⟨endRun 2 (by decide +kernel)⟩
def s263 := point [487,9343,524287,579583,1568767,4657343] [] 112 4657344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x263 : PLift (Dead s263) := ⟨endRun 1 (by decide +kernel)⟩
def s264 := point [127,9343,524287,579583,1568767,8929631] [] 111 8929632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x264 : PLift (Dead s264) := ⟨endRun 1 (by decide +kernel)⟩
def s265 := point [127,487,9343,524287,579583,1568767,9388031] [] 120 9388032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x265 : PLift (Dead s265) := ⟨endRun 1 (by decide +kernel)⟩
def s266 := point [127,487,524287,579583,1568767,10707077] [] 107 10707078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x266 : PLift (Dead s266) := ⟨endRun 1 (by decide +kernel)⟩
def s267 := point [127,191,487,9343,524287,1568767,13909991] [] 109 13909992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x267 : PLift (Dead s267) := ⟨endRun 1 (by decide +kernel)⟩
def s268 := point [127,191,487,9343,579583,1568767,16777183] [1] 111 16777184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x268 : PLift (Dead s268) := ⟨endRun 1 (by decide +kernel)⟩
def s269 := point [127,191,487,9343,524287,579583,1568767] [1] 106 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x269 : PLift (Dead s269) := ⟨endNode [3145721,3587711,4636663,4657343,8929631,9388031,10707077,13909991,16777183] (addKnown x260.down (addKnown x261.down (addKnown x262.down (addKnown x263.down (addKnown x264.down (addKnown x265.down (addKnown x266.down (addKnown x267.down (addKnown x268.down emptyKnown))))))))) (by decide +kernel) (by decide +kernel)⟩
def s270 := point [191,487,9343,524287,579583,2334767] [] 98 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x270 : PLift (Dead s270) := ⟨endWide (by decide +kernel)⟩
def s271 := point [127,191,383,487,9343,579583,3145721] [] 95 3145722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x271 : PLift (Dead s271) := ⟨endWide (by decide +kernel)⟩
def s272 := point [127,191,383,487,524287,579583,3587711] [] 101 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x272 : PLift (Dead s272) := ⟨endWide (by decide +kernel)⟩
def s273 := point [127,191,383,487,9343,524287,4636663] [1] 97 4636664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x273 : PLift (Dead s273) := ⟨endRun 2 (by decide +kernel)⟩
def s274 := point [383,487,9343,524287,579583,4657343] [] 100 4657344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x274 : PLift (Dead s274) := ⟨endRun 1 (by decide +kernel)⟩
def s275 := point [127,383,9343,524287,579583,8929631] [] 99 8929632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x275 : PLift (Dead s275) := ⟨endRun 1 (by decide +kernel)⟩
def s276 := point [127,383,487,9343,524287,579583,9388031] [] 108 9388032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x276 : PLift (Dead s276) := ⟨endRun 1 (by decide +kernel)⟩
def s277 := point [127,383,487,524287,579583,10707077] [] 95 10707078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x277 : PLift (Dead s277) := ⟨endRun 1 (by decide +kernel)⟩
def s278 := point [127,191,383,487,9343,524287,579583] [1] 94 579584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x278 : PLift (Dead s278) := ⟨endNode [780287,786431,896927,1048573,1568767,2334767,3145721,3587711,4636663,4657343,8929631,9388031,10707077] (addKnown x229.down (addKnown x231.down (addKnown x232.down (addKnown x259.down (addKnown x269.down (addKnown x270.down (addKnown x271.down (addKnown x272.down (addKnown x273.down (addKnown x274.down (addKnown x275.down (addKnown x276.down (addKnown x277.down emptyKnown))))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s279 := point [283,383,487,9343,524287,582167] [] 86 582168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x279 : PLift (Dead s279) := ⟨endWheel 50200572 [1048573,1102567,1568767,16777183,25100287,27747583,36400327,50200543] emptyKnown (by decide +kernel)⟩
def s280 := point [191,283,383,487,9343,524287,780287] [] 94 780288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x280 : PLift (Dead s280) := ⟨endWheel 25100286 [1048573,1102567,1568767,16777183,23812351] emptyKnown (by decide +kernel)⟩
def s281 := point [127,191,283,383,487,9343,524287,786431] [] 101 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x281 : PLift (Dead s281) := ⟨endWheel 36400326 [1048573,1102567,1568767,4600447,16777183,23812351,25100287,27747583] emptyKnown (by decide +kernel)⟩
def s282 := point [191,383,487,9343,524287,862583] [] 86 862584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x282 : PLift (Dead s282) := ⟨endRun 3 (by decide +kernel)⟩
def s283 := point [127,191,1048573,1102567,3587707,25100287] [] 110 147214303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x283 : PLift (Dead s283) := ⟨endWheel 55349496273456 [306825908287,427919483503,470247931903,933148239871,8796067856383,9248975895127,18353489051647,31645498750951] emptyKnown (by decide +kernel)⟩
def s284 := point [127,191,283,383,487,524287,896927] [] 88 896928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x284 : PLift (Dead s284) := ⟨endWheel 147214302 [1048573,1102567,1568767,3587707,4600447,16777183,23812351,25100287,27747583,50200543,50200573,55350271,71251021,94752667,99356671,105295243,114806623] (addKnown x283.down emptyKnown) (by decide +kernel)⟩
def s285 := point [127,191,383,9343,1048573,1102567] [1] 87 1102568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x285 : PLift (Dead s285) := ⟨endRun 3 (by decide +kernel)⟩
def s286 := point [127,383,487,9343,1048573,1297271] [] 87 1297272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x286 : PLift (Dead s286) := ⟨endWide (by decide +kernel)⟩
def s287 := point [127,191,283,487,9343,1048573,1568767] [1] 96 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x287 : PLift (Dead s287) := ⟨endRun 3 (by decide +kernel)⟩
def s288 := point [191,283,487,9343,1048573,2334767] [] 88 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x288 : PLift (Dead s288) := ⟨endRun 1 (by decide +kernel)⟩
def s289 := point [127,191,283,383,487,1048573,3587711] [] 91 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x289 : PLift (Dead s289) := ⟨endRun 1 (by decide +kernel)⟩
def s290 := point [191,383,487,9343,1048573,4600447] [1] 91 4600448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x290 : PLift (Dead s290) := ⟨endRun 1 (by decide +kernel)⟩
def s291 := point [283,383,487,9343,1048573,4657343] [] 90 4657344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x291 : PLift (Dead s291) := ⟨endRun 1 (by decide +kernel)⟩
def s292 := point [127,191,487,9343,1048573,5202671] [] 88 5202672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x292 : PLift (Dead s292) := ⟨endRun 1 (by decide +kernel)⟩
def s293 := point [127,191,283,383,487,9343,6291437] [] 85 6291438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x293 : PLift (Dead s293) := ⟨endRun 1 (by decide +kernel)⟩
def s294 := point [127,191,283,383,487,9343,1048573] [1] 84 1048574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x294 : PLift (Dead s294) := ⟨endNode [1102567,1297271,1568767,2334767,3587711,4600447,4657343,5202671,6291437] (addKnown x285.down (addKnown x286.down (addKnown x287.down (addKnown x288.down (addKnown x289.down (addKnown x290.down (addKnown x291.down (addKnown x292.down (addKnown x293.down emptyKnown))))))))) (by decide +kernel) (by decide +kernel)⟩
def s295 := point [127,191,383,9343,524287,1102567] [1] 86 1102568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x295 : PLift (Dead s295) := ⟨endRun 3 (by decide +kernel)⟩
def s296 := point [127,383,487,9343,524287,1297271] [] 86 1297272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x296 : PLift (Dead s296) := ⟨endWide (by decide +kernel)⟩
def s297 := point [127,191,283,487,9343,524287,1568767] [1] 95 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x297 : PLift (Dead s297) := ⟨endRun 2 (by decide +kernel)⟩
def s298 := point [191,283,487,9343,524287,2334767] [] 87 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x298 : PLift (Dead s298) := ⟨endRun 1 (by decide +kernel)⟩
def s299 := point [127,191,283,383,487,9343,3145721] [] 84 3145722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x299 : PLift (Dead s299) := ⟨endRun 1 (by decide +kernel)⟩
def s300 := point [127,191,283,383,487,524287,3587711] [] 90 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x300 : PLift (Dead s300) := ⟨endRun 1 (by decide +kernel)⟩
def s301 := point [191,383,487,9343,524287,4600447] [1] 90 4600448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x301 : PLift (Dead s301) := ⟨endRun 1 (by decide +kernel)⟩
def s302 := point [283,383,487,9343,524287,4657343] [] 89 4657344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x302 : PLift (Dead s302) := ⟨endRun 1 (by decide +kernel)⟩
def s303 := point [127,191,487,9343,524287,5202671] [] 87 5202672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x303 : PLift (Dead s303) := ⟨endRun 1 (by decide +kernel)⟩
def s304 := point [127,191,283,383,487,9343,524287] [1] 83 524288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x304 : PLift (Dead s304) := ⟨endNode [579583,582167,780287,786431,862583,896927,1048573,1102567,1297271,1568767,2334767,3145721,3587711,4600447,4657343,5202671] (addKnown x278.down (addKnown x279.down (addKnown x280.down (addKnown x281.down (addKnown x282.down (addKnown x284.down (addKnown x294.down (addKnown x295.down (addKnown x296.down (addKnown x297.down (addKnown x298.down (addKnown x299.down (addKnown x300.down (addKnown x301.down (addKnown x302.down (addKnown x303.down emptyKnown)))))))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s305 := point [383,487,9343,579583,582167] [] 78 582168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x305 : PLift (Dead s305) := ⟨endRun 2 (by decide +kernel)⟩
def s306 := point [191,383,487,9343,579583,780287] [] 86 780288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x306 : PLift (Dead s306) := ⟨endWide (by decide +kernel)⟩
def s307 := point [127,191,383,487,9343,579583,786431] [] 93 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x307 : PLift (Dead s307) := ⟨endWide (by decide +kernel)⟩
def s308 := point [127,191,383,487,579583,896927] [] 80 896928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x308 : PLift (Dead s308) := ⟨endWheel 50200542 [1568767,3587707,4636663,23812351,25100287] emptyKnown (by decide +kernel)⟩
def s309 := point [127,191,487,9343,579583,1568767] [1] 87 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x309 : PLift (Dead s309) := ⟨endRun 1 (by decide +kernel)⟩
def s310 := point [191,487,9343,579583,2334767] [] 79 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x310 : PLift (Dead s310) := ⟨endRun 1 (by decide +kernel)⟩
def s311 := point [127,191,383,487,579583,3587711] [] 82 3587712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x311 : PLift (Dead s311) := ⟨endRun 1 (by decide +kernel)⟩
def s312 := point [127,191,383,487,9343,4636663] [1] 78 4636664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x312 : PLift (Dead s312) := ⟨endRun 1 (by decide +kernel)⟩
def s313 := point [383,487,9343,579583,4657343] [] 81 4657344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x313 : PLift (Dead s313) := ⟨endRun 1 (by decide +kernel)⟩
def s314 := point [127,191,383,487,9343,579583] [1] 75 579584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x314 : PLift (Dead s314) := ⟨endNode [582167,780287,786431,896927,1568767,2334767,3587711,4636663,4657343] (addKnown x305.down (addKnown x306.down (addKnown x307.down (addKnown x308.down (addKnown x309.down (addKnown x310.down (addKnown x311.down (addKnown x312.down (addKnown x313.down emptyKnown))))))))) (by decide +kernel) (by decide +kernel)⟩
def s315 := point [283,383,487,9343,582167] [] 67 582168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x315 : PLift (Dead s315) := ⟨endRun 2 (by decide +kernel)⟩
def s316 := point [191,283,383,487,9343,780287] [] 75 780288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x316 : PLift (Dead s316) := ⟨endRun 2 (by decide +kernel)⟩
def s317 := point [127,191,283,383,487,9343,786431] [] 82 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x317 : PLift (Dead s317) := ⟨endRun 3 (by decide +kernel)⟩
def s318 := point [191,383,487,9343,862583] [] 67 862584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x318 : PLift (Dead s318) := ⟨endRun 1 (by decide +kernel)⟩
def s319 := point [127,191,283,383,487,896927] [] 69 896928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x319 : PLift (Dead s319) := ⟨endWheel 25100286 [1102567,1568767,3587707,4600447,23812351] emptyKnown (by decide +kernel)⟩
def s320 := point [127,191,383,9343,1102567] [1] 67 1102568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x320 : PLift (Dead s320) := ⟨endRun 2 (by decide +kernel)⟩
def s321 := point [127,383,487,9343,1297271] [] 67 1297272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x321 : PLift (Dead s321) := ⟨endRun 1 (by decide +kernel)⟩
def s322 := point [127,191,283,487,9343,1568767] [1] 76 1568768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x322 : PLift (Dead s322) := ⟨endRun 1 (by decide +kernel)⟩
def s323 := point [191,283,487,9343,2334767] [] 68 2334768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x323 : PLift (Dead s323) := ⟨endRun 1 (by decide +kernel)⟩
def s324 := point [127,191,283,383,487,9343] [1] 64 9344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x324 : PLift (Dead s324) := ⟨endNode [195071,216211,275641,372067,388111,524287,579583,582167,780287,786431,862583,896927,1102567,1297271,1568767,2334767] (addKnown x0.down (addKnown x1.down (addKnown x10.down (addKnown x39.down (addKnown x228.down (addKnown x304.down (addKnown x314.down (addKnown x315.down (addKnown x316.down (addKnown x317.down (addKnown x318.down (addKnown x319.down (addKnown x320.down (addKnown x321.down (addKnown x322.down (addKnown x323.down emptyKnown)))))))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s325 := point [127,191,283,15583,28031,98047,524287] [] 96 579583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x325 : PLift (Dead s325) := ⟨endWheel 796926006 [4600447,8819977,14239747,16777183,28703743,55350271,56958991,74907907,99356671,99615751,113917981,126924367,147214303,253848733,294428671,442802167,459259903] emptyKnown (by decide +kernel)⟩
def s326 := point [127,191,283,15583,28031,98047] [] 77 579583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x326 : PLift (Dead s326) := ⟨endWheel 28703742 [579583,1793983,1994623,4600447,4636663,8819977,14239747,14351863] emptyKnown (by decide +kernel)⟩
def s327 := point [127,383,15583,28031,131071,216211] [] 88 579583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x327 : PLift (Dead s327) := ⟨endWheel 12851249406 [14239747,25100287,27675007,28703743,33292033,50200573,55350013,56958991,67108351,95492623,113917981,200800771,459259903,536866807,911343847,1374191743,1527881983,1747228291,2147483647,4261412863,6425624671,7290750721,8522760703,12127563247] emptyKnown (by decide +kernel)⟩
def s328 := point [283,383,15583,28031,131071,388111,524287] [] 109 579583
def w328 : WindowCase := ⟨s328,125641055820,[4194271,8819977,16777183,25100287,27747583,28703743,33554167,50200573,67108351,95492623,126924367,198712831,200800771,253848733,397425661,459259903,536866807,794851327,878683303,1073733343,1374191743,1527881983,1747228291,2147483647,4992106981,6425624671,9031657471,9984213961,12717621247,12851249407,13977826327,15705131977,25435242493,27955652671,51404997367,58785265663,62820527911,64985275903,68718952447,102809993731,102809994751,113654104063],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h328 : PLift (header w328=true) := ⟨by decide +kernel⟩
private def t328 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g328 : PLift (t328.Evidence w328 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x328 : PLift (Dead s328) := ⟨end_tree w328 emptyKnown h328.down t328 g328.down⟩
def s329 := point [283,383,15583,28031,131071,388111] [] 90 579583
def w329 : WindowCase := ⟨s329,28117856670,[579583,776221,1568767,1793983,1994623,3104887,4194271,4636663,6209773,8819977,14351863,25100287,27747583,28703743,33554167,50200543,50200573,67108351,95492623,99356287,126924367,198712831,200800771,253848733,255311743,397425151,397425661,459259903,536866807,593492863,794851327,878683303,1073733343,1186985983,1312175911,1374191743,1527881983,1747228291,2147483647,3179401207,4084987903,4992106981,6425624671,9031657471,9984213961,10497405031,10993527823,12717604831,12717621247,12851249407,13977826327,15705131977,20994814591,25435242493,27955652671],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h329 : PLift (header w329=true) := ⟨by decide +kernel⟩
private def t329 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g329 : PLift (t329.Evidence w329 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x329 : PLift (Dead s329) := ⟨end_tree w329 emptyKnown h329.down t329 g329.down⟩
def s330 := point [127,191,1994623,4636663,16777183,25100287,28703743,1073733343,2147483647] [] 201 8522758417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x330 : PLift (Dead s330) := ⟨endWheel 906857096190 [29163002887,58785265663,75373593727,306825908287,518793463807] emptyKnown (by decide +kernel)⟩
def s331 := point [4636663,16777183,25100287,28703743,1073733343,4261412863,6095567887] [] 199 8522758417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x331 : PLift (Dead s331) := ⟨endRun 3 (by decide +kernel)⟩
def s332 := point [127,191,283,383,15583,28031,131071,524287] [] 105 579583
def w332 : WindowCase := ⟨s332,8522758416,[579583,1048573,1568767,1793983,1994623,4194271,4600447,4636663,8819977,14239747,14351863,16777183,25100287,27747583,28703743,33292033,33554167,50200543,50200573,55350271,56958991,67108351,95492623,99356671,113917981,126924367,147214303,200800771,253848733,255311743,294428671,442802167,459259903,536866807,593492863,911343847,1073733343,1177714687,1186985983,1189175167,1312175911,1374191743,1527881983,1747228291,2147477503,2147483647,2603853001,3204439087,4084987903,4261412863,4710858751,4992106981,6095567887,6425624671,7290750721],[s330,s331]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h332 : PLift (header w332=true) := ⟨by decide +kernel⟩
private def t332 : PrefixTree := (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g332 : PLift (t332.Evidence w332 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),⟨⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩⟩
def x332 : PLift (Dead s332) := ⟨end_tree w332 (addKnown x330.down (addKnown x331.down emptyKnown)) h332.down t332 g332.down⟩
def s333 := point [127,191,283,383,15583,28031,131071] [] 86 579583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x333 : PLift (Dead s333) := ⟨endWheel 4600446 [579583,1568767,1793983,1994623,4194271] emptyKnown (by decide +kernel)⟩
def s334 := point [127,383,15583,28031,216211,524287] [] 90 579583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x334 : PLift (Dead s334) := ⟨endWheel 3459372 [1048573,1568767,1729687,1793983,1994623] emptyKnown (by decide +kernel)⟩
def s335 := point [283,383,15583,28031,388111,524287] [] 92 579583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x335 : PLift (Dead s335) := ⟨endWheel 1994622 [579583,776221,1048573,1568767,1793983] emptyKnown (by decide +kernel)⟩
def s336 := point [127,191,283,383,15583,28031] [] 69 28032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x336 : PLift (Dead s336) := ⟨endWheel 579582 [98047,131071,216211,388111,524287] (addKnown x325.down (addKnown x326.down (addKnown x327.down (addKnown x328.down (addKnown x329.down (addKnown x332.down (addKnown x333.down (addKnown x334.down (addKnown x335.down emptyKnown))))))))) (by decide +kernel)⟩
def s337 := point [127,15583,98047,131071,1048573,10577407,600817663] [] 136 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x337 : PLift (Dead s337) := ⟨endWheel 48891724830 [2147477503,2147483647,4261412863,4806541303,8522760703] emptyKnown (by decide +kernel)⟩
def s338 := point [127,15583,36671,98047,131071,1048573,10577407] [] 122 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x338 : PLift (Dead s338) := ⟨endWheel 8522760702 [2147477503,2147483647,2285776771,4261412863,4571553541] emptyKnown (by decide +kernel)⟩
def s339 := point [283,15583,98047,1048573,18628867,38273023,536866807] [] 146 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x339 : PLift (Dead s339) := ⟨endWheel 822475495446 [2147477503,2147483647,9031657471,21662531017,48891724831] emptyKnown (by decide +kernel)⟩
def s340 := point [73,36671,98047,4600447,16777183,33554167,255311743] [] 146 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x340 : PLift (Dead s340) := ⟨endWheel 4898908380 [671665261,916151167,1073733343,1832302333,2147483647] emptyKnown (by decide +kernel)⟩
def s341 := point [73,98047,1994623,4600447,16777183,33554167,600817663] [] 153 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x341 : PLift (Dead s341) := ⟨endWheel 4084987902 [671665261,916151167,1073733343,1832302333,2147483647] emptyKnown (by decide +kernel)⟩
def s342 := point [73,36671,98047,1994623,4600447,16777183,33554167] [] 139 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x342 : PLift (Dead s342) := ⟨endWheel 4084987902 [671665261,916151167,1073733343,1832302333,2147483647] emptyKnown (by decide +kernel)⟩
def s343 := point [98047,1994623,4194271,16777183,38273023,147214303,600817663] [] 174 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x343 : PLift (Dead s343) := ⟨endWheel 8366055225342 [2147483647,4084987903,4806541303,137437872127,1564534410247] emptyKnown (by decide +kernel)⟩
def s344 := point [127,15583,579583,1048573,1173463,1568767,4194271,38273023] [] 157 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x344 : PLift (Dead s344) := ⟨endWheel 272729643006 [2147477503,2147483647,4261412863,137437872127,205621428223] emptyKnown (by decide +kernel)⟩
def s345 := point [73,127,15583,579583,1048573,1173463,4194271,50200543] [] 143 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x345 : PLift (Dead s345) := ⟨endWheel 7329279276 [612366631,1186985983,2147477503,2147483647,4261412863] emptyKnown (by decide +kernel)⟩
def s346 := point [127,15583,131071,1048573,1173463,38273023,50200543,593492863] [] 167 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x346 : PLift (Dead s346) := ⟨endWheel 68718952446 [2147477503,2147483647,4261412863,8522760703,12750937921] emptyKnown (by decide +kernel)⟩
def s347 := point [127,579583,1048573,1173463,4194271,57260023,255311743] [] 151 607576063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x347 : PLift (Dead s347) := ⟨endWheel 137437872126 [1186985983,2147477503,2147483647,4261412863,32679903103] emptyKnown (by decide +kernel)⟩
def s348 := point [73,127,283,383,15583,36671] [] 68 36672
def w348 : WindowCase := ⟨s348,607576062,[71881,74167,98047,131071,146683,149503,524287,579583,1048573,1173463,1568767,1994623,4194271,4600447,4636663,7157503,8819977,10577407,10828381,14203171,16777183,18628867,18775423,21154813,25100287,27747583,33292033,33554167,36803071,37257481,38273023,41511571,50200543,50200573,57260023,67108351,75353671,95492623,99615751,110121691,147214303,151895047,169238527,200800771,255311743,294428671,303792127,338474791,338477053,346508191,454501471,536866807,582430207,593492863,600817663],[s337,s338,s339,s340,s341,s342,s343,s344,s345,s346,s347]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h348 : PLift (header w348=true) := ⟨by decide +kernel⟩
private def t348 : PrefixTree := (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g348 : PLift (t348.Evidence w348 0 0) := ⟨⟨⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩
def x348 : PLift (Dead s348) := ⟨end_tree w348 (addKnown x337.down (addKnown x338.down (addKnown x339.down (addKnown x340.down (addKnown x341.down (addKnown x342.down (addKnown x343.down (addKnown x344.down (addKnown x345.down (addKnown x346.down (addKnown x347.down emptyKnown))))))))))) h348.down t348 g348.down⟩
def s349 := point [15583,36767,149503,388111,579583,16777183,33554167] [] 142 346508191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x349 : PLift (Dead s349) := ⟨endWheel 25435242492 [794851327,1073733343,1186985983,2147483647,12717621247] emptyKnown (by decide +kernel)⟩
def s350 := point [73,127,191,283,15583,36767] [] 67 36768
def w350 : WindowCase := ⟨s350,346508190,[71881,74167,131071,149503,216211,223087,388111,524287,579583,776221,892351,1048573,1729687,1994623,3104887,3459373,4194271,4600447,4636663,6209773,8819977,10577407,10828381,16777183,21154813,27675007,32570701,33292033,33554167,36803071,38273023,55350013,55350271,56663587,57110527,67108351,75353671,99356287,99356671,113327173,114220543,114220927,126267223,126267241,147214303,151895047,169238527,198712831,226656823,255311743,260565607,294428671,303792127,338474791,338477053],[s349]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h350 : PLift (header w350=true) := ⟨by decide +kernel⟩
private def t350 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g350 : PLift (t350.Evidence w350 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x350 : PLift (Dead s350) := ⟨end_tree w350 (addKnown x349.down emptyKnown) h350.down t350 g350.down⟩
def s351 := point [191,283,98047,149503,1994623,3121087,4194271,16777183] [] 147 149422087
def w351 : WindowCase := ⟨s351,8366055225342,[255311743,338474791,2147483647,4084987903,6095567887,10831193311,12191135773,29240394751,32679903103,137437872127,195058172383,226714714111,346598187007,452233021951,467846316031,469066260511,612026434177,820332299263,938132521021,1254122061823,1386392743807,1560465378943,1560465379327,1564534410247,1813717712887,2068757928703,2772785487613,3281348559871,3450091424041,4183027597183,5016478380097,7235728351231],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h351 : PLift (header w351=true) := ⟨by decide +kernel⟩
private def t351 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g351 : PLift (t351.Evidence w351 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x351 : PLift (Dead s351) := ⟨end_tree w351 emptyKnown h351.down t351 g351.down⟩
def s352 := point [191,98047,149503,1994623,3121087,4636663,33554167] [] 140 149422087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x352 : PLift (Dead s352) := ⟨endWheel 12191135772 [593492863,1073733343,2147483647,4084987903,6095567887] emptyKnown (by decide +kernel)⟩
def s353 := point [73,191,283,383,15583,48767] [] 69 48768
def w353 : WindowCase := ⟨s353,149422086,[98047,131071,149503,216211,223087,524287,579583,892351,1048573,1568767,1729687,1994623,3121087,3459373,4194271,4636663,7157503,8819977,10577407,16777183,18628993,21154813,25100287,27675007,27747583,32570701,33554167,38273023,50200543,50200573,55204243,55350013,55350271,57110527,57260023,67108351,74907907,95492623,114220543,114220927,126267223,126267241],[s351,s352]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h353 : PLift (header w353=true) := ⟨by decide +kernel⟩
private def t353 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g353 : PLift (t353.Evidence w353 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x353 : PLift (Dead s353) := ⟨end_tree w353 (addKnown x351.down (addKnown x352.down emptyKnown)) h353.down t353 g353.down⟩
def s354 := point [73,191,383,71881,93497] [] 64 93498
def w354 : WindowCase := ⟨s354,5468332290,[98047,131071,149503,223087,373987,524287,892351,1048573,1568767,4194271,5983807,7157503,11967583,16777183,25100287,32570701,33554167,35715853,36803071,38273023,50200543,50200573,54602101,57110527,57260023,67108351,74907907,109204201,110121691,114220543,114220927,191481343,200800771,260565607,536866807,612366631,878673343,913764343,916151167,916159927,1044995437,1073733343,1224734431,1396956031,1832302333,2147477503,2147483647,2793912061,3204439087,3523894111,3655073791,3664641901,4571617087,4898908381,4898937727],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h354 : PLift (header w354=true) := ⟨by decide +kernel⟩
private def t354 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g354 : PLift (t354.Evidence w354 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x354 : PLift (Dead s354) := ⟨end_tree w354 emptyKnown h354.down t354 g354.down⟩
def s355 := point [191,15583,71881,98047,131071,149503] [1] 99 149504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x355 : PLift (Dead s355) := ⟨endRun 4 (by decide +kernel)⟩
def s356 := point [15583,71881,98047,131071,223087] [1] 92 223088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x356 : PLift (Dead s356) := ⟨endRun 3 (by decide +kernel)⟩
def s357 := point [73,191,15583,71881,98047,131071,524287] [1] 107 524288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x357 : PLift (Dead s357) := ⟨endRun 2 (by decide +kernel)⟩
def s358 := point [73,191,15583,71881,98047,131071,786431] [] 106 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x358 : PLift (Dead s358) := ⟨endRun 1 (by decide +kernel)⟩
def s359 := point [73,191,15583,98047,131071,862571] [] 90 862572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x359 : PLift (Dead s359) := ⟨endRun 1 (by decide +kernel)⟩
def s360 := point [15583,71881,98047,131071,892351] [1] 94 892352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x360 : PLift (Dead s360) := ⟨endRun 1 (by decide +kernel)⟩
def s361 := point [73,191,15583,71881,98047,131071] [1] 88 131072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x361 : PLift (Dead s361) := ⟨endNode [149503,223087,524287,786431,862571,892351] (addKnown x355.down (addKnown x356.down (addKnown x357.down (addKnown x358.down (addKnown x359.down (addKnown x360.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s362 := point [191,15583,71881,98047,149503] [1] 82 149504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x362 : PLift (Dead s362) := ⟨endRun 2 (by decide +kernel)⟩
def s363 := point [15583,71881,98047,223087] [1] 75 223088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x363 : PLift (Dead s363) := ⟨endRun 1 (by decide +kernel)⟩
def s364 := point [73,191,15583,71881,98047,524287] [1] 90 524288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x364 : PLift (Dead s364) := ⟨endRun 1 (by decide +kernel)⟩
def s365 := point [73,191,15583,71881,98047] [1] 71 98048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x365 : PLift (Dead s365) := ⟨endNode [131071,149503,223087,524287] (addKnown x361.down (addKnown x362.down (addKnown x363.down (addKnown x364.down emptyKnown)))) (by decide +kernel) (by decide +kernel)⟩
def s366 := point [73,191,383,15583,71881,131071] [1] 80 131072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x366 : PLift (Dead s366) := ⟨endRun 2 (by decide +kernel)⟩
def s367 := point [191,383,15583,71881,149503] [1] 74 149504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x367 : PLift (Dead s367) := ⟨endRun 1 (by decide +kernel)⟩
def s368 := point [383,15583,71881,223087] [1] 67 223088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x368 : PLift (Dead s368) := ⟨endRun 1 (by decide +kernel)⟩
def s369 := point [191,15583,71881,335507] [] 65 335508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x369 : PLift (Dead s369) := ⟨endRun 1 (by decide +kernel)⟩
def s370 := point [73,191,383,15583,71881] [1] 63 71882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x370 : PLift (Dead s370) := ⟨endNode [93497,98047,131071,149503,223087,335507] (addKnown x354.down (addKnown x365.down (addKnown x366.down (addKnown x367.down (addKnown x368.down (addKnown x369.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s371 := point [191,283,383,74167,93497] [] 66 93498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x371 : PLift (Dead s371) := ⟨endWheel 56663586 [98047,131071,216211,373987,524287,579583,1048573,1568767,1729687,3459373,4194271,4636663,5983807,11967583,16777183,25100287,27675007,27747583,33554167,35715853,50200543,50200573,55350013,55350271] emptyKnown (by decide +kernel)⟩
def s372 := point [15583,74167,98047,131071,216211] [1] 92 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x372 : PLift (Dead s372) := ⟨endRun 3 (by decide +kernel)⟩
def s373 := point [191,283,15583,98047,131071,445001] [] 91 445002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x373 : PLift (Dead s373) := ⟨endWide (by decide +kernel)⟩
def s374 := point [191,283,15583,74167,98047,131071,524287] [1] 109 524288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x374 : PLift (Dead s374) := ⟨endRun 3 (by decide +kernel)⟩
def s375 := point [191,15583,74167,98047,131071,579583] [1] 101 579584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x375 : PLift (Dead s375) := ⟨endRun 1 (by decide +kernel)⟩
def s376 := point [191,283,15583,74167,98047,131071,786431] [] 108 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x376 : PLift (Dead s376) := ⟨endRun 1 (by decide +kernel)⟩
def s377 := point [191,283,15583,98047,131071,890003] [] 92 890004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x377 : PLift (Dead s377) := ⟨endRun 1 (by decide +kernel)⟩
def s378 := point [191,283,15583,74167,98047,131071] [1] 90 131072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x378 : PLift (Dead s378) := ⟨endNode [216211,445001,524287,579583,786431,890003] (addKnown x372.down (addKnown x373.down (addKnown x374.down (addKnown x375.down (addKnown x376.down (addKnown x377.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s379 := point [15583,74167,98047,216211] [1] 75 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x379 : PLift (Dead s379) := ⟨endRun 1 (by decide +kernel)⟩
def s380 := point [191,283,15583,98047,445001] [] 74 445002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x380 : PLift (Dead s380) := ⟨endRun 1 (by decide +kernel)⟩
def s381 := point [191,283,15583,74167,98047,524287] [1] 92 524288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x381 : PLift (Dead s381) := ⟨endRun 1 (by decide +kernel)⟩
def s382 := point [191,15583,74167,98047,579583] [1] 84 579584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x382 : PLift (Dead s382) := ⟨endRun 1 (by decide +kernel)⟩
def s383 := point [191,283,15583,74167,98047] [1] 73 98048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x383 : PLift (Dead s383) := ⟨endNode [131071,216211,445001,524287,579583] (addKnown x378.down (addKnown x379.down (addKnown x380.down (addKnown x381.down (addKnown x382.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s384 := point [191,283,383,15583,74167,131071] [1] 82 131072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x384 : PLift (Dead s384) := ⟨endRun 2 (by decide +kernel)⟩
def s385 := point [383,15583,74167,216211] [1] 67 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x385 : PLift (Dead s385) := ⟨endRun 1 (by decide +kernel)⟩
def s386 := point [191,283,383,15583,445001] [] 66 445002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x386 : PLift (Dead s386) := ⟨endRun 1 (by decide +kernel)⟩
def s387 := point [191,283,383,15583,74167] [1] 65 74168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x387 : PLift (Dead s387) := ⟨endNode [93497,98047,131071,216211,445001] (addKnown x371.down (addKnown x383.down (addKnown x384.down (addKnown x385.down (addKnown x386.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s388 := point [73,127,191,283,383,93497] [] 63 93498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x388 : PLift (Dead s388) := ⟨endWheel 1568766 [98047,131071,149503,216211,223087,373987,388111,524287,579583,776221,892351,1048573] emptyKnown (by decide +kernel)⟩
def s389 := point [127,191,15583,98047,123953] [] 71 123954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x389 : PLift (Dead s389) := ⟨endWheel 1994622 [131071,388111,524287,776221,1048573] emptyKnown (by decide +kernel)⟩
def s390 := point [191,283,15583,98047,131071,149503,195071] [] 107 195072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x390 : PLift (Dead s390) := ⟨endWheel 1994622 [216211,524287,579583,1048573,1729687] emptyKnown (by decide +kernel)⟩
def s391 := point [127,15583,98047,131071,149503,216211] [1] 100 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x391 : PLift (Dead s391) := ⟨endRun 2 (by decide +kernel)⟩
def s392 := point [283,15583,98047,131071,149503,388111] [1] 102 388112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x392 : PLift (Dead s392) := ⟨endRun 2 (by decide +kernel)⟩
def s393 := point [127,191,283,15583,98047,131071,149503,524287] [1] 117 524288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x393 : PLift (Dead s393) := ⟨endRun 3 (by decide +kernel)⟩
def s394 := point [127,191,15583,98047,131071,149503,579583] [1] 109 579584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x394 : PLift (Dead s394) := ⟨endRun 1 (by decide +kernel)⟩
def s395 := point [283,15583,98047,131071,149503,582167] [] 101 582168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x395 : PLift (Dead s395) := ⟨endRun 1 (by decide +kernel)⟩
def s396 := point [191,283,15583,98047,131071,149503,780287] [] 109 780288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x396 : PLift (Dead s396) := ⟨endRun 1 (by decide +kernel)⟩
def s397 := point [127,191,283,15583,98047,131071,149503,786431] [] 116 786432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x397 : PLift (Dead s397) := ⟨endRun 1 (by decide +kernel)⟩
def s398 := point [127,191,283,15583,98047,131071,149503] [1] 98 149504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x398 : PLift (Dead s398) := ⟨endNode [195071,216211,388111,524287,579583,582167,780287,786431] (addKnown x390.down (addKnown x391.down (addKnown x392.down (addKnown x393.down (addKnown x394.down (addKnown x395.down (addKnown x396.down (addKnown x397.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s399 := point [73,191,283,15583,98047,131071,195071] [] 96 195072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x399 : PLift (Dead s399) := ⟨endWheel 1048572 [216211,223087,524287,579583,892351] emptyKnown (by decide +kernel)⟩
def s400 := point [73,127,15583,98047,131071,216211] [1] 89 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x400 : PLift (Dead s400) := ⟨endRun 1 (by decide +kernel)⟩
def s401 := point [127,283,15583,98047,131071,223087] [1] 91 223088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x401 : PLift (Dead s401) := ⟨endRun 1 (by decide +kernel)⟩
def s402 := point [73,283,15583,98047,131071,388111] [1] 91 388112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x402 : PLift (Dead s402) := ⟨endRun 1 (by decide +kernel)⟩
def s403 := point [73,127,191,283,15583,98047,131071,524287] [1] 106 524288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x403 : PLift (Dead s403) := ⟨endRun 1 (by decide +kernel)⟩
def s404 := point [73,127,191,15583,98047,131071,579583] [1] 98 579584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x404 : PLift (Dead s404) := ⟨endRun 1 (by decide +kernel)⟩
def s405 := point [73,283,15583,98047,131071,582167] [] 90 582168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x405 : PLift (Dead s405) := ⟨endRun 1 (by decide +kernel)⟩
def s406 := point [73,127,191,283,15583,98047,131071] [1] 87 131072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x406 : PLift (Dead s406) := ⟨endNode [149503,195071,216211,223087,388111,524287,579583,582167] (addKnown x398.down (addKnown x399.down (addKnown x400.down (addKnown x401.down (addKnown x402.down (addKnown x403.down (addKnown x404.down (addKnown x405.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s407 := point [127,191,283,15583,98047,149503] [1] 81 149504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x407 : PLift (Dead s407) := ⟨endRun 3 (by decide +kernel)⟩
def s408 := point [73,191,283,15583,98047,195071] [] 79 195072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x408 : PLift (Dead s408) := ⟨endWide (by decide +kernel)⟩
def s409 := point [73,127,15583,98047,216211] [1] 72 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x409 : PLift (Dead s409) := ⟨endRun 1 (by decide +kernel)⟩
def s410 := point [127,283,15583,98047,223087] [1] 74 223088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x410 : PLift (Dead s410) := ⟨endRun 1 (by decide +kernel)⟩
def s411 := point [73,283,15583,98047,388111] [1] 74 388112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x411 : PLift (Dead s411) := ⟨endRun 1 (by decide +kernel)⟩
def s412 := point [73,127,191,283,15583,98047] [1] 70 98048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x412 : PLift (Dead s412) := ⟨endNode [123953,131071,149503,195071,216211,223087,388111] (addKnown x389.down (addKnown x406.down (addKnown x407.down (addKnown x408.down (addKnown x409.down (addKnown x410.down (addKnown x411.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s413 := point [127,191,383,15583,123953] [] 63 123954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x413 : PLift (Dead s413) := ⟨endWide (by decide +kernel)⟩
def s414 := point [127,191,283,383,15583,131071,149503] [1] 90 149504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x414 : PLift (Dead s414) := ⟨endRun 3 (by decide +kernel)⟩
def s415 := point [73,191,283,383,15583,131071,195071] [] 88 195072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x415 : PLift (Dead s415) := ⟨endWide (by decide +kernel)⟩
def s416 := point [73,127,383,15583,131071,216211] [1] 81 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x416 : PLift (Dead s416) := ⟨endRun 1 (by decide +kernel)⟩
def s417 := point [127,283,383,15583,131071,223087] [1] 83 223088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x417 : PLift (Dead s417) := ⟨endRun 1 (by decide +kernel)⟩
def s418 := point [127,191,283,15583,131071,335507] [] 81 335508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x418 : PLift (Dead s418) := ⟨endRun 1 (by decide +kernel)⟩
def s419 := point [73,283,383,15583,131071,388111] [1] 83 388112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x419 : PLift (Dead s419) := ⟨endRun 1 (by decide +kernel)⟩
def s420 := point [73,127,191,283,383,15583,131071] [1] 79 131072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x420 : PLift (Dead s420) := ⟨endNode [149503,195071,216211,223087,335507,388111] (addKnown x414.down (addKnown x415.down (addKnown x416.down (addKnown x417.down (addKnown x418.down (addKnown x419.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s421 := point [127,191,283,383,15583,149503] [1] 73 149504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x421 : PLift (Dead s421) := ⟨endRun 3 (by decide +kernel)⟩
def s422 := point [73,191,283,383,15583,195071] [] 71 195072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x422 : PLift (Dead s422) := ⟨endWide (by decide +kernel)⟩
def s423 := point [73,127,383,15583,216211] [1] 64 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x423 : PLift (Dead s423) := ⟨endRun 1 (by decide +kernel)⟩
def s424 := point [127,283,383,15583,223087] [1] 66 223088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x424 : PLift (Dead s424) := ⟨endRun 1 (by decide +kernel)⟩
def s425 := point [127,191,283,15583,335507] [] 64 335508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x425 : PLift (Dead s425) := ⟨endRun 1 (by decide +kernel)⟩
def s426 := point [73,127,191,283,383,15583] [1] 62 15584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x426 : PLift (Dead s426) := ⟨endNode [28031,36671,36767,48767,71881,74167,93497,98047,123953,131071,149503,195071,216211,223087,335507] (addKnown x336.down (addKnown x348.down (addKnown x350.down (addKnown x353.down (addKnown x370.down (addKnown x387.down (addKnown x388.down (addKnown x412.down (addKnown x413.down (addKnown x420.down (addKnown x421.down (addKnown x422.down (addKnown x423.down (addKnown x424.down (addKnown x425.down emptyKnown))))))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s427 := point [283,383,487,18541,36671] [] 64 36672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x427 : PLift (Dead s427) := ⟨endWheel 67108350 [98047,131071,146683,275641,524287,551281,579583,1048573,1102567,1173463,1568767,2373247,4194271,4636663,4746493,9492991,16777183,18775423,25100287,27747583,33554167,41511571,50200543,50200573] emptyKnown (by decide +kernel)⟩
def s428 := point [191,283,487,18541,36767] [] 63 36768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x428 : PLift (Dead s428) := ⟨endWheel 551280 [131071,216211,275641,372067,524287] emptyKnown (by decide +kernel)⟩
def s429 := point [191,283,383,18541,46751] [] 63 46752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x429 : PLift (Dead s429) := ⟨endWheel 579582 [98047,131071,187003,216211,524287] emptyKnown (by decide +kernel)⟩
def s430 := point [191,283,383,18541,93503] [] 64 93504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x430 : PLift (Dead s430) := ⟨endWheel 1048572 [98047,131071,216211,524287,579583] emptyKnown (by decide +kernel)⟩
def s431 := point [191,283,487,18541,98047] [1] 66 98048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x431 : PLift (Dead s431) := ⟨endRun 3 (by decide +kernel)⟩
def s432 := point [191,283,383,487,18541,131071] [1] 75 131072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x432 : PLift (Dead s432) := ⟨endRun 2 (by decide +kernel)⟩
def s433 := point [383,487,18541,216211] [1] 60 216212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x433 : PLift (Dead s433) := ⟨endRun 1 (by decide +kernel)⟩
def s434 := point [191,283,383,487,18541] [1] 58 18542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x434 : PLift (Dead s434) := ⟨endNode [36671,36767,46751,93503,98047,131071,216211] (addKnown x427.down (addKnown x428.down (addKnown x429.down (addKnown x430.down (addKnown x431.down (addKnown x432.down (addKnown x433.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s435 := point [127,191,283,383,487,28031] [] 64 28032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x435 : PLift (Dead s435) := ⟨endWheel 372066 [71881,98047,131071,216211,275641] emptyKnown (by decide +kernel)⟩
def s436 := point [73,127,283,383,487,36671] [] 63 36672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x436 : PLift (Dead s436) := ⟨endWheel 149502 [71881,74167,98047,131071,146683] emptyKnown (by decide +kernel)⟩
def s437 := point [73,127,191,283,487,36767] [] 62 36768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x437 : PLift (Dead s437) := ⟨endWheel 223086 [71881,74167,131071,149503,216211] emptyKnown (by decide +kernel)⟩
def s438 := point [73,127,191,283,383,46751] [] 62 46752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x438 : PLift (Dead s438) := ⟨endWheel 187002 [71881,74167,98047,131071,149503] emptyKnown (by decide +kernel)⟩
def s439 := point [73,191,283,383,487,48767] [] 64 48768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x439 : PLift (Dead s439) := ⟨endWide (by decide +kernel)⟩
def s440 := point [73,191,383,487,71881] [1] 58 71882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x440 : PLift (Dead s440) := ⟨endRun 3 (by decide +kernel)⟩
def s441 := point [191,283,383,487,74167] [1] 60 74168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x441 : PLift (Dead s441) := ⟨endRun 2 (by decide +kernel)⟩
def s442 := point [73,127,191,283,383,93503] [] 63 93504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x442 : PLift (Dead s442) := ⟨endWide (by decide +kernel)⟩
def s443 := point [73,127,191,283,487,98047] [1] 65 98048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x443 : PLift (Dead s443) := ⟨endRun 2 (by decide +kernel)⟩
def s444 := point [127,191,383,487,123953] [] 58 123954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x444 : PLift (Dead s444) := ⟨endRun 1 (by decide +kernel)⟩
def s445 := point [73,127,191,283,383,487,131071] [1] 74 131072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x445 : PLift (Dead s445) := ⟨endRun 1 (by decide +kernel)⟩
def s446 := point [127,191,283,383,487,149503] [1] 68 149504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x446 : PLift (Dead s446) := ⟨endRun 1 (by decide +kernel)⟩
def s447 := point [73,127,191,283,383,487] [1] 57 488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x447 : PLift (Dead s447) := ⟨endNode [9343,15583,18541,28031,36671,36767,46751,48767,71881,74167,93503,98047,123953,131071,149503] (addKnown x324.down (addKnown x426.down (addKnown x434.down (addKnown x435.down (addKnown x436.down (addKnown x437.down (addKnown x438.down (addKnown x439.down (addKnown x440.down (addKnown x441.down (addKnown x442.down (addKnown x443.down (addKnown x444.down (addKnown x445.down (addKnown x446.down emptyKnown))))))))))))))) (by decide +kernel) (by decide +kernel)⟩
end OMA.QA487

namespace OMA.SixtyOne
open Finset ElevenCensusReplay ElevenReplaySound
theorem exclude_487 {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(61+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*61)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (61+1 : ℕ).factorization 3 = 5) :
    ¬Begins R [71,73,127,191,283,383,487] := by
  intro ord
  have r := live_from_h4 ha pr bal unused budget
  have live := follow_prefix (s:=along [2,1,1,1] [31,61]) r ord (by decide)
  exact OMA.QA487.x447.down ha _ live
end OMA.SixtyOne

namespace OMA.QA761
open OMA.SixtyOneDivision
open OMA.SixtyOneDirect OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.SixtyOneWindow
def s0 := point [283,1531,16381,131071,185683,892351] [] 96 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x0 : PLift (Dead s0) := ⟨endWheel 887343102 [33548287,67108351,114220927,380278783,536866807] emptyKnown (by decide +kernel)⟩
def s1 := point [73,191,283,1531,16381,131071,185683] [] 90 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1 : PLift (Dead s1) := ⟨endWheel 2269788990 [1169683,3135487,4194271,10577407,21154813,33548287,33554167,38273023,55350271,57110527,67108351,100335583,153064063,169238527,338477053,380278783,442802167,457781101,536866807,676830157,887343103,1073733343,1224512503,2147483647] emptyKnown (by decide +kernel)⟩
def s2 := point [61,283,761,16381,131071,195967,892351] [] 101 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x2 : PLift (Dead s2) := ⟨endWheel 1950875280 [2970943,3445807,4194271,7995391,15990781,23767543,31975711,31981567,33548287,33554167,52548571,67108351,114220927,210194287,255850591,255852511,420388453,511611391,511701181,511705021,536866807,596523547,1023410041,1073733343] emptyKnown (by decide +kernel)⟩
def s3 := point [61,73,283,16381,131071,195967,1162807] [] 98 1169683
def w3 : WindowCase := ⟨s3,8187218820,[2209663,2325613,4194271,7995391,10577407,15990781,21154813,31975711,31981567,33548287,33554167,38273023,67108351,153064063,169238527,255850591,255852511,322610797,338477053,511611391,511701181,511705021,536866807,676830157,1023410041,1073733343,1224512503,1250669257,1831115647,1950875281,2046820351,2147483647,2269799263,2501338513,2707320631,2707816063,4092891007,4294148101,4762855423,4898049901,4898908381,6120441343],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h3 : PLift (header w3=true) := ⟨by decide +kernel⟩
private def t3 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g3 : PLift (t3.Evidence w3 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x3 : PLift (Dead s3) := ⟨end_tree w3 emptyKnown h3.down t3 g3.down⟩
def s4 := point [61,73,191,283,761,16381,131071,195967] [] 95 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x4 : PLift (Dead s4) := ⟨endWheel 10577406 [2209663,2970943,3445807,4194271,7995391] emptyKnown (by decide +kernel)⟩
def s5 := point [131071,16777183,14560219087,27010807423,51371835391] [] 154 61618404823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x5 : PLift (Dead s5) := ⟨endRun 3 (by decide +kernel)⟩
def s6 := point [73,761,16381,131071,16777183,27010807423,51371835391] [] 150 61618404823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x6 : PLift (Dead s6) := ⟨endWheel 1864035139326 [68718952447,102743670781,116502196207,817117528063,1099503239167] emptyKnown (by decide +kernel)⟩
def s7 := point [761,131071,524287,27675007,31981567,153064063,51371835391] [] 167 61618404823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x7 : PLift (Dead s7) := ⟨endWheel 35184036545022 [226713657343,313475201023,817117528063,1099503239167,1634231939071,5015603216383,6536927756287,21566136654847] emptyKnown (by decide +kernel)⟩
def s8 := point [761,1531,131071,524287,27675007,31981567,153064063] [] 142 61618404823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x8 : PLift (Dead s8) := ⟨endWheel 5015603216382 [68718952447,84242721307,226713657343,313475201023,817117528063,1099503239167,1355853942943,1634231939071] emptyKnown (by decide +kernel)⟩
def s9 := point [761,55350013,511611391,536866807,2147483647,4898937727,25685917687] [] 200 61618404823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x9 : PLift (Dead s9) := ⟨endRun 2 (by decide +kernel)⟩
def s10 := point [33548287,38273023,67108351,658146283,2147483647,8187265783,51371835391] [] 214 61618404823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x10 : PLift (Dead s10) := ⟨endRun 2 (by decide +kernel)⟩
def s11 := point [61,73,761,1531,16381,131071,216211,524287] [] 109 1169683
def w11 : WindowCase := ⟨s11,61618404822,[16777183,27675007,31975711,31981567,33548287,38273023,54219727,55350013,67108351,105510967,126267223,153064063,211021933,255850591,422043871,511611391,511701181,536866807,658146283,1010137783,1023408223,1224512503,1224734431,1595929627,2020275583,2046820351,2147483647,3041689603,3191865343,3210739711,3640054771,4092891007,4294148101,4669300021,4898049901,4898937727,5443305151,7280109541,7702300663,8187218821,8187218911,8187265783,9338600041,9796099801,10592609311,13962328063,14560219087,16162204087,18677235223,19592200063,21773220607,25685917687,27010807423,51371835391,54021615103],[s5,s6,s7,s8,s9,s10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h11 : PLift (header w11=true) := ⟨by decide +kernel⟩
private def t11 : PrefixTree := (.fork (.fork .leaf .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g11 : PLift (t11.Evidence w11 0 0) := ⟨⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩
def x11 : PLift (Dead s11) := ⟨end_tree w11 (addKnown x5.down (addKnown x6.down (addKnown x7.down (addKnown x8.down (addKnown x9.down (addKnown x10.down emptyKnown)))))) h11.down t11 g11.down⟩
def s12 := point [61,73,761,1531,16381,131071,216211] [] 90 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x12 : PLift (Dead s12) := ⟨endWheel 33554166 [1729687,2970943,3135487,3459373,4194271,7995391,15990781,23767543,27675007,31975711,31981567,33548287] emptyKnown (by decide +kernel)⟩
def s13 := point [283,761,1531,16381,131071,223087,499711] [] 105 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x13 : PLift (Dead s13) := ⟨endWheel 127926012 [33548287,63963007,67108351,114220543,126267241] emptyKnown (by decide +kernel)⟩
def s14 := point [1531,16381,16777183,126267241,536866807,1023410041,3191865343] [] 175 112911375091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x14 : PLift (Dead s14) := ⟨endWheel 66200399249406 [1546521167767,1643886163033,4137524953087,6186084671071,8275049906173] emptyKnown (by decide +kernel)⟩
def s15 := point [761,16381,16777183,126267241,536866807,1023410041,3210739711] [] 174 112911375091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x15 : PLift (Dead s15) := ⟨endWheel 209182087184382 [523985940991,817117528063,3115260164803,3268463683327,4137524953087,8275049906173,66200399249407,70368206127103] emptyKnown (by decide +kernel)⟩
def s16 := point [61,283,761,1531,16381,131071,223087,524287] [] 111 1169683
def w16 : WindowCase := ⟨s16,112911375090,[7995391,15990781,16777183,31975711,31981567,33548287,52548571,67108351,114220543,126267241,210194287,255850591,255852511,511611391,511701181,511705021,536866807,887343103,913764343,1010137927,1023408223,1023410041,1595929627,1950875281,2020275853,2046820351,2147483647,3041689603,3191865343,3210739711,3528507391,4092891007,4294148101,6967453183,7057014781,7098744823,8187218821,8187218911,8187265783,13452434431,15607003231,16374560767,25685917687,29240459263,31214004511,32749121311,36203128183,48675937363,51371835391,55739625463,64648827337,68718952447,80451863731,102743670751,102743670781],[s14,s15]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h16 : PLift (header w16=true) := ⟨by decide +kernel⟩
private def t16 : PrefixTree := (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g16 : PLift (t16.Evidence w16 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),⟨⟨(PrefixTree.accept (by decide +kernel)),⟨⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩,(PrefixTree.accept (by decide +kernel))⟩⟩⟩
def x16 : PLift (Dead s16) := ⟨end_tree w16 (addKnown x14.down (addKnown x15.down emptyKnown)) h16.down t16 g16.down⟩
def s17 := point [1531,16381,131071,223087,579583,2970943] [] 109 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x17 : PLift (Dead s17) := ⟨endWheel 3210739710 [23767543,33548287,67108351,114220543,536866807,913764343,1186985983,2147483647] emptyKnown (by decide +kernel)⟩
def s18 := point [61,761,16381,131071,223087,579583,3135487] [] 114 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x18 : PLift (Dead s18) := ⟨endWheel 29240459262 [31975711,31981567,33548287,67108351,100335583,114220543,255850591,511611391,511701181,536866807,913764343,1186985983,1764250651,2046820351,2147483647,3041689603,3191865343,4092891007,4294148101,6967453183,8187218821,8187218911,9544422427,28228010431] emptyKnown (by decide +kernel)⟩
def s19 := point [761,1531,16381,223087,579583,4194271,7995391] [] 125 15990781
def w19 : WindowCase := ⟨s19,11191785673062,[33548287,33554167,114220543,255852511,511705021,913764343,1023410041,1073733343,1186985983,1764250651,2147483647,3191865343,3210739711,12767360923,12842857801,16374560767,25685917687,28228010431,29240459263,32749121311,51371835391,102743670751,102743670781,130996485247,137437872127,151934205823,205449715711,225824083447,261992970493,261992970751,410899431421,523985940991,778815043483,817117528063,1221462762943,2781498660091,2797946445823,3115260164803,3287195451367,4191887527903,4191887556607,8383775112703],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h19 : PLift (header w19=true) := ⟨by decide +kernel⟩
private def t19 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g19 : PLift (t19.Evidence w19 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x19 : PLift (Dead s19) := ⟨end_tree w19 emptyKnown h19.down t19 g19.down⟩
def s20 := point [61,761,1531,16381,223087,579583,4194271] [] 108 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x20 : PLift (Dead s20) := ⟨endWheel 511611390 [31975711,31981567,33548287,33554167,114220543] emptyKnown (by decide +kernel)⟩
def s21 := point [761,1531,16381,131071,223087,4636663,7995391] [] 123 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x21 : PLift (Dead s21) := ⟨endWheel 51371835390 [33548287,67108351,114220543,255852511,511705021,536866807,593492863,913764343,1023410041,2147483647,3191865343,3210739711,4294148101,16374560767,25685917687,29240459263,32749121311] emptyKnown (by decide +kernel)⟩
def s22 := point [61,761,1531,16381,131071,223087,579583] [] 103 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x22 : PLift (Dead s22) := ⟨endWheel 15990780 [2970943,3135487,4194271,4636663,7995391] (addKnown x17.down (addKnown x18.down (addKnown x19.down (addKnown x20.down (addKnown x21.down emptyKnown))))) (by decide +kernel)⟩
def s23 := point [61,283,761,1531,16381,131071,223087] [] 92 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x23 : PLift (Dead s23) := ⟨endWheel 7995390 [2209663,2970943,3135487,3445807,4194271] emptyKnown (by decide +kernel)⟩
def s24 := point [73,283,1531,16381,131071,290701,499711] [] 102 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x24 : PLift (Dead s24) := ⟨endWheel 33548286 [3135487,4194271,9302431,10577407,21154813] emptyKnown (by decide +kernel)⟩
def s25 := point [1531,1048573,31981567,33548287,169238527,137437872127,152411045887] [] 191 197670599527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x25 : PLift (Dead s25) := ⟨endRun 3 (by decide +kernel)⟩
def s26 := point [1531,1048573,31981567,33554167,169238527,38095784647] [] 152 197670599527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x26 : PLift (Dead s26) := ⟨endRun 2 (by decide +kernel)⟩
def s27 := point [16381,290701,1048573,31981567,33554167,169238527,102743670781] [] 175 197670599527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x27 : PLift (Dead s27) := ⟨endWheel 9988410303315966 [8796067856383,13151189859967,22182432210943,35177828993023,70367987107381,156068910989311,624273857890303,1248551287914487] emptyKnown (by decide +kernel)⟩
def s28 := point [16381,1048573,31981567,33554167,169238527,51371835391,152411045887] [] 193 197670599527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x28 : PLift (Dead s28) := ⟨endWheel 1683352302092286 [304822091773,8796067856383,22182432210943,35177828993023,70367987107381] emptyKnown (by decide +kernel)⟩
def s29 := point [1531,16381,1048573,31981567,33554167,169238527,152411045887] [] 168 197670599527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x29 : PLift (Dead s29) := ⟨endWheel 8796067856382 [205449715711,304822091773,410899431421,518208369673,3287195451367] emptyKnown (by decide +kernel)⟩
def s30 := point [1531,16381,1048573,4194271,31981567,37209727,338477053] [] 154 197670599527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x30 : PLift (Dead s30) := ⟨endRun 2 (by decide +kernel)⟩
def s31 := point [61,1531,16381,338477053,1073733343,2147477503,19051380223] [] 163 197670599527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x31 : PLift (Dead s31) := ⟨endWheel 9297073548822 [205449715711,410899431421,523981871383,783420489727,3287195451367] emptyKnown (by decide +kernel)⟩
def s32 := point [61,1531,16381,1048573,338477053,1073733343,2147483647,19051380223] [] 183 197670599527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x32 : PLift (Dead s32) := ⟨endWheel 8796067856382 [205449715711,410899431421,523981871383,783420489727,3287195451367] emptyKnown (by decide +kernel)⟩
def s33 := point [61,73,283,1531,16381,290701,1048573,4194271] [] 114 21154813
def w33 : WindowCase := ⟨s33,197670599526,[31975711,31981567,33548287,33554167,37209727,38273023,153064063,169238527,338477053,511611391,511703623,612366631,676830157,887343103,1073733343,1224512503,2046820351,2147477503,2147483647,2381422591,2707320631,3210739711,3560505847,4092891007,4898049901,4898908381,7098744823,7121011693,9796099801,10355932423,12011183917,12842857801,13962328063,18677235223,19051380223,19592200063,20647100293,21662531017,24708824941,25685917687,32748867967,38095784647,43317130111,43325063167,51371835391,72633387103,74695262743,74708728957,78368798407,102743670751,102743670781,137437872127,149416710103,152411045887,156765068191],[s25,s26,s27,s28,s29,s30,s31,s32]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h33 : PLift (header w33=true) := ⟨by decide +kernel⟩
private def t33 : PrefixTree := (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g33 : PLift (t33.Evidence w33 0 0) := ⟨⟨⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩
def x33 : PLift (Dead s33) := ⟨end_tree w33 (addKnown x25.down (addKnown x26.down (addKnown x27.down (addKnown x28.down (addKnown x29.down (addKnown x30.down (addKnown x31.down (addKnown x32.down emptyKnown)))))))) h33.down t33 g33.down⟩
def s34 := point [73,283,1531,16381,131071,1048573,9302431,15990781] [] 132 21154813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x34 : PLift (Dead s34) := ⟨endWheel 7098744822 [153064063,169238527,338477053,612366631,676830157,887343103,1224512503,2147477503,2147483647,2707320631,3210739711,4294148101] emptyKnown (by decide +kernel)⟩
def s35 := point [73,283,1531,16381,131071,1048573,7995391,9302431] [] 131 21154813
def w35 : WindowCase := ⟨s35,68718952446,[33548287,38273023,67108351,153064063,169238527,255852511,338477053,511705021,536866807,612366631,676830157,887343103,1023410041,1224512503,2147477503,2147483647,2707320631,3210739711,4294148101,4898049901,7098744823,9796099801,16374560767,19592200063,21662366311,21662531017,24708824941,25685917687,32749121311,43317130111,43325063167,51371835391],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h35 : PLift (header w35=true) := ⟨by decide +kernel⟩
private def t35 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g35 : PLift (t35.Evidence w35 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x35 : PLift (Dead s35) := ⟨end_tree w35 emptyKnown h35.down t35 g35.down⟩
def s36 := point [1531,16381,131071,290701,1048573,10577407,15990781] [] 136 21154813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x36 : PLift (Dead s36) := ⟨endWheel 3210739710 [67108351,536866807,2147477503,2147483647,2381422591] emptyKnown (by decide +kernel)⟩
def s37 := point [1531,16381,131071,290701,1048573,7995391,10577407] [] 135 21154813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x37 : PLift (Dead s37) := ⟨endWheel 19051380222 [21154813,33548287,37209727,67108351,255852511,511705021,536866807,1023410041,2147477503,2147483647,2381422591,2707816063,3210739711,3560505847,4294148101,7121011693,16374560767] emptyKnown (by decide +kernel)⟩
def s38 := point [73,283,1531,16381,131071,290701,1048573,15990781] [] 127 21154813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x38 : PLift (Dead s38) := ⟨endWheel 169238526 [33548287,37209727,38273023,67108351,153064063] emptyKnown (by decide +kernel)⟩
def s39 := point [73,283,1531,16381,131071,290701,1048573,7995391] [] 126 21154813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x39 : PLift (Dead s39) := ⟨endWheel 169238526 [33548287,37209727,38273023,67108351,153064063] emptyKnown (by decide +kernel)⟩
def s40 := point [61,1531,16381,131071,1048573,9302431,10577407] [] 123 21154813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x40 : PLift (Dead s40) := ⟨endWheel 2147483646 [21154813,31975711,31981567,33548287,67108351,255850591,511611391,511701181,511703623,536866807,2046820351,2147477503] emptyKnown (by decide +kernel)⟩
def s41 := point [61,73,283,1531,16381,131071,1048573,9302431] [] 114 21154813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x41 : PLift (Dead s41) := ⟨endWheel 153064062 [31975711,31981567,33548287,38273023,67108351] emptyKnown (by decide +kernel)⟩
def s42 := point [61,1531,16381,131071,290701,1048573,10577407] [] 118 21154813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x42 : PLift (Dead s42) := ⟨endWheel 67108350 [21154813,31975711,31981567,33548287,37209727] emptyKnown (by decide +kernel)⟩
def s43 := point [61,73,283,1531,16381,131071,290701,1048573] [] 109 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x43 : PLift (Dead s43) := ⟨endWheel 21154812 [4194271,7995391,9302431,10577407,15990781] (addKnown x33.down (addKnown x34.down (addKnown x35.down (addKnown x36.down (addKnown x37.down (addKnown x38.down (addKnown x39.down (addKnown x40.down (addKnown x41.down (addKnown x42.down emptyKnown)))))))))) (by decide +kernel)⟩
def s44 := point [61,73,283,1531,16381,131071,290701,524287] [] 108 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x44 : PLift (Dead s44) := ⟨endWheel 511611390 [2209663,3135487,4194271,7995391,9302431,10577407,15990781,16777183,21154813,31975711,31981567,33548287,33554167,37209727,38273023,67108351,100335583,153064063,169238527,255850591,255852511,322610797,338477053,457781101] emptyKnown (by decide +kernel)⟩
def s45 := point [61,73,1531,16381,131071,290701,579583] [] 100 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x45 : PLift (Dead s45) := ⟨endWheel 15990780 [3135487,4194271,4636663,7995391,9302431] emptyKnown (by decide +kernel)⟩
def s46 := point [61,73,283,1531,16381,131071,290701] [] 89 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x46 : PLift (Dead s46) := ⟨endRun 2 (by decide +kernel)⟩
def s47 := point [499711,579583,2147477503,3191865343,102743670751,137412739231,467849437183] [] 222 25069405503487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x47 : PLift (Dead s47) := ⟨endWheel 34339878439223262 [1073121201225727,4292484804902911,4502740639121407,15330490357612543,18010962556485631] emptyKnown (by decide +kernel)⟩
def s48 := point [499711,579583,1048573,2147483647,3191865343,102743670751,137412739231,467849437183] [] 242 25069405503487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x48 : PLift (Dead s48) := ⟨endWheel 15330490357612542 [1073121201225727,1244641454200831,4292484804902911,4502740639121407,6693807636611077] emptyKnown (by decide +kernel)⟩
def s49 := point [761,1531,16381,131071,499711,579583,1048573,57110527] [] 144 536866807
def w49 : WindowCase := ⟨s49,25069405503486,[1186985983,1764250651,2147477503,2147483647,3191865343,3210739711,4294148101,24481841311,25685917687,28228010431,51371835391,68718952447,102743670751,102743670781,137412739231,151934205823,205449715711,225824083447,274825478461,389406792703,410899431421,467849437183,607732187143,783418921951,817115190271,817117528063,1099500093463,1099503239167,1221462762943,3287195451367,4397207655391,4861880680471,6267351375871,6535693411243,6574340744161,8796067856383,9723761360941,13073843044351,13151189859967,19444017403903,19447578345343,25069405502431],[s47,s48]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h49 : PLift (header w49=true) := ⟨by decide +kernel⟩
private def t49 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g49 : PLift (t49.Evidence w49 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x49 : PLift (Dead s49) := ⟨end_tree w49 (addKnown x47.down (addKnown x48.down emptyKnown)) h49.down t49 g49.down⟩
def s50 := point [191,63963007,612366631,2147483647,102743670781,137412739231,151934205823,817117528063] [] 253 1221462762943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x50 : PLift (Dead s50) := ⟨endRun 2 (by decide +kernel)⟩
def s51 := point [191,761,63963007,612366631,2147483647,102743670781,137412739231,151934205823] [] 223 1221462762943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x51 : PLift (Dead s51) := ⟨endWheel 78496164476682 [3127535190271,4397207655391,13151189859967,19447578345343,49844068686847] emptyKnown (by decide +kernel)⟩
def s52 := point [191,63963007,612366631,1764250651,2147483647,3210739711,137412739231] [] 202 1221462762943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x52 : PLift (Dead s52) := ⟨endRun 3 (by decide +kernel)⟩
def s53 := point [191,612366631,2046816223,2147483647,25685917687,137412739231,225824083447] [] 217 1221462762943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x53 : PLift (Dead s53) := ⟨endRun 3 (by decide +kernel)⟩
def s54 := point [73,191,761,1531,16381,131071,579583,1048573,63963007] [] 139 536866807
def w54 : WindowCase := ⟨s54,1221462762942,[612366631,1186985983,1764250651,2046816223,2147477503,2147483647,3191865343,3204439087,3210739711,3640054771,3655073791,4294148101,5443305151,7121036191,7280109541,14560219087,19047957847,21662494207,21773220607,25685917687,28228010431,51371835391,68718952447,87436218367,102743670751,102743670781,113357161471,116502196207,137412739231,151934205823,173299953517,194703393307,205449715711,225824083447,274825478461,304823140351,313532612461,346599907033,346599907327,357622112503,410899431421,466012340077,467845875967,607732187143,609646280701,627065224921,693199814071,693199814623,693199814653,817115190271,817117528063,1030322380183,1099500093463,1099503239167,1219289072983],[s50,s51,s52,s53]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h54 : PLift (header w54=true) := ⟨by decide +kernel⟩
private def t54 : PrefixTree := (.fork .leaf (.fork .leaf .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g54 : PLift (t54.Evidence w54 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩⟩⟩
def x54 : PLift (Dead s54) := ⟨end_tree w54 (addKnown x50.down (addKnown x51.down (addKnown x52.down (addKnown x53.down emptyKnown)))) h54.down t54 g54.down⟩
def s55 := point [73,1531,16381,499711,579583,1048573,67108351,297678847] [] 152 536866807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x55 : PLift (Dead s55) := ⟨endWheel 102743670750 [2147477503,2147483647,3210739711,21662494207,24481841311,25685917687,51371835391,74708793343] emptyKnown (by decide +kernel)⟩
def s56 := point [73,191,1531,16381,499711,536866807,1186985983,2147477503,2147483647,3191865343] [] 219 304823140351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x56 : PLift (Dead s56) := ⟨endWheel 401110488055740 [1640672812291,1643886163033,4905111962623,6267351375871,6562691249167,7456197441247,10031206498303,11091197025151,14968440946687,22182394050301,22379573329471,25069405503487,29942135560003,67057794179071,67070075076607,70368206127103,70368542818303,80249651986423,105003059986687,156069447811327,177459152402407,200555244027871,210380508889087,268231176716287] emptyKnown (by decide +kernel)⟩
def s57 := point [73,191,761,16381,499711,536866807,1186985983,2147477503,2147483647,3210739711] [] 218 304823140351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x57 : PLift (Dead s57) := ⟨endWheel 14968440946686 [389406792703,693199814071,817117528063,1640672812291,6562691249167,9297087175807,10031206498303,11091197025151] emptyKnown (by decide +kernel)⟩
def s58 := point [761,16381,536866807,1186985983,2147477503,2147483647,3655073791,24481841311] [] 220 304823140351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x58 : PLift (Dead s58) := ⟨endRun 2 (by decide +kernel)⟩
def s59 := point [761,16381,499711,536866807,2147477503,2147483647,3655073791,102743670781,151934205823] [] 248 304823140351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x59 : PLift (Dead s59) := ⟨endRun 2 (by decide +kernel)⟩
def s60 := point [73,191,761,1531,16381,499711,579583,1048573,67108351] [] 141 536866807
def w60 : WindowCase := ⟨s60,304823140350,[536866807,612366631,1186985983,1764250651,2147477503,2147483647,3191865343,3204439087,3210739711,3640054771,3655073791,5443305151,7121036191,7280109541,14560219087,19047957847,21662494207,21773220607,24481841311,25685917687,28228010431,51371835391,74708793343,87436218367,102743670751,102743670781,113357161471,145266987121,151934205823,173299953517,205449715711,225824083447],[s56,s57,s58,s59]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h60 : PLift (header w60=true) := ⟨by decide +kernel⟩
private def t60 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g60 : PLift (t60.Evidence w60 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x60 : PLift (Dead s60) := ⟨end_tree w60 (addKnown x56.down (addKnown x57.down (addKnown x58.down (addKnown x59.down emptyKnown)))) h60.down t60 g60.down⟩
def s61 := point [73,1531,16381,131071,499711,579583,1048573,74419711] [] 141 536866807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x61 : PLift (Dead s61) := ⟨endWheel 51371835390 [595357687,612366631,1186985983,1190715373,2147477503,2147483647,3210739711,4294148101,19051445983,21662494207,24481841311,25685917687] emptyKnown (by decide +kernel)⟩
def s62 := point [73,191,761,1531,16381,131071,499711,579583,1048573] [] 132 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x62 : PLift (Dead s62) := ⟨endWheel 536866806 [57110527,63963007,67108351,74419711,127926013,148839421,153064063,297678847] (addKnown x49.down (addKnown x54.down (addKnown x55.down (addKnown x60.down (addKnown x61.down emptyKnown))))) (by decide +kernel)⟩
def s63 := point [73,1531,16381,131071,499711,524287,579583,1162807] [] 134 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x63 : PLift (Dead s63) := ⟨endWheel 9796099800 [16777183,33548287,38273023,63963007,67108351,127926013,153064063,536866807,1186985983,1224512503,1224734431,2046816223,2147483647,3210739711,4294148101,4898049901,4898937727] emptyKnown (by decide +kernel)⟩
def s64 := point [761,16381,1169683,16777183,38273023,63963007,67108351,1186985983,2147483647] [] 215 28228010431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x64 : PLift (Dead s64) := ⟨endWheel 19447578345342 [116503082011,151934205823,194703393307,233006164021,817117528063,2199006445567,3268463683327,7456197248671] emptyKnown (by decide +kernel)⟩
def s65 := point [73,191,761,1531,16381,131071,499711,524287,579583] [] 131 1169683
def w65 : WindowCase := ⟨s65,28228010430,[1169683,3135487,4194271,4636663,16777183,33548287,33554167,38273023,57110527,63963007,67108351,74419711,100335583,127926013,148839421,153064063,297678847,457781101,536866807,593492863,595357687,1073733343,1186985983,1190715373,1224512503,1224734431,1595929627,1764250651,2046816223,2147483647,3191865343,3210739711,3640054771,3655073791,4294148101,4762861471,4898049901,4898908381,4898937727,5443305151,7121036191,7280109541,9544422427,9796099801,12767360923,12842857801,14560219087,16374529663,19047957847,19051445983,19592200063,21662494207,21773220607,24481841311,25685917687],[s64]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h65 : PLift (header w65=true) := ⟨by decide +kernel⟩
private def t65 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g65 : PLift (t65.Evidence w65 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x65 : PLift (Dead s65) := ⟨end_tree w65 (addKnown x64.down emptyKnown) h65.down t65 g65.down⟩
def s66 := point [283,761,1531,16381,131071,499711,892351,1048573] [] 127 1169683
def w66 : WindowCase := ⟨s66,12767360922,[3135487,3445807,4194271,33548287,33554167,63963007,67108351,100335583,114220927,127926013,536866807,887343103,1073733343,2046816223,2147477503,2147483647,2716316443,3191865343,3210739711,3528507391,4294148101,7057014781,7098744823,9544422427],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h66 : PLift (header w66=true) := ⟨by decide +kernel⟩
private def t66 : PrefixTree := (.fork .leaf (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g66 : PLift (t66.Evidence w66 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),⟨⟨(PrefixTree.accept (by decide +kernel)),⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩⟩,(PrefixTree.accept (by decide +kernel))⟩⟩⟩
def x66 : PLift (Dead s66) := ⟨end_tree w66 emptyKnown h66.down t66 g66.down⟩
def s67 := point [283,761,1531,16381,131071,499711,524287,892351] [] 126 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x67 : PLift (Dead s67) := ⟨endWheel 33554166 [3135487,3445807,4194271,16777183,33548287] emptyKnown (by decide +kernel)⟩
def s68 := point [73,283,1531,16381,131071,499711,1048573,1162807] [] 124 1169683
def w68 : WindowCase := ⟨s68,25685917686,[2325613,3135487,4194271,10577407,21154813,33548287,33554167,38273023,63963007,67108351,100335583,127926013,153064063,169238527,338477053,457781101,536866807,612366631,676830157,887343103,1073733343,1224512503,2046816223,2147477503,2147483647,2707320631,2707816063,3210739711,4294148101,4762855423,4898049901,4898908381,7098744823,9796099801,12354410791,12842857801,16374529663,19592200063,21662366311,21662531017,24481841311,24708824941],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h68 : PLift (header w68=true) := ⟨by decide +kernel⟩
private def t68 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g68 : PLift (t68.Evidence w68 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x68 : PLift (Dead s68) := ⟨end_tree w68 emptyKnown h68.down t68 g68.down⟩
def s69 := point [73,191,283,761,1531,16381,131071,499711,1048573] [] 121 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x69 : PLift (Dead s69) := ⟨endWheel 21154812 [1169683,3135487,3445807,4194271,10577407] emptyKnown (by decide +kernel)⟩
def s70 := point [73,283,1531,16381,131071,499711,524287,1162807] [] 123 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x70 : PLift (Dead s70) := ⟨endWheel 21154812 [2325613,3135487,4194271,10577407,16777183] emptyKnown (by decide +kernel)⟩
def s71 := point [73,191,283,761,1531,16381,131071,499711,524287] [] 120 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x71 : PLift (Dead s71) := ⟨endWheel 16777182 [1169683,3135487,3445807,4194271,10577407] emptyKnown (by decide +kernel)⟩
def s72 := point [73,1531,16381,131071,499711,579583,1162807] [] 115 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x72 : PLift (Dead s72) := ⟨endWheel 33554166 [2325613,3135487,4194271,4636663,33548287] emptyKnown (by decide +kernel)⟩
def s73 := point [73,191,761,1531,16381,131071,499711,579583] [] 112 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x73 : PLift (Dead s73) := ⟨endWheel 33554166 [1169683,3135487,4194271,4636663,33548287] emptyKnown (by decide +kernel)⟩
def s74 := point [73,191,283,761,1531,16381,131071,499711] [] 101 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x74 : PLift (Dead s74) := ⟨endWheel 21154812 [1169683,3135487,3445807,4194271,10577407] emptyKnown (by decide +kernel)⟩
def s75 := point [191,761,1531,16381,131071,569983,579583,1048573] [] 126 1169683
def w75 : WindowCase := ⟨s75,102743670780,[4194271,4636663,33548287,33554167,67108351,74419711,148839421,297678847,536866807,593492863,595357687,1073733343,1186985983,1190715373,1764250651,2147477503,2147483647,3191865343,3204439087,3210739711,4294148101,4762861471,7121036191,12767360923,12842857801,19047957847,19051445983,25685917687,28228010431,51371835391,68718952447,102743670751],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h75 : PLift (header w75=true) := ⟨by decide +kernel⟩
private def t75 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g75 : PLift (t75.Evidence w75 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x75 : PLift (Dead s75) := ⟨end_tree w75 emptyKnown h75.down t75 g75.down⟩
def s76 := point [1531,16381,131071,524287,569983,579583,1162807] [] 128 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x76 : PLift (Dead s76) := ⟨endWheel 51371835390 [3135487,4194271,4636663,16777183,33548287,33554167,67108351,100335583,536866807,593492863,1073733343,1186985983,2147483647,3210739711,4294148101,12842857801,25685917687] emptyKnown (by decide +kernel)⟩
def s77 := point [191,761,1531,16381,131071,524287,569983,579583] [] 125 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x77 : PLift (Dead s77) := ⟨endWheel 74419710 [1169683,3135487,4194271,4636663,16777183,33548287,33554167,67108351] emptyKnown (by decide +kernel)⟩
def s78 := point [283,1531,16381,131071,569983,1048573,1162807] [] 118 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x78 : PLift (Dead s78) := ⟨endWheel 67108350 [2325613,3135487,4194271,33548287,33554167] emptyKnown (by decide +kernel)⟩
def s79 := point [191,283,761,1531,16381,131071,569983,1048573] [] 115 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x79 : PLift (Dead s79) := ⟨endWheel 33554166 [1169683,3135487,3445807,4194271,33548287] emptyKnown (by decide +kernel)⟩
def s80 := point [283,1531,16381,131071,524287,569983,1162807] [] 117 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x80 : PLift (Dead s80) := ⟨endWheel 33554166 [2325613,3135487,4194271,16777183,33548287] emptyKnown (by decide +kernel)⟩
def s81 := point [191,283,761,1531,16381,131071,524287,569983] [] 114 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x81 : PLift (Dead s81) := ⟨endWheel 33548286 [1169683,3135487,3445807,4194271,16777183] emptyKnown (by decide +kernel)⟩
def s82 := point [61,761,1531,16381,131071,579583,892351,1048573] [] 125 1169683
def w82 : WindowCase := ⟨s82,15607003230,[2970943,3135487,4194271,4636663,7995391,15990781,23767543,31975711,31981567,33548287,33554167,67108351,100335583,114220927,255850591,255852511,511611391,511701181,511703623,511705021,536866807,593492863,1023410041,1073733343,1186985983,1764250651,1950875281,2046820351,2147477503,2147483647,2716316443,3041689603,3191865343,3210739711,4092891007,4294148101,8187218821,8187218911,9043550491,9544422427,12767360923,12842857801],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h82 : PLift (header w82=true) := ⟨by decide +kernel⟩
private def t82 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g82 : PLift (t82.Evidence w82 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x82 : PLift (Dead s82) := ⟨end_tree w82 emptyKnown h82.down t82 g82.down⟩
def s83 := point [61,761,1531,16381,131071,524287,579583,892351] [] 124 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x83 : PLift (Dead s83) := ⟨endWheel 15990780 [2970943,3135487,4194271,4636663,7995391] emptyKnown (by decide +kernel)⟩
def s84 := point [579583,1048573,4194271,2147483647,4762855423,9796099801,205487273983,523985940991] [] 243 4277506607743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x84 : PLift (Dead s84) := ⟨endWheel 311158805631102 [4861880680471,8796067856383,9723761360941,38895045443767,77790313447423] emptyKnown (by decide +kernel)⟩
def s85 := point [73,16381,579583,1048573,2325613,3135487,4194271,7995391] [] 156 15990781
def w85 : WindowCase := ⟨s85,4277506607742,[33548287,33554167,38273023,100335583,153064063,255852511,457781101,511705021,612366631,1023410041,1073733343,1186985983,1224512503,2147477503,2147483647,4762855423,4898049901,4898908381,9796099801,16374560767,19592200063,21662494207,32749121311,78368798407,130996485247,137437872127,151934205823,156765068191,173299953517,205487273983,261992970493,261992970751,298835732263,313475201023,313532612461,346599907033,346599907327,357622112503,357623126911,523985940991,627065224921,693199814071,693199814623,693199814653,695376891757,1390753783807,2507801549023,2507801608063,2508253724671,2781507567613,2860461207007,2860461209197,3162724154221,4191887527903,4191887556607],[s84]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h85 : PLift (header w85=true) := ⟨by decide +kernel⟩
private def t85 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g85 : PLift (t85.Evidence w85 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x85 : PLift (Dead s85) := ⟨end_tree w85 (addKnown x84.down emptyKnown) h85.down t85 g85.down⟩
def s86 := point [61,73,16381,579583,1048573,2325613,3135487,4194271] [] 139 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x86 : PLift (Dead s86) := ⟨endWheel 100335582 [31975711,31981567,33548287,33554167,38273023] emptyKnown (by decide +kernel)⟩
def s87 := point [73,16381,131071,1048573,2325613,3135487,4636663,7995391] [] 154 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x87 : PLift (Dead s87) := ⟨endWheel 78368798406 [15990781,33548287,38273023,67108351,100335583,153064063,255852511,457781101,511705021,536866807,593492863,612366631,1023410041,1224512503,2147477503,2147483647,4294148101,4762855423,4898049901,9796099801,16374560767,19592200063,32749121311,68718952447] emptyKnown (by decide +kernel)⟩
def s88 := point [61,73,16381,131071,1048573,2325613,3135487,4636663] [] 137 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x88 : PLift (Dead s88) := ⟨endWheel 100335582 [31975711,31981567,33548287,38273023,67108351] emptyKnown (by decide +kernel)⟩
def s89 := point [73,16381,131071,579583,1048573,2325613,3135487,7995391] [] 151 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x89 : PLift (Dead s89) := ⟨endWheel 153064062 [15990781,33548287,38273023,67108351,100335583] emptyKnown (by decide +kernel)⟩
def s90 := point [73,1531,16381,1048573,2325613,4194271,4636663,7995391] [] 148 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x90 : PLift (Dead s90) := ⟨endWheel 4898908380 [15990781,33548287,33554167,38273023,153064063,255852511,511705021,593492863,612366631,1023410041,1073733343,1224512503,2147477503,2147483647,3210739711,4762855423,4898049901] emptyKnown (by decide +kernel)⟩
def s91 := point [73,16381,1048573,1162807,3135487,4194271,4636663,7995391] [] 158 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x91 : PLift (Dead s91) := ⟨endWheel 153064062 [15990781,33548287,33554167,38273023,100335583] emptyKnown (by decide +kernel)⟩
def s92 := point [61,73,1531,16381,131071,579583,1048573,1162807] [] 122 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x92 : PLift (Dead s92) := ⟨endWheel 15990780 [2325613,3135487,4194271,4636663,7995391] (addKnown x85.down (addKnown x86.down (addKnown x87.down (addKnown x88.down (addKnown x89.down (addKnown x90.down (addKnown x91.down emptyKnown))))))) (by decide +kernel)⟩
def s93 := point [61,73,191,761,1531,16381,131071,579583,1048573] [] 119 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x93 : PLift (Dead s93) := ⟨endWheel 7995390 [1169683,2970943,3135487,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s94 := point [61,73,1531,16381,131071,524287,579583,1162807] [] 121 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x94 : PLift (Dead s94) := ⟨endWheel 15990780 [2325613,3135487,4194271,4636663,7995391] emptyKnown (by decide +kernel)⟩
def s95 := point [61,73,191,761,1531,16381,131071,524287,579583] [] 118 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x95 : PLift (Dead s95) := ⟨endWheel 7995390 [1169683,2970943,3135487,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s96 := point [61,283,761,1531,16381,131071,892351,1048573] [] 114 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x96 : PLift (Dead s96) := ⟨endWheel 7995390 [2209663,2970943,3135487,3445807,4194271] emptyKnown (by decide +kernel)⟩
def s97 := point [61,283,761,1531,16381,131071,524287,892351] [] 113 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x97 : PLift (Dead s97) := ⟨endWheel 7995390 [2209663,2970943,3135487,3445807,4194271] emptyKnown (by decide +kernel)⟩
def s98 := point [61,73,283,1531,16381,131071,1048573,1162807] [] 111 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x98 : PLift (Dead s98) := ⟨endWheel 10577406 [2209663,2325613,3135487,4194271,7995391] emptyKnown (by decide +kernel)⟩
def s99 := point [61,73,191,283,761,1531,16381,131071,1048573] [] 108 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x99 : PLift (Dead s99) := ⟨endWheel 4194270 [1169683,2209663,2970943,3135487,3445807] emptyKnown (by decide +kernel)⟩
def s100 := point [61,73,283,1531,16381,131071,524287,1162807] [] 110 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x100 : PLift (Dead s100) := ⟨endWheel 10577406 [2209663,2325613,3135487,4194271,7995391] emptyKnown (by decide +kernel)⟩
def s101 := point [61,73,191,283,761,1531,16381,131071,524287] [] 107 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x101 : PLift (Dead s101) := ⟨endWheel 4194270 [1169683,2209663,2970943,3135487,3445807] emptyKnown (by decide +kernel)⟩
def s102 := point [1531,16381,131071,569983,579583,1162807] [] 109 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x102 : PLift (Dead s102) := ⟨endWheel 33554166 [2325613,3135487,4194271,4636663,33548287] emptyKnown (by decide +kernel)⟩
def s103 := point [191,761,1531,16381,131071,569983,579583] [] 106 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x103 : PLift (Dead s103) := ⟨endWheel 33554166 [1169683,3135487,4194271,4636663,33548287] emptyKnown (by decide +kernel)⟩
def s104 := point [191,283,761,1531,16381,131071,569983] [] 95 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x104 : PLift (Dead s104) := ⟨endRun 2 (by decide +kernel)⟩
def s105 := point [61,73,191,761,1531,16381,131071,579583] [] 99 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x105 : PLift (Dead s105) := ⟨endRun 2 (by decide +kernel)⟩
def s106 := point [61,73,191,283,761,1531,16381,131071] [] 88 1169683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x106 : PLift (Dead s106) := ⟨endRun 2 (by decide +kernel)⟩
def s107 := point [61,73,191,283,761,1531,16381,131071] [] 88 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x107 : PLift (Dead s107) := ⟨endWheel 1169682 [185683,195967,216211,223087,290701,499711,524287,569983,579583,892351,1048573,1162807] (addKnown x0.down (addKnown x1.down (addKnown x2.down (addKnown x3.down (addKnown x4.down (addKnown x11.down (addKnown x12.down (addKnown x13.down (addKnown x16.down (addKnown x22.down (addKnown x23.down (addKnown x24.down (addKnown x43.down (addKnown x44.down (addKnown x45.down (addKnown x46.down (addKnown x62.down (addKnown x63.down (addKnown x65.down (addKnown x66.down (addKnown x67.down (addKnown x68.down (addKnown x69.down (addKnown x70.down (addKnown x71.down (addKnown x72.down (addKnown x73.down (addKnown x74.down (addKnown x75.down (addKnown x76.down (addKnown x77.down (addKnown x78.down (addKnown x79.down (addKnown x80.down (addKnown x81.down (addKnown x82.down (addKnown x83.down (addKnown x92.down (addKnown x93.down (addKnown x94.down (addKnown x95.down (addKnown x96.down (addKnown x97.down (addKnown x98.down (addKnown x99.down (addKnown x100.down (addKnown x101.down (addKnown x102.down (addKnown x103.down (addKnown x104.down (addKnown x105.down (addKnown x106.down emptyKnown)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)⟩
def s108 := point [761,16381,149503,1729687,3135487,127926013] [] 119 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x108 : PLift (Dead s108) := ⟨endWheel 1254122061822 [9544422427,14169595903,16374529663,305421517663,817117528063] emptyKnown (by decide +kernel)⟩
def s109 := point [61,761,1531,16381,149503,1048573,55350013] [] 112 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x109 : PLift (Dead s109) := ⟨endWheel 3191865342 [1167319423,2046820351,2147477503,2147483647,3041689603] emptyKnown (by decide +kernel)⟩
def s110 := point [283,1531,149503,499711,9302431,16777183,33548287] [] 136 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x110 : PLift (Dead s110) := ⟨endWheel 25685917686 [887343103,2147483647,3210739711,7098744823,24481841311] emptyKnown (by decide +kernel)⟩
def s111 := point [16381,149503,579583,37209727,100335583,127926013] [] 138 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x111 : PLift (Dead s111) := ⟨endWheel 19444017403902 [1186985983,2147483647,16374529663,19051380223,151934205823,205487273983,1219065075973,1254122061823] emptyKnown (by decide +kernel)⟩
def s112 := point [1531,149503,4636663,9302431,33548287,127926013] [] 134 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x112 : PLift (Dead s112) := ⟨endWheel 51371835390 [593492863,2147483647,3210739711,16374529663,25685917687] emptyKnown (by decide +kernel)⟩
def s113 := point [149503,290701,524287,579583,3135487,7995391,33548287] [] 152 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x113 : PLift (Dead s113) := ⟨endWheel 3287790145536 [2147483647,2381422591,16374560767,152411045887,304822091647,304822091773,1254122061823,2430942658567] emptyKnown (by decide +kernel)⟩
def s114 := point [61,149503,524287,579583,9302431,33548287,100335583] [] 145 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x114 : PLift (Dead s114) := ⟨endWheel 8187265782 [1023408223,1167319423,1186985983,2046820351,2147483647] emptyKnown (by decide +kernel)⟩
def s115 := point [16381,149503,2325613,4636663,16777183,63963007,100335583] [] 160 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x115 : PLift (Dead s115) := ⟨endWheel 1254122061822 [593492863,2046816223,2147483647,4762855423,205487273983] emptyKnown (by decide +kernel)⟩
def s116 := point [61,191,283,761,1531,16381,149503] [] 82 185683
def w116 : WindowCase := ⟨s116,511705020,[185683,195967,216211,290701,499711,524287,579583,1048573,1162807,1169683,1729687,2209663,2325613,2970943,3135487,3445807,3459373,4636663,7995391,9302431,15990781,16777183,17732821,23767543,27675007,31975711,31981567,33548287,37209727,52548571,55350013,55350271,60964741,63963007,71350723,72957463,74419711,100335583,105510967,127926013,148839421,210194287,211021813,211021933,255852511,297678847,329074663,338474791,380278783,420388453,422043871,442802167,489501703,511611391,511703623],[s108,s109,s110,s111,s112,s113,s114,s115]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h116 : PLift (header w116=true) := ⟨by decide +kernel⟩
private def t116 : PrefixTree := (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g116 : PLift (t116.Evidence w116 0 0) := ⟨⟨⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩
def x116 : PLift (Dead s116) := ⟨end_tree w116 (addKnown x108.down (addKnown x109.down (addKnown x110.down (addKnown x111.down (addKnown x112.down (addKnown x113.down (addKnown x114.down (addKnown x115.down emptyKnown)))))))) h116.down t116 g116.down⟩
def s117 := point [73,191,16381,185683,195967,524287,579583] [] 110 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x117 : PLift (Dead s117) := ⟨endWheel 1224734430 [16777183,33548287,38273023,57110527,153064063,380278783,1186985983,1224512503] emptyKnown (by decide +kernel)⟩
def s118 := point [16381,185683,223087,524287,3135487,4636663] [] 121 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x118 : PLift (Dead s118) := ⟨endWheel 593492862 [16777183,33548287,100335583,114220543,380278783] emptyKnown (by decide +kernel)⟩
def s119 := point [73,761,16381,195967,499711,524287,1729687] [] 115 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x119 : PLift (Dead s119) := ⟨endWheel 2046816222 [63963007,127926013,153064063,596523547,1224512503,1224734431,1595929627,1831115647] emptyKnown (by decide +kernel)⟩
def s120 := point [61,761,16381,195967,223087,579583,1048573] [] 113 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x120 : PLift (Dead s120) := ⟨endWheel 6967453182 [31975711,31981567,33548287,114220543,511611391,511703623,596523547,913764343,1186985983,1764250651,2046820351,2147477503,2147483647,3041689603,3191865343,4092891007,6120441343] emptyKnown (by decide +kernel)⟩
def s121 := point [73,16381,195967,290701,499711,524287,579583] [] 122 15990781
def w121 : WindowCase := ⟨s121,346599907326,[33548287,37209727,38273023,63963007,127926013,153064063,1186985983,1224512503,1224734431,1831115647,2046816223,2147483647,2381422591,4898049901,4898937727,9796099801,16374529663,19051380223,19592200063,21662494207,38095784647,74708793343,78368798407,117191401471,151934205823,152411045887,173299953517,304822091647,304822091773,313475201023,313532612461,346599907033],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h121 : PLift (header w121=true) := ⟨by decide +kernel⟩
private def t121 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g121 : PLift (t121.Evidence w121 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x121 : PLift (Dead s121) := ⟨end_tree w121 emptyKnown h121.down t121 g121.down⟩
def s122 := point [16381,195967,290701,524287,569983,4636663] [] 119 15990781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x122 : PLift (Dead s122) := ⟨endWheel 152411045886 [16777183,33548287,37209727,593492863,2147483647,2381422591,19051380223,38095784647] emptyKnown (by decide +kernel)⟩
def s123 := point [61,73,191,283,761,1531,16381] [] 71 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x123 : PLift (Dead s123) := ⟨endWheel 15990780 [185683,195967,216211,223087,290701,499711,524287,569983,579583,892351,1048573,1162807,1169683,1729687,2209663,2325613,2970943,3135487,3445807,3459373,4636663,7995391,9302431,10577407] (addKnown x117.down (addKnown x118.down (addKnown x119.down (addKnown x120.down (addKnown x121.down (addKnown x122.down emptyKnown)))))) (by decide +kernel)⟩
def s124 := point [761,31231,149503,1048447,1048573,25083391,27675007,67108351] [] 166 400504843
def w124 : WindowCase := ⟨s124,26144544088062,[2147477503,2147483647,3191472667,3191865343,6382945333,8588877823,37353025543,51063562663,51063562687,76353842203,84242721307,102127125343,137422045183,226713657343,817017002743,817115190271,817117528063,1099376361463,1254122061823,1728636287233,2198746432261,2199006445567,3268068012031,4191721820161,5015871098911,8795010891703,8796067856383,10031742197821,13073843044351,13829090297863,14212826219491,21566136654847],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h124 : PLift (header w124=true) := ⟨by decide +kernel⟩
private def t124 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g124 : PLift (t124.Evidence w124 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x124 : PLift (Dead s124) := ⟨end_tree w124 emptyKnown h124.down t124 g124.down⟩
def s125 := point [283,31231,131071,149503,524221,524287,1162807,25083391] [] 149 400504843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x125 : PLift (Dead s125) := ⟨endWheel 346598187006 [802668511,1131311743,2147483647,8186956801,18100987903,25685392351,32743892101,37353025543,42121520767,68718952447,144807903103,274842779647] emptyKnown (by decide +kernel)⟩
def s126 := point [31231,48991,131071,149503,524287,579583,2096893,37209727] [] 158 400504843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x126 : PLift (Dead s126) := ⟨endWheel 37353025542 [1186985983,2147483647,8186956801,12842598721,19051380223] emptyKnown (by decide +kernel)⟩
def s127 := point [191,283,761,8191,31231,48991,131071,149503] [] 112 185683
def w127 : WindowCase := ⟨s127,400504842,[216211,262111,290701,524221,524287,579583,1048447,1048573,1162807,1729687,2096893,2325613,3445807,3459373,4194271,4636663,9302431,16777183,25083391,27675007,33554167,37209727,37429123,55350013,55350271,67108351,74419711,95067163,148839421,297678847,329074663,338474791],[s124,s125,s126]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h127 : PLift (header w127=true) := ⟨by decide +kernel⟩
private def t127 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g127 : PLift (t127.Evidence w127 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x127 : PLift (Dead s127) := ⟨end_tree w127 (addKnown x124.down (addKnown x125.down (addKnown x126.down emptyKnown))) h127.down t127 g127.down⟩
def s128 := point [73,191,283,761,8191,31231,48991,131071] [] 101 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x128 : PLift (Dead s128) := ⟨endWheel 27675006 [216211,223087,262111,290701,524221,524287,579583,892351,1048447,1048573,1162807,1729687,2096893,2325613,3445807,3459373,4194271,4636663,9302431,10577407,16777183,18238903,21154813,25083391] emptyKnown (by decide +kernel)⟩
def s129 := point [191,283,761,8191,31231,48991,149503] [] 95 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x129 : PLift (Dead s129) := ⟨endWheel 1162806 [216211,262111,290701,524221,524287,579583,1048447,1048573] emptyKnown (by decide +kernel)⟩
def s130 := point [73,191,283,761,8191,31231,48991] [] 84 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x130 : PLift (Dead s130) := ⟨endWheel 524286 [216211,223087,262111,290701,524221] emptyKnown (by decide +kernel)⟩
def s131 := point [191,283,761,1531,8191,31231,131071,149503] [] 107 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x131 : PLift (Dead s131) := ⟨endWheel 524286 [195967,216211,262111,290701,524221] emptyKnown (by decide +kernel)⟩
def s132 := point [73,191,283,761,1531,8191,31231,131071] [] 96 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x132 : PLift (Dead s132) := ⟨endWheel 524220 [195967,216211,223087,262111,290701] emptyKnown (by decide +kernel)⟩
def s133 := point [191,283,761,1531,8191,31231,149503] [] 90 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x133 : PLift (Dead s133) := ⟨endWheel 524286 [195967,216211,262111,290701,524221] emptyKnown (by decide +kernel)⟩
def s134 := point [73,191,283,761,1531,8191,31231] [] 79 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x134 : PLift (Dead s134) := ⟨endWheel 524220 [195967,216211,223087,262111,290701] emptyKnown (by decide +kernel)⟩
def s135 := point [61,191,283,761,8191,48991,131071,149503] [] 103 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x135 : PLift (Dead s135) := ⟨endWheel 524220 [185683,216211,262111,290701,499711] emptyKnown (by decide +kernel)⟩
def s136 := point [61,73,191,283,761,8191,48991,131071] [] 92 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x136 : PLift (Dead s136) := ⟨endWheel 499710 [185683,216211,223087,262111,290701] emptyKnown (by decide +kernel)⟩
def s137 := point [61,191,283,761,8191,48991,149503] [] 86 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x137 : PLift (Dead s137) := ⟨endWheel 524220 [185683,216211,262111,290701,499711] emptyKnown (by decide +kernel)⟩
def s138 := point [61,73,191,283,761,8191,48991] [] 75 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x138 : PLift (Dead s138) := ⟨endWheel 499710 [185683,216211,223087,262111,290701] emptyKnown (by decide +kernel)⟩
def s139 := point [61,191,283,761,1531,8191,131071,149503] [] 98 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x139 : PLift (Dead s139) := ⟨endWheel 499710 [185683,195967,216211,262111,290701] emptyKnown (by decide +kernel)⟩
def s140 := point [61,73,191,283,761,1531,8191,131071] [] 87 185683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x140 : PLift (Dead s140) := ⟨endWheel 290700 [185683,195967,216211,223087,262111] emptyKnown (by decide +kernel)⟩
def s141 := point [61,73,191,283,761,1531,8191] [] 70 9343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x141 : PLift (Dead s141) := ⟨endWheel 185682 [16381,31231,48991,131071,149503] (addKnown x107.down (addKnown x116.down (addKnown x123.down (addKnown x127.down (addKnown x128.down (addKnown x129.down (addKnown x130.down (addKnown x131.down (addKnown x132.down (addKnown x133.down (addKnown x134.down (addKnown x135.down (addKnown x136.down (addKnown x137.down (addKnown x138.down (addKnown x139.down (addKnown x140.down emptyKnown))))))))))))))))) (by decide +kernel)⟩
def s142 := point [61,73,191,283,761,1531] [] 57 9343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x142 : PLift (Dead s142) := ⟨endWheel 185682 [9343,31231,48991,131071,149503] emptyKnown (by decide +kernel)⟩
def s143 := point [73,191,283,383,761,1951,8191] [] 73 9343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x143 : PLift (Dead s143) := ⟨endWheel 524220 [9343,15607,16381,98047,131071,149503,216211,223087,249727,262111,290701,499423] emptyKnown (by decide +kernel)⟩
def s144 := point [73,191,283,383,761,1951] [] 60 9343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x144 : PLift (Dead s144) := ⟨endRun 3 (by decide +kernel)⟩
def s145 := point [61,73,191,283,383,761] [] 55 762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x145 : PLift (Dead s145) := ⟨endWheel 9342 [1531,1951,3061,6121,8191] (addKnown x141.down (addKnown x142.down (addKnown x143.down (addKnown x144.down emptyKnown)))) (by decide +kernel)⟩
end OMA.QA761

namespace OMA.SixtyOne
open Finset ElevenCensusReplay ElevenReplaySound
theorem exclude_761 {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(61+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*61)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (61+1 : ℕ).factorization 3 = 5) :
    ¬Begins R [71,73,127,191,283,383,761] := by
  intro ord
  have r := live_from_h4 ha pr bal unused budget
  have live := follow_prefix (s:=along [2,1,1,1] [31,61]) r ord (by decide)
  exact OMA.QA761.x145.down ha _ live
end OMA.SixtyOne

namespace OMA.QA1523
open OMA.SixtyOneDivision
open OMA.SixtyOneDirect OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.SixtyOneWindow
def s0 := point [191,283,1523,1951,3061,131071,149503] [] 92 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x0 : PLift (Dead s0) := ⟨endWheel 338474790 [2338603,3995647,4194271,6896143,24952831,33554167,47776087,55350271,67108351,70673023,190167871,255721471] emptyKnown (by decide +kernel)⟩
def s1 := point [73,1523,1951,3061,131071,524287,3459373] [] 106 4194271
def w1 : WindowCase := ⟨s1,194731900926,[16777183,24952831,28601983,38273023,47776087,67108351,190167871,228815863,255721471,380335741,505068457,511442941,536866807,1224734431,2147483647,3042685951,4091543551,4773788671,4898937727,6975308701,8081095327,9547577341,12170743807,12775752511,12838666591,16162190623,16366174207,16703558071,24341487487,24341487607,25551699967,29288430463,32732348413,48682974973,51103010047,51103302463,68718952447,102206020087,130929393631,149340200263,149341054801,152012646451],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1 : PLift (header w1=true) := ⟨by decide +kernel⟩
private def t1 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g1 : PLift (t1.Evidence w1 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x1 : PLift (Dead s1) := ⟨end_tree w1 emptyKnown h1.down t1 g1.down⟩
def s2 := point [73,1523,3061,131071,524287,1729687,3995647] [] 116 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x2 : PLift (Dead s2) := ⟨endWheel 2147483646 [16777183,24952831,28601983,38273023,67108351,228815863,536866807,1224734431] emptyKnown (by decide +kernel)⟩
def s3 := point [73,1951,3061,16777183,24952831,1073733343,14169595903] [] 150 291051922003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x3 : PLift (Dead s3) := ⟨endWheel 29019332409342 [1047435149311,10032964356991,16758962388991,24925682319871,26293789786111] emptyKnown (by decide +kernel)⟩
def s4 := point [73,1523,1951,3061,131071,524287,1729687] [] 105 4194271
def w4 : WindowCase := ⟨s4,291051922002,[4194271,16777183,24952831,28601983,33554167,38273023,47776087,67108351,190167871,228815863,255721471,380335741,511442941,536866807,1073733343,1224734431,2147483647,3042685951,4091543551,4773788671,4898908381,4898937727,6749238673,6975308701,9547577341,12170743807,12775752511,12838666591,14169595903,16366174207,16703558071,24341487487,24341487607,25551699967,29288430463,32732348413,48682974973,51103010047,51103302463,53993909383,64648781311,68718952447,102206020087,130929393631,137437872127,149340200263,149341054801,152012646451,156765068191,194731900927,204411985363,222116072743,258595125247,261858787261,261858787327],[s3]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h4 : PLift (header w4=true) := ⟨by decide +kernel⟩
private def t4 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g4 : PLift (t4.Evidence w4 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x4 : PLift (Dead s4) := ⟨end_tree w4 (addKnown x3.down emptyKnown) h4.down t4 g4.down⟩
def s5 := point [73,1523,3061,131071,216211,524287,3995647] [] 113 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x5 : PLift (Dead s5) := ⟨endWheel 33554166 [4194271,16777183,24952831,27675007,28601983] emptyKnown (by decide +kernel)⟩
def s6 := point [73,1523,1951,3061,131071,216211] [] 83 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x6 : PLift (Dead s6) := ⟨endWheel 4194270 [524287,1048573,1729687,3459373,3995647] (addKnown x1.down (addKnown x2.down (addKnown x4.down (addKnown x5.down emptyKnown)))) (by decide +kernel)⟩
def s7 := point [283,1523,1951,3061,131071,223087] [] 85 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x7 : PLift (Dead s7) := ⟨endWheel 380335740 [524287,579583,1048573,3995647,4194271,4636663,6896143,16777183,24952831,33554167,47776087,67108351,70673023,114220543,126267241,190167871,255721471] emptyKnown (by decide +kernel)⟩
def s8 := point [73,191,283,1523,3061,131071,249727] [] 88 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x8 : PLift (Dead s8) := ⟨endWheel 228815862 [524287,579583,892351,1048573,2338603,4194271,4636663,6896143,10577407,16777183,21154813,24952831,28601983,33554167,38273023,55350271,57110527,67108351,114220927,125854627,127860223,141345481,169238527,169881511] emptyKnown (by decide +kernel)⟩
def s9 := point [73,191,283,1523,1951,3061,131071] [] 81 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x9 : PLift (Dead s9) := ⟨endWheel 3995646 [524287,579583,892351,1048573,2338603] emptyKnown (by decide +kernel)⟩
def s10 := point [1523,1951,3061,149503,216211] [] 77 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x10 : PLift (Dead s10) := ⟨endWheel 380335740 [524287,1048573,1729687,3459373,3995647,16777183,24952831,27675007,47776087,55350013,190167871,255721471] emptyKnown (by decide +kernel)⟩
def s11 := point [191,283,1523,3061,149503,249727] [] 82 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x11 : PLift (Dead s11) := ⟨endWheel 55350270 [524287,579583,1048573,2338603,4636663,6896143,16777183,24952831] emptyKnown (by decide +kernel)⟩
def s12 := point [191,283,1523,1951,3061,149503] [] 75 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x12 : PLift (Dead s12) := ⟨endWheel 4636662 [524287,579583,1048573,2338603,3995647] emptyKnown (by decide +kernel)⟩
def s13 := point [283,1523,3061,223087,249727] [] 75 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x13 : PLift (Dead s13) := ⟨endWheel 16777182 [524287,579583,1048573,4636663,6896143] emptyKnown (by decide +kernel)⟩
def s14 := point [73,191,283,1523,3061,249727] [] 71 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x14 : PLift (Dead s14) := ⟨endWheel 4636662 [524287,579583,892351,1048573,2338603] emptyKnown (by decide +kernel)⟩
def s15 := point [73,191,283,1523,1951,3061] [] 64 8191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x15 : PLift (Dead s15) := ⟨endWheel 524286 [131071,149503,216211,223087,249727] (addKnown x0.down (addKnown x6.down (addKnown x7.down (addKnown x8.down (addKnown x9.down (addKnown x10.down (addKnown x11.down (addKnown x12.down (addKnown x13.down (addKnown x14.down emptyKnown)))))))))) (by decide +kernel)⟩
def s16 := point [149503,216211,249727,262111,1048573,4194271,24948607,25083391] [] 171 100335583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x16 : PLift (Dead s16) := ⟨endWheel 2147483646 [127860223,798355423,802668511,2045763583,2147477503] emptyKnown (by decide +kernel)⟩
def s17 := point [48991,149503,194911,249727,262111,1048573,33554167,55350013] [] 166 100335583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x17 : PLift (Dead s17) := ⟨endWheel 16366108542 [127860223,1073733343,2045763583,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s18 := point [149503,249727,262111,3459373,16777183,24948607,25083391,33554167] [] 182 100335583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x18 : PLift (Dead s18) := ⟨endWheel 2147483646 [127860223,798355423,802668511,1073733343,2045763583] emptyKnown (by decide +kernel)⟩
def s19 := point [73,191,283,1531,1951,6091] [] 65 8191
def w19 : WindowCase := ⟨s19,100335582,[8191,9343,15607,16381,48991,131071,149503,194911,195967,216211,223087,249727,262111,499423,524221,524287,579583,892351,1048447,1048573,1169683,1729687,2096893,3135487,3459373,3995647,4194271,4636663,9114487,10577407,12474367,16777183,21154813,23895847,24948607,25083391,27675007,32570701,33548287,33554167,36457951,37429123,38273023,47694991,47788633,47791693,55350013,55350271,57110527,63918661,63926143,67108351,70673023,80611417,100323367],[s16,s17,s18]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h19 : PLift (header w19=true) := ⟨by decide +kernel⟩
private def t19 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g19 : PLift (t19.Evidence w19 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x19 : PLift (Dead s19) := ⟨end_tree w19 (addKnown x16.down (addKnown x17.down (addKnown x18.down emptyKnown))) h19.down t19 g19.down⟩
def s20 := point [73,191,283,1523,1531,1951] [] 63 8191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x20 : PLift (Dead s20) := ⟨endWheel 1048446 [8191,9343,15607,16381,48991,131071,149503,195967,216211,223087,249727,262111,499423,524221,524287,579583,892351] emptyKnown (by decide +kernel)⟩
def s21 := point [61,191,283,6091,6121,16381,131071,149503] [] 104 499711
def w21 : WindowCase := ⟨s21,3192853470,[499711,524287,579583,783487,1048573,2209663,4194271,4636663,7995391,12474367,12535807,15990781,16777183,31975711,31981567,33548287,33554167,47558527,55350271,60964741,63963007,67108351,72957463,74566021,127926013,255850591,255852511,338474791,442802167,443453641,511611391,511701181,511703623,511705021,536866807,593492863,764684287,845334583,1023408223,1023410041,1073733343,1167319423,1186985983,1193056351,1197169663,1250669257,1312175911,1950871711,1950875281,2046816223,2046820351,2147477503,2147483647,2501338513,3043745791],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h21 : PLift (header w21=true) := ⟨by decide +kernel⟩
private def t21 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g21 : PLift (t21.Evidence w21 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x21 : PLift (Dead s21) := ⟨end_tree w21 emptyKnown h21.down t21 g21.down⟩
def s22 := point [191,524287,21154813,24948607,536866807,2147483647,12834316927,16374529663] [] 212 43325063167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x22 : PLift (Dead s22) := ⟨endRun 2 (by decide +kernel)⟩
def s23 := point [191,6121,16381,524287,21154813,24948607,536866807,2147483647,16374529663] [] 205 43325063167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x23 : PLift (Dead s23) := ⟨endRun 2 (by decide +kernel)⟩
def s24 := point [191,283,12535807,16777183,38273023,63963007,798355423,4294148101] [] 185 43325063167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x24 : PLift (Dead s24) := ⟨endWheel 3127535190270 [137412739231,226714714111,274825478461,451869169417,1813717712887] emptyKnown (by decide +kernel)⟩
def s25 := point [131071,12535807,16777183,55350271,798355423,1224512503,2046816223,2147483647] [] 221 43325063167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x25 : PLift (Dead s25) := ⟨endRun 2 (by decide +kernel)⟩
def s26 := point [73,191,283,6121,16381,131071,194911,499711,524287] [] 130 4194271
def w26 : WindowCase := ⟨s26,43325063166,[10577407,12535807,16777183,21154813,24948607,33548287,38273023,55350271,57110527,63963007,67108351,127926013,153064063,169238527,252907477,338477053,442802167,536866807,676830157,798355423,1197169663,1224512503,1224734431,2046816223,2147483647,2707320631,2707816063,3209166847,3541768771,3655073791,4294148101,4898049901,4898937727,6117462061,6386843383,6418333183,6418333693,9544401847,9796099801,10870576291,12354410791,12834316927,14120911561,14641823743,16186078591,16374529663,19060735747,19592200063,21662366311,21662531017,21741152581,24708824941,28381067047,29283645151,43317130111],[s22,s23,s24,s25]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h26 : PLift (header w26=true) := ⟨by decide +kernel⟩
private def t26 : PrefixTree := (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf))) (.fork .leaf .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g26 : PLift (t26.Evidence w26 0 0) := ⟨⟨⟨(PrefixTree.accept (by decide +kernel)),⟨(PrefixTree.accept (by decide +kernel)),⟨⟨(PrefixTree.accept (by decide +kernel)),⟨⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩,(PrefixTree.accept (by decide +kernel))⟩⟩⟩,⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩⟩⟩
def x26 : PLift (Dead s26) := ⟨end_tree w26 (addKnown x22.down (addKnown x23.down (addKnown x24.down (addKnown x25.down emptyKnown)))) h26.down t26 g26.down⟩
def s27 := point [4194271,24948607,33548287,2046816223,2147483647,29283645151,113357161471] [] 214 173299915993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x27 : PLift (Dead s27) := ⟨endWheel 68679215411667462 [3748306579327,4191879624703,7496613158653,14857949868326911,26783456892358687] emptyKnown (by decide +kernel)⟩
def s28 := point [191,579583,24948607,33548287,2046816223,2147483647,29283645151,137437872127] [] 219 173299915993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x28 : PLift (Dead s28) := ⟨endWheel 116077733347326 [1640377041151,3748306579327,4191879624703,7496613158653,77790313447423] emptyKnown (by decide +kernel)⟩
def s29 := point [73,191,16381,24948607,33554167,63963007,1186985983,6418333183] [] 175 173299915993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x29 : PLift (Dead s29) := ⟨endWheel 11091197025150 [233119783807,693199814071,3127535190271,6562658198527,10031206498303] emptyKnown (by decide +kernel)⟩
def s30 := point [191,16381,12535807,24948607,33554167,2046816223,2147483647,21662494207] [] 200 173299915993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x30 : PLift (Dead s30) := ⟨endWheel 268231172391702 [693199814623,4191879624703,6562658198527,156886677612787,156915409682431] emptyKnown (by decide +kernel)⟩
def s31 := point [73,191,6121,16381,131071,194911,499711,579583] [] 122 4194271
def w31 : WindowCase := ⟨s31,173299915992,[4194271,4636663,12535807,24948607,33548287,33554167,38273023,57110527,63963007,67108351,127926013,153064063,536866807,593492863,798355423,1073733343,1186985983,1197169663,1224512503,2046816223,2147483647,3209166847,3655073791,4294148101,4898049901,4898908381,6117462061,6386843383,6418333183,6418333693,9544401847,9796099801,10870576291,12834316927,14641823743,16374529663,19060735747,19592200063,21662494207,21741152581,29283645151,43632442627,51094359361,58279945951,68718952447,74708793343,76604829163,78368798407,86649957997,102693339103,113357161471,137412739231,137437872127,151934205823,156765068191],[s27,s28,s29,s30]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h31 : PLift (header w31=true) := ⟨by decide +kernel⟩
private def t31 : PrefixTree := (.fork .leaf .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g31 : PLift (t31.Evidence w31 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩⟩
def x31 : PLift (Dead s31) := ⟨end_tree w31 (addKnown x27.down (addKnown x28.down (addKnown x29.down (addKnown x30.down emptyKnown)))) h31.down t31 g31.down⟩
def s32 := point [73,191,283,16381,131071,194911,499711,783487] [] 118 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x32 : PLift (Dead s32) := ⟨endWheel 33554166 [4194271,10577407,21154813,24948607,33548287] emptyKnown (by decide +kernel)⟩
def s33 := point [191,283,6121,16381,131071,194911,524287,569983] [] 124 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x33 : PLift (Dead s33) := ⟨endWheel 28381067046 [4194271,12535807,16777183,24948607,33548287,33554167,55350271,67108351,442802167,536866807,798355423,1073733343,1197169663,2147483647,3209166847,3541768771,4294148101,6386843383,6418333183,6418333693,9544401847,12834316927,14120911561,19060735747] emptyKnown (by decide +kernel)⟩
def s34 := point [191,4194271,4636663,511611391,798355423,1224734431,3209166847] [] 181 173299915993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x34 : PLift (Dead s34) := ⟨endRun 2 (by decide +kernel)⟩
def s35 := point [61,73,191,6121,16381,194911,524287,4194271,4636663] [] 136 16777183
def w35 : WindowCase := ⟨s35,173299915992,[24948607,31975711,31981567,33548287,33554167,38273023,57110527,153064063,511611391,593492863,764684287,798355423,1023408223,1073733343,1197169663,1224512503,1224734431,2046820351,2147483647,3209166847,3655073791,4092891007,4564209343,4669300021,4898049901,4898908381,4898937727,6386843383,6418333693,8187265783,9338600041,9544401847,9796099801,10870576291,12232708321,12834316927,14641823743,18677235223,19060735747,19592200063,21741152581,32748867967,43632442627,58279945951,73027349503,74695262743,76604829163,78368798407,86649957997,97399365631,102693339103,137437872127,149416710103,149417600671,156765068191],[s34]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h35 : PLift (header w35=true) := ⟨by decide +kernel⟩
private def t35 : PrefixTree := (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g35 : PLift (t35.Evidence w35 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨(PrefixTree.accept (by decide +kernel)),⟨⟨(PrefixTree.accept (by decide +kernel)),⟨⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩,(PrefixTree.accept (by decide +kernel))⟩⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩⟩
def x35 : PLift (Dead s35) := ⟨end_tree w35 (addKnown x34.down emptyKnown) h35.down t35 g35.down⟩
def s36 := point [191,524287,12535807,511705021,1186985983,2147483647,6386843383,19592200063,137437872127] [] 253 4191887556607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x36 : PLift (Dead s36) := ⟨endRun 2 (by decide +kernel)⟩
def s37 := point [73,191,16381,524287,579583,4194271,7995391,12535807,24948607] [] 168 153064063
def w37 : WindowCase := ⟨s37,4191887556606,[153064063,255852511,511705021,798355423,1023410041,1186985983,1224512503,1224734431,2147483647,3655073791,4898937727,6386843383,6418333183,16374560767,19060735747,19592200063,21662494207,29283645151,32749121311,58279945951,97735659583,113357161471,130996485247,137437872127,151934205823,173299953517,195471318403,233119783807,261992970493,261992970751,298835732263,313475201023,313532612461,346599907033,346599907327,390942636043,410168594431,523985940991,609943543903,627065224921,693199814071,693199814623,693199814653,820332299263,935697105283,1254128058367,2430942658567,2507801608063,2792476376323,2860461207007,2860461209197,3162724154221,3742766115391,3748306579327,4191887527903],[s36]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h37 : PLift (header w37=true) := ⟨by decide +kernel⟩
private def t37 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g37 : PLift (t37.Evidence w37 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x37 : PLift (Dead s37) := ⟨end_tree w37 (addKnown x36.down emptyKnown) h37.down t37 g37.down⟩
def s38 := point [194911,524287,579583,4194271,7995391,12535807,33548287,57110527] [] 184 153064063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x38 : PLift (Dead s38) := ⟨endWheel 130996485246 [255852511,511705021,1023410041,1186985983,2147483647,6418333183,16374560767,32749121311] emptyKnown (by decide +kernel)⟩
def s39 := point [16381,194911,524287,579583,7995391,12535807,33554167,57110527] [] 176 153064063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x39 : PLift (Dead s39) := ⟨endWheel 4191887527902 [255852511,511705021,1023410041,1073733343,1186985983,2147483647,6418333183,16374560767,32749121311,130996485247,151934205823,261992970493,261992970751,408683147647,467849437183,523985940991,2430942658567] emptyKnown (by decide +kernel)⟩
def s40 := point [73,191,16381,194911,524287,579583,7995391,12535807,33554167] [] 164 153064063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x40 : PLift (Dead s40) := ⟨endWheel 1186985982 [153064063,255852511,511705021,1023410041,1073733343] emptyKnown (by decide +kernel)⟩
def s41 := point [73,191,16381,194911,524287,579583,4194271,7995391,12535807] [] 161 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x41 : PLift (Dead s41) := ⟨endWheel 153064062 [24948607,33548287,33554167,38273023,57110527] (addKnown x37.down (addKnown x38.down (addKnown x39.down (addKnown x40.down emptyKnown)))) (by decide +kernel)⟩
def s42 := point [191,6121,194911,579583,4194271,15990781,16777183,153064063] [] 163 1073733343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x42 : PLift (Dead s42) := ⟨endWheel 6418333692 [1186985983,1197169663,1224512503,2147483647,3209166847] emptyKnown (by decide +kernel)⟩
def s43 := point [73,191,6121,524287,579583,4194271,15990781,33548287,798355423] [] 174 1073733343
def w43 : WindowCase := ⟨s43,821546712702,[1186985983,1197169663,1224734431,2147483647,3209166847,3655073791,4898049901,4898937727,6386843383,6418333693,9796099801,14641823743,21662494207,78368798407,102693339103,113357161471,137437872127,151934205823,173299953517,174786770797,205385062327,313532612461,346599907033,346599907327,349573541593,410168594431,627065224921,693199814071,693199814623,693199814653,783036564007,820332299263],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h43 : PLift (header w43=true) := ⟨by decide +kernel⟩
private def t43 : PrefixTree := (.fork .leaf .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g43 : PLift (t43.Evidence w43 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩⟩
def x43 : PLift (Dead s43) := ⟨end_tree w43 emptyKnown h43.down t43 g43.down⟩
def s44 := point [191,4194271,15990781,24948607,33548287,1186985983,1224734431,2147483647,3209166847] [] 235 6418333693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x44 : PLift (Dead s44) := ⟨endWheel 19614427768860 [6418333693,19060735747,102693339103,137437872127,151934205823,609943543903,820332299263,821546712703,935697105283,1640377041151,9807213884431,19447578345343] emptyKnown (by decide +kernel)⟩
def s45 := point [73,191,6121,524287,579583,4194271,15990781,24948607,33548287] [] 169 1073733343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x45 : PLift (Dead s45) := ⟨endWheel 6418333692 [1186985983,1197169663,1224734431,2147483647,3209166847,3655073791,4898049901,4898937727] (addKnown x44.down emptyKnown) (by decide +kernel)⟩
def s46 := point [73,191,6121,16381,524287,579583,15990781,33554167,798355423] [] 166 1073733343
def w46 : WindowCase := ⟨s46,821546712702,[1073733343,1186985983,1197169663,1224734431,2147483647,3209166847,3655073791,4898908381,4898937727,6386843383,6418333693,12834316927,14641823743,21662494207,76604829163,102693339103,113357161471,151934205823,156765068191,173299953517,174786770797,313532612461,346599907033,346599907327,349573541593,410168594431,523889967121,627065224921,693199814071,693199814623,693199814653,783036564007],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h46 : PLift (header w46=true) := ⟨by decide +kernel⟩
private def t46 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g46 : PLift (t46.Evidence w46 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x46 : PLift (Dead s46) := ⟨end_tree w46 emptyKnown h46.down t46 g46.down⟩
def s47 := point [73,191,6121,16381,524287,579583,15990781,24948607,33554167] [] 161 1073733343
def w47 : WindowCase := ⟨s47,12528585024126,[1073733343,1186985983,1197169663,1224734431,2147483647,3209166847,3655073791,4898908381,4898937727,6418333693,12834316927,14641823743,19060735747,21662494207,58279945951,76604829163,102693339103,113357161471,151934205823,156765068191,173299953517,174786770797,233119783807,305420846893,313532612461,346599907033,346599907327,349573541593,410168594431,523889967121,609943543903,627065224921,693199814071,693199814623,693199814653,783036564007,821546712703,935697105283,1047779934241,1254128058367,1566073128013,2430942658567,2792476376323,3162724154221,3281329096207,5015593682647,6562658198527,6562697510911,6571170266623,9807195181711,9807213884431,10031206498303,10032964356991,11091197025151,11443918530271],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h47 : PLift (header w47=true) := ⟨by decide +kernel⟩
private def t47 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g47 : PLift (t47.Evidence w47 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x47 : PLift (Dead s47) := ⟨end_tree w47 emptyKnown h47.down t47 g47.down⟩
def s48 := point [191,6121,16381,524287,579583,4194271,15990781,38273023,798355423] [] 182 1073733343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x48 : PLift (Dead s48) := ⟨endWheel 6418333692 [1186985983,1197169663,2147483647,3209166847,6386843383] emptyKnown (by decide +kernel)⟩
def s49 := point [73,191,6121,16381,194911,524287,579583,4194271,15990781] [] 151 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x49 : PLift (Dead s49) := ⟨endWheel 1073733342 [16777183,24948607,33548287,33554167,38273023,57110527,153064063,798355423] (addKnown x42.down (addKnown x43.down (addKnown x45.down (addKnown x46.down (addKnown x47.down (addKnown x48.down emptyKnown)))))) (by decide +kernel)⟩
def s50 := point [73,191,6121,579583,4194271,16777183,24948607,33548287,255852511] [] 178 511705021
def w50 : WindowCase := ⟨s50,34203300263646,[798355423,1186985983,1197169663,2147483647,3209166847,3655073791,4898049901,6386843383,6418333693,9796099801,14641823743,19060735747,21662494207,58279945951,78368798407,102693339103,113357161471,137437872127,151934205823,173299953517,174786770797,195471318403,205385062327,233119783807,305420846893,313532612461,346599907033,346599907327,349573541593,609943543903,627065224921,693199814071,693199814623,693199814653,820332299263,821545097143,821546712703,1640377041151,2507801549023,2792476376323,3162724154221,3281348559871,3742766115391,7484220247963,9807213884431,11091197025151,13144643988991,19447540109377,19447578345343,19614427768861,22182394050301,26289494806573,29942128923127,29986455018367,29986455025663],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h50 : PLift (header w50=true) := ⟨by decide +kernel⟩
private def t50 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g50 : PLift (t50.Evidence w50 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x50 : PLift (Dead s50) := ⟨end_tree w50 emptyKnown h50.down t50 g50.down⟩
def s51 := point [73,191,6121,579583,4194271,7995391,16777183,24948607,33548287] [] 173 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x51 : PLift (Dead s51) := ⟨endWheel 3655073790 [798355423,1186985983,1197169663,2147483647,3209166847] emptyKnown (by decide +kernel)⟩
def s52 := point [73,191,6121,16381,579583,16777183,24948607,33554167,255852511] [] 170 511705021
def w52 : WindowCase := ⟨s52,9807213884430,[798355423,1073733343,1186985983,1197169663,2147483647,3209166847,3655073791,4898908381,6386843383,6418333693,12834316927,14641823743,19060735747,21662494207,58279945951,76604829163,102693339103,113357161471,151934205823,156765068191,173299953517,174786770797,195471318403,233119783807,305420846893,313532612461,346599907033,346599907327,349573541593,609943543903,627065224921,693199814071,693199814623,693199814653,821545097143,821546712703,2792476376323,3162724154221,3281329096207,3281348559871,6562658198527,6571170266623],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h52 : PLift (header w52=true) := ⟨by decide +kernel⟩
private def t52 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g52 : PLift (t52.Evidence w52 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x52 : PLift (Dead s52) := ⟨end_tree w52 emptyKnown h52.down t52 g52.down⟩
def s53 := point [73,191,6121,16381,579583,7995391,16777183,24948607,33554167] [] 165 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x53 : PLift (Dead s53) := ⟨endWheel 6386843382 [798355423,1073733343,1186985983,1197169663,2147483647,3209166847,3655073791,4898908381] emptyKnown (by decide +kernel)⟩
def s54 := point [191,6121,16381,579583,4194271,16777183,24948607,38273023,255852511] [] 186 511705021
def w54 : WindowCase := ⟨s54,9807213884430,[511705021,798355423,1023410041,1186985983,1197169663,2147483647,3209166847,6386843383,6418333693,12834316927,19060735747,32749121311,76604829163,102693339103,113357161471,130996485247,137437872127,151934205823,195471318403,205385062327,261992970493,261992970751,305420846893,390942636043,523985940991,609943543903,820332299263,821545097143,821546712703,3281348559871,4191887527903,6571170266623],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h54 : PLift (header w54=true) := ⟨by decide +kernel⟩
private def t54 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g54 : PLift (t54.Evidence w54 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x54 : PLift (Dead s54) := ⟨end_tree w54 emptyKnown h54.down t54 g54.down⟩
def s55 := point [73,191,6121,194911,579583,16777183,33548287,33554167,255852511] [] 174 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x55 : PLift (Dead s55) := ⟨endWheel 2147483646 [511705021,1023410041,1073733343,1186985983,1197169663] emptyKnown (by decide +kernel)⟩
def s56 := point [191,6121,524287,579583,24948607,33548287,33554167,38273023,255852511] [] 195 511705021
def w56 : WindowCase := ⟨s56,9807213884430,[511705021,798355423,1023410041,1073733343,1186985983,1197169663,2147483647,3209166847,6386843383,6418333693,19060735747,32749121311,102693339103,113357161471,130996485247,151934205823,195471318403,261992970493,261992970751,305420846893,390942636043,410168594431,523985940991,609943543903,821546712703,1640377041151,2430942658567,3281329096207,4191887527903,6562658198527,6562697510911,9807195181711],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h56 : PLift (header w56=true) := ⟨by decide +kernel⟩
private def t56 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g56 : PLift (t56.Evidence w56 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x56 : PLift (Dead s56) := ⟨end_tree w56 emptyKnown h56.down t56 g56.down⟩
def s57 := point [191,6121,524287,579583,7995391,24948607,33548287,33554167,38273023] [] 190 511705021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x57 : PLift (Dead s57) := ⟨endWheel 3209166846 [798355423,1073733343,1186985983,1197169663,2147483647] emptyKnown (by decide +kernel)⟩
def s58 := point [73,191,6121,16381,194911,524287,579583,4194271,7995391] [] 150 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x58 : PLift (Dead s58) := ⟨endWheel 511705020 [16777183,24948607,33548287,33554167,38273023,57110527,153064063,255852511] (addKnown x50.down (addKnown x51.down (addKnown x52.down (addKnown x53.down (addKnown x54.down (addKnown x55.down (addKnown x56.down (addKnown x57.down emptyKnown)))))))) (by decide +kernel)⟩
def s59 := point [12535807,16777183,33548287,57110527,798355423,1073733343,1186985983,2046820351] [] 228 19592200063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x59 : PLift (Dead s59) := ⟨endRun 2 (by decide +kernel)⟩
def s60 := point [61,73,191,16381,194911,524287,579583,4194271,12535807] [] 144 16777183
def w60 : WindowCase := ⟨s60,19592200062,[16777183,24948607,31975711,31981567,33548287,33554167,38273023,57110527,153064063,511611391,798355423,1023408223,1073733343,1186985983,1224512503,1224734431,2046820351,2147483647,3655073791,4092891007,4669300021,4898049901,4898908381,4898937727,6386843383,6418333183,8187265783,9338600041,9796099801,10870576291,18677235223,19060735747],[s59]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h60 : PLift (header w60=true) := ⟨by decide +kernel⟩
private def t60 : PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g60 : PLift (t60.Evidence w60 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),⟨(PrefixTree.accept (by decide +kernel)),⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩
def x60 : PLift (Dead s60) := ⟨end_tree w60 (addKnown x59.down emptyKnown) h60.down t60 g60.down⟩
def s61 := point [61,73,191,6121,16381,194911,524287,579583,4194271] [] 133 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x61 : PLift (Dead s61) := ⟨endWheel 153064062 [16777183,24948607,31975711,31981567,33548287,33554167,38273023,57110527] emptyKnown (by decide +kernel)⟩
def s62 := point [73,191,16381,131071,194911,524287,4636663,12535807,15990781] [] 160 16777183
def w62 : WindowCase := ⟨s62,1254128058366,[67108351,153064063,536866807,593492863,1224512503,1224734431,2147483647,3655073791,4294148101,4898937727,6418333183,10870576291,19592200063,21741152581,29283645151,51094359361,68718952447,86649957997,137412739231,173299915993,274825478461,313475201023,313532612461,408683147647,410168594431,467845875967,523889967121,627065224921,906857096191,935697105283,1047779934241,1099503239167],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h62 : PLift (header w62=true) := ⟨by decide +kernel⟩
private def t62 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g62 : PLift (t62.Evidence w62 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x62 : PLift (Dead s62) := ⟨end_tree w62 emptyKnown h62.down t62 g62.down⟩
def s63 := point [73,4636663,12535807,33548287,798355423,68718952447,410168594431,523985940991] [] 229 533640764287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x63 : PLift (Dead s63) := ⟨endRun 2 (by decide +kernel)⟩
def s64 := point [73,191,524287,4636663,12535807,33548287,798355423,68718952447,523985940991] [] 217 533640764287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x64 : PLift (Dead s64) := ⟨endWheel 29986452635646 [906857096191,1254128058367,1640377041151,2772798660607,6562697510911] emptyKnown (by decide +kernel)⟩
def s65 := point [73,191,524287,4636663,12535807,33548287,798355423,1023410041,68718952447] [] 208 533640764287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x65 : PLift (Dead s65) := ⟨endWheel 29986452635646 [906857096191,1254128058367,1640377041151,2772798660607,6562697510911] emptyKnown (by decide +kernel)⟩
def s66 := point [73,191,131071,524287,4636663,12535807,33548287,798355423,261992970493] [] 197 533640764287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x66 : PLift (Dead s66) := ⟨endWheel 6562659958782 [906857096191,1099503239167,1254128058367,1640377041151,2772798660607] emptyKnown (by decide +kernel)⟩
def s67 := point [191,4636663,12535807,33548287,1224734431,6386843383,68718952447,261992970751] [] 224 533640764287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x67 : PLift (Dead s67) := ⟨endRun 2 (by decide +kernel)⟩
def s68 := point [191,4636663,33548287,798355423,1224734431,6418333183,68718952447,261992970751] [] 230 533640764287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x68 : PLift (Dead s68) := ⟨endRun 2 (by decide +kernel)⟩
def s69 := point [191,524287,4636663,511705021,2147483647,4898049901,6386843383,6418333183,68718952447] [] 251 533640764287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x69 : PLift (Dead s69) := ⟨endRun 2 (by decide +kernel)⟩
def s70 := point [73,191,16381,131071,194911,524287,4636663,7995391,12535807] [] 159 16777183
def w70 : WindowCase := ⟨s70,533640764286,[16777183,24948607,33548287,38273023,57110527,67108351,153064063,255852511,511705021,536866807,593492863,798355423,1023410041,1224512503,1224734431,2147483647,3655073791,4294148101,4898049901,4898937727,6386843383,6418333183,9796099801,10870576291,16374560767,19060735747,19592200063,21741152581,29283645151,32749121311,43632442627,51094359361,58279945951,68718952447,78368798407,86649957997,97735659583,130996485247,137412739231,173299915993,195471318403,233119783807,261992970493,261992970751,274825478461,298835732263,313475201023,313532612461,357623126911,390942636043,408683147647,410168594431,467845875967,467849437183,523985940991],[s63,s64,s65,s66,s67,s68,s69]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h70 : PLift (header w70=true) := ⟨by decide +kernel⟩
private def t70 : PrefixTree := (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf))) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g70 : PLift (t70.Evidence w70 0 0) := ⟨⟨⟨(PrefixTree.accept (by decide +kernel)),⟨(PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(PrefixTree.accept (by decide +kernel)),⟨(PrefixTree.accept (by decide +kernel)),⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩,(PrefixTree.accept (by decide +kernel))⟩⟩⟩,(PrefixTree.accept (by decide +kernel))⟩⟩
def x70 : PLift (Dead s70) := ⟨end_tree w70 (addKnown x63.down (addKnown x64.down (addKnown x65.down (addKnown x66.down (addKnown x67.down (addKnown x68.down (addKnown x69.down emptyKnown))))))) h70.down t70 g70.down⟩
def s71 := point [73,191,6121,16381,131071,194911,524287,4636663,15990781] [] 149 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x71 : PLift (Dead s71) := ⟨endWheel 4898049900 [16777183,24948607,33548287,38273023,57110527,67108351,153064063,536866807,593492863,798355423,1197169663,1224512503,1224734431,2147483647,3209166847,3655073791,4294148101] emptyKnown (by decide +kernel)⟩
def s72 := point [191,6121,131071,7995391,16777183,24948607,33548287,38273023,593492863,2147483647] [] 228 102693339103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x72 : PLift (Dead s72) := ⟨endWheel 321057386921982 [3281348559871,4191887556607,6562659958783,6572323561471,16767550226431,20066086682623,26289494806573,29986454244223,52578989637631,78457711099903,100228686460927,104641243779103,160528693460983,210006307831807,210314353967071,210315958550527,312291094495231] emptyKnown (by decide +kernel)⟩
def s73 := point [131071,4636663,16777183,33548287,38273023,798355423,1197169663,16374560767] [] 216 102693339103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x73 : PLift (Dead s73) := ⟨endRun 2 (by decide +kernel)⟩
def s74 := point [16777183,33548287,57110527,593492863,2147483647,3209166847,6386843383,32749121311,68718952447] [] 279 102693339103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x74 : PLift (Dead s74) := ⟨endRun 3 (by decide +kernel)⟩
def s75 := point [73,191,6121,16381,131071,194911,524287,4636663,7995391] [] 148 16777183
def w75 : WindowCase := ⟨s75,102693339102,[16777183,24948607,33548287,38273023,57110527,67108351,153064063,255852511,511705021,536866807,593492863,798355423,1023410041,1197169663,1224512503,1224734431,2147483647,3209166847,3655073791,4294148101,4898049901,4898937727,6386843383,6418333693,9544401847,9796099801,10870576291,12834316927,14641823743,16374560767,19060735747,19592200063,21741152581,32749121311,43632442627,51094359361,58279945951,68718952447,76604829163,78368798407,86649957997,97735659583],[s72,s73,s74]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h75 : PLift (header w75=true) := ⟨by decide +kernel⟩
private def t75 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g75 : PLift (t75.Evidence w75 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x75 : PLift (Dead s75) := ⟨end_tree w75 (addKnown x72.down (addKnown x73.down (addKnown x74.down emptyKnown))) h75.down t75 g75.down⟩
def s76 := point [61,73,191,16381,131071,194911,524287,4636663,12535807] [] 142 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x76 : PLift (Dead s76) := ⟨endWheel 4898049900 [16777183,24948607,31975711,31981567,33548287,38273023,57110527,67108351,153064063,255850591,511611391,511701181,536866807,593492863,798355423,1023408223,1224512503,1224734431,2046820351,2147483647,3655073791,4092891007,4294148101,4669300021] emptyKnown (by decide +kernel)⟩
def s77 := point [61,73,191,6121,16381,131071,194911,524287,4636663] [] 131 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x77 : PLift (Dead s77) := ⟨endWheel 153064062 [16777183,24948607,31975711,31981567,33548287,38273023,57110527,67108351] emptyKnown (by decide +kernel)⟩
def s78 := point [73,191,16381,131071,194911,524287,579583,12535807,15990781] [] 157 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x78 : PLift (Dead s78) := ⟨endWheel 67108350 [16777183,24948607,33548287,38273023,57110527] emptyKnown (by decide +kernel)⟩
def s79 := point [73,191,16381,131071,194911,524287,579583,7995391,12535807] [] 156 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x79 : PLift (Dead s79) := ⟨endWheel 67108350 [16777183,24948607,33548287,38273023,57110527] emptyKnown (by decide +kernel)⟩
def s80 := point [73,191,6121,16381,131071,194911,524287,579583,15990781] [] 146 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x80 : PLift (Dead s80) := ⟨endWheel 67108350 [16777183,24948607,33548287,38273023,57110527] emptyKnown (by decide +kernel)⟩
def s81 := point [73,191,6121,16381,131071,194911,524287,579583,7995391] [] 145 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x81 : PLift (Dead s81) := ⟨endWheel 67108350 [16777183,24948607,33548287,38273023,57110527] emptyKnown (by decide +kernel)⟩
def s82 := point [61,73,191,16381,131071,194911,524287,579583,12535807] [] 139 16777183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x82 : PLift (Dead s82) := ⟨endWheel 38273022 [16777183,24948607,31975711,31981567,33548287] emptyKnown (by decide +kernel)⟩
def s83 := point [61,73,191,6121,16381,131071,194911,524287,579583] [] 128 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x83 : PLift (Dead s83) := ⟨endWheel 16777182 [4194271,4636663,7995391,12535807,15990781] (addKnown x35.down (addKnown x41.down (addKnown x49.down (addKnown x58.down (addKnown x60.down (addKnown x61.down (addKnown x62.down (addKnown x70.down (addKnown x71.down (addKnown x75.down (addKnown x76.down (addKnown x77.down (addKnown x78.down (addKnown x79.down (addKnown x80.down (addKnown x81.down (addKnown x82.down emptyKnown))))))))))))))))) (by decide +kernel)⟩
def s84 := point [73,191,16381,131071,194911,524287,783487,2209663] [] 131 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x84 : PLift (Dead s84) := ⟨endWheel 153064062 [4194271,16777183,24948607,33548287,33554167,38273023,57110527,67108351] emptyKnown (by decide +kernel)⟩
def s85 := point [61,73,191,283,16381,131071,194911,524287,783487] [] 124 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x85 : PLift (Dead s85) := ⟨endWheel 21154812 [4194271,7995391,10577407,15990781,16777183] emptyKnown (by decide +kernel)⟩
def s86 := point [283,16381,194911,67108351,114220927,2147477503,3209166847,16374560767] [] 198 36203128183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x86 : PLift (Dead s86) := ⟨endWheel 116248859865726 [58481114623,102693339103,408683147647,1807476752383,2199006445567,3742106010373,4137538859647,6540127895551,8383775112703,13080255791101,29936848082983,70368542818303] emptyKnown (by decide +kernel)⟩
def s87 := point [283,16381,194911,1048573,67108351,114220927,2147483647,3209166847,16374560767] [] 218 36203128183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x87 : PLift (Dead s87) := ⟨endWheel 210315958482942 [58481114623,102693339103,408683147647,1807476752383,2199006445567,3742106010373,4137538859647,6540127895551,8383775112703,8796067856383,9723778138111,13080255791101,19447611907231,26160436736383,29936848082983,35177828993023,116248859865727] emptyKnown (by decide +kernel)⟩
def s88 := point [61,283,6121,16381,131071,194911,892351,1048573] [] 124 4194271
def w88 : WindowCase := ⟨s88,36203128182,[7995391,12535807,15990781,24948607,31975711,31981567,33548287,67108351,114220927,255850591,255852511,511611391,511701181,511703623,511705021,536866807,764684287,798355423,845334583,1023410041,1950875281,2046820351,2147477503,2147483647,3209166847,4092891007,4294148101,6386843383,6418333183,6418333693,8187218821,8187218911,9544401847,12232708321,12834316927,14120911561,15607003231,16374560767,28381067047,31214004511,32324522623,32749121311],[s86,s87]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h88 : PLift (header w88=true) := ⟨by decide +kernel⟩
private def t88 : PrefixTree := (.fork .leaf .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g88 : PLift (t88.Evidence w88 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩⟩
def x88 : PLift (Dead s88) := ⟨end_tree w88 (addKnown x86.down (addKnown x87.down emptyKnown)) h88.down t88 g88.down⟩
def s89 := point [6121,16381,131071,194911,524287,892351,2209663] [] 130 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x89 : PLift (Dead s89) := ⟨endWheel 33554166 [4194271,12535807,16777183,24948607,33548287] emptyKnown (by decide +kernel)⟩
def s90 := point [61,283,6121,16381,131071,194911,524287,892351] [] 123 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x90 : PLift (Dead s90) := ⟨endWheel 24948606 [4194271,7995391,12535807,15990781,16777183] emptyKnown (by decide +kernel)⟩
def s91 := point [73,191,6121,16381,131071,194911,1048573,2209663] [] 125 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x91 : PLift (Dead s91) := ⟨endWheel 38273022 [4194271,12535807,24948607,33548287,33554167] emptyKnown (by decide +kernel)⟩
def s92 := point [61,73,191,283,6121,16381,131071,194911,1048573] [] 118 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x92 : PLift (Dead s92) := ⟨endWheel 21154812 [4194271,7995391,10577407,12535807,15990781] emptyKnown (by decide +kernel)⟩
def s93 := point [191,6121,16381,131071,194911,569983,579583] [] 116 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x93 : PLift (Dead s93) := ⟨endWheel 593492862 [4194271,4636663,12535807,24948607,33548287,33554167,67108351,536866807] emptyKnown (by decide +kernel)⟩
def s94 := point [61,16381,131071,194911,579583,783487,892351] [] 122 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x94 : PLift (Dead s94) := ⟨endWheel 97399365630 [114220927,255850591,511611391,511701181,1186985983,2046820351,2147483647,4294148101,8187218911,51094359361,58481114623,68718952447] emptyKnown (by decide +kernel)⟩
def s95 := point [61,73,191,16381,131071,194911,579583,783487] [] 116 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x95 : PLift (Dead s95) := ⟨endWheel 31975710 [4194271,4636663,7995391,15990781,24948607] emptyKnown (by decide +kernel)⟩
def s96 := point [61,6121,16381,131071,194911,579583,892351] [] 115 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x96 : PLift (Dead s96) := ⟨endWheel 24948606 [4194271,4636663,7995391,12535807,15990781] emptyKnown (by decide +kernel)⟩
def s97 := point [61,73,191,283,6121,16381,131071,194911] [] 98 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x97 : PLift (Dead s97) := ⟨endWheel 4194270 [499711,524287,569983,579583,783487,892351,1048573,2209663] (addKnown x26.down (addKnown x31.down (addKnown x32.down (addKnown x33.down (addKnown x83.down (addKnown x84.down (addKnown x85.down (addKnown x88.down (addKnown x89.down (addKnown x90.down (addKnown x91.down (addKnown x92.down (addKnown x93.down (addKnown x94.down (addKnown x95.down (addKnown x96.down emptyKnown)))))))))))))))) (by decide +kernel)⟩
def s98 := point [73,524287,1729687,33548287,536866807,6418333183,16374529663,51095011327] [] 211 78368798407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x98 : PLift (Dead s98) := ⟨endRun 2 (by decide +kernel)⟩
def s99 := point [6091,524287,33548287,536866807,6418333183,16374529663,64648781311] [] 197 78368798407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x99 : PLift (Dead s99) := ⟨endRun 2 (by decide +kernel)⟩
def s100 := point [73,6091,524287,1729687,33548287,536866807,6418333183,16374529663] [] 188 78368798407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x100 : PLift (Dead s100) := ⟨endRun 3 (by decide +kernel)⟩
def s101 := point [73,6091,6121,16381,131071,216211,499711,524287] [] 127 1729687
def w101 : WindowCase := ⟨s101,78368798406,[1729687,3459373,4194271,12474367,12535807,16777183,27675007,33548287,33554167,38273023,55350013,63963007,67108351,74566021,126267223,127926013,153064063,505068457,536866807,1010137783,1073733343,1193056351,1224512503,1224734431,2020275583,2046816223,2147483647,3192853471,3193438207,3209166847,4294148101,4772225407,4898049901,4898908381,4898937727,6117462061,6386876413,6418333183,6418333693,8081095327,9544450687,9796099801,12834316927,14169595903,14641823743,16162190623,16162204087,16374529663,19592200063,24349917607,29283645151,51095011327,64648781311,68718952447,74708793343],[s98,s99,s100]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h101 : PLift (header w101=true) := ⟨by decide +kernel⟩
private def t101 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g101 : PLift (t101.Evidence w101 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x101 : PLift (Dead s101) := ⟨end_tree w101 (addKnown x98.down (addKnown x99.down (addKnown x100.down emptyKnown))) h101.down t101 g101.down⟩
def s102 := point [73,6091,16381,131071,216211,499711,783487] [] 115 1729687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x102 : PLift (Dead s102) := ⟨endWheel 55350012 [1729687,3459373,4194271,12474367,27675007,33548287,33554167,38273023] emptyKnown (by decide +kernel)⟩
def s103 := point [6091,6121,16381,131071,216211,569983,1048573] [] 122 1729687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x103 : PLift (Dead s103) := ⟨endWheel 2147483646 [67108351,74566021,536866807,1193056351,2147477503] emptyKnown (by decide +kernel)⟩
def s104 := point [6091,6121,16381,131071,216211,524287,569983] [] 121 1729687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x104 : PLift (Dead s104) := ⟨endWheel 9544450686 [1729687,3459373,4194271,12474367,12535807,16777183,27675007,33548287,33554167,55350013,67108351,74566021,536866807,1073733343,1193056351,2147483647,3192853471,3193438207,3209166847,4294148101,4772225407,6386876413,6418333183,6418333693] emptyKnown (by decide +kernel)⟩
def s105 := point [61,73,6091,16381,131071,216211,783487,1048573] [] 122 1729687
def w105 : WindowCase := ⟨s105,31214004510,[4194271,7995391,12474367,15990781,27675007,31975711,31981567,33548287,33554167,38273023,47558527,55350013,67108351,105510967,126267223,153064063,211021933,255850591,255852511,422043871,511611391,511701181,511703623,511705021,536866807,612366631,1010137783,1023410041,1073733343,1224512503,1950875281,2020275583,2046820351,2147477503,2147483647,3043745791,3192853471,3193438207,4092891007,4294148101,4898049901,4898908381,6386876413,7702300663,8187218821,8187218911,9544438633,9796099801,12174983167,15607003231,16162204087,16374560767,18677235223,19592200063,27010807423],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h105 : PLift (header w105=true) := ⟨by decide +kernel⟩
private def t105 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g105 : PLift (t105.Evidence w105 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x105 : PLift (Dead s105) := ⟨end_tree w105 emptyKnown h105.down t105 g105.down⟩
def s106 := point [61,73,6091,16381,131071,216211,524287,783487] [] 121 1729687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x106 : PLift (Dead s106) := ⟨endWheel 505068456 [1729687,3459373,4194271,7995391,12474367,15990781,16777183,27675007,31975711,31981567,33548287,33554167,38273023,47558527,55350013,67108351,105510967,126267223,153064063,211021813,211021933,255850591,255852511,422043871] emptyKnown (by decide +kernel)⟩
def s107 := point [61,73,6091,6121,16381,131071,216211,1048573] [] 115 1729687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x107 : PLift (Dead s107) := ⟨endWheel 31975710 [1729687,3459373,4194271,7995391,12474367,12535807,15990781,27675007] emptyKnown (by decide +kernel)⟩
def s108 := point [6091,16381,131071,216211,569983,783487] [] 109 1729687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x108 : PLift (Dead s108) := ⟨endWheel 33548286 [1729687,3459373,4194271,12474367,27675007] emptyKnown (by decide +kernel)⟩
def s109 := point [61,73,6091,6121,16381,131071,216211] [] 95 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x109 : PLift (Dead s109) := ⟨endWheel 1729686 [499711,524287,569983,783487,1048573] (addKnown x101.down (addKnown x102.down (addKnown x103.down (addKnown x104.down (addKnown x105.down (addKnown x106.down (addKnown x107.down (addKnown x108.down emptyKnown)))))))) (by decide +kernel)⟩
def s110 := point [223087,579583,33548287,74566021,536866807,1023410041,2147477503,2147483647] [] 218 68718952447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x110 : PLift (Dead s110) := ⟨endRun 2 (by decide +kernel)⟩
def s111 := point [131071,12474367,12535807,1186985983,2147477503,4092891007,29240459263] [] 201 68718952447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x111 : PLift (Dead s111) := ⟨endRun 3 (by decide +kernel)⟩
def s112 := point [131071,1048573,12474367,12535807,1186985983,2147483647,4092891007,29240459263] [] 221 68718952447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x112 : PLift (Dead s112) := ⟨endRun 3 (by decide +kernel)⟩
def s113 := point [61,6091,6121,16381,131071,223087,579583,1048573] [] 128 7995391
def w113 : WindowCase := ⟨s113,68718952446,[7995391,12474367,12535807,15990781,31975711,31981567,33548287,47558527,67108351,74566021,114220543,255850591,255852511,511611391,511701181,511703623,511705021,536866807,764684287,913764343,1023410041,1186985983,1193056351,1950875281,2046820351,2147477503,2147483647,3043745791,3192853471,3193438207,3209166847,4092891007,4294148101,4772225407,6386876413,6418333183,6418333693,6967453183,8187218821,8187218911,9544450687,12174983167,12232708321,12834316927,15607003231,16374560767,28241920423,29240459263,31214004511,32749121311,36388218247,43696496863,48691015447,51095011327,55739625463],[s110,s111,s112]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h113 : PLift (header w113=true) := ⟨by decide +kernel⟩
private def t113 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g113 : PLift (t113.Evidence w113 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x113 : PLift (Dead s113) := ⟨end_tree w113 (addKnown x110.down (addKnown x111.down (addKnown x112.down emptyKnown))) h113.down t113 g113.down⟩
def s114 := point [61,6091,6121,16381,223087,524287,4194271,4636663] [] 135 7995391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x114 : PLift (Dead s114) := ⟨endWheel 31975710 [7995391,12474367,12535807,15990781,16777183] emptyKnown (by decide +kernel)⟩
def s115 := point [6091,16381,131071,223087,783487,1048573,2209663] [] 131 7995391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x115 : PLift (Dead s115) := ⟨endWheel 913764342 [12474367,33548287,67108351,114220543,536866807] emptyKnown (by decide +kernel)⟩
def s116 := point [61,283,6091,16381,223087,783487,1048573,4194271] [] 129 7995391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x116 : PLift (Dead s116) := ⟨endWheel 114220542 [7995391,12474367,15990781,31975711,31981567,33548287,33554167,47558527] emptyKnown (by decide +kernel)⟩
def s117 := point [61,283,6091,6121,16381,131071,223087] [] 97 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x117 : PLift (Dead s117) := ⟨endWheel 7995390 [499711,524287,579583,783487,1048573,2209663,4194271,4636663] (addKnown x113.down (addKnown x114.down (addKnown x115.down (addKnown x116.down emptyKnown)))) (by decide +kernel)⟩
def s118 := point [6091,16381,131071,499711,579583,783487,892351,1048573] [] 150 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x118 : PLift (Dead s118) := ⟨endWheel 43482479526 [4194271,4636663,12474367,33548287,33554167,63963007,67108351,114220927,127926013,536866807,593492863,1073733343,1186985983,2046816223,2147477503,2147483647,3192853471,3193438207,4294148101,6386876413,9544438633,16374529663,24349917607,28241920423] emptyKnown (by decide +kernel)⟩
def s119 := point [6091,16381,131071,499711,524287,579583,783487,892351] [] 149 4194271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x119 : PLift (Dead s119) := ⟨endWheel 33554166 [4194271,4636663,12474367,16777183,33548287] emptyKnown (by decide +kernel)⟩
def s120 := point [61,73,191,283,6091,6121,16381,131071] [] 93 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x120 : PLift (Dead s120) := ⟨endWheel 4194270 [499711,524287,569983,579583,783487,892351,1048573,2209663] (addKnown x118.down (addKnown x119.down emptyKnown)) (by decide +kernel)⟩
def s121 := point [61,6121,16381,149503,194911,216211] [] 94 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x121 : PLift (Dead s121) := ⟨endWheel 31975710 [7995391,12535807,15990781,24948607,27675007] emptyKnown (by decide +kernel)⟩
def s122 := point [191,149503,194911,524287,579583,783487,33548287,255852511] [] 162 511611391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x122 : PLift (Dead s122) := ⟨endWheel 32749121310 [511705021,1023410041,1186985983,2147483647,29240394751] emptyKnown (by decide +kernel)⟩
def s123 := point [191,149503,579583,783487,16777183,24948607,31981567,33548287] [] 171 511611391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x123 : PLift (Dead s123) := ⟨endWheel 234267313920 [798355423,1186985983,2147483647,6386843383,19060735747,29240394751,113357161471,151934205823] emptyKnown (by decide +kernel)⟩
def s124 := point [191,16381,149503,194911,1048573,4636663,12535807,15990781] [] 155 511611391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x124 : PLift (Dead s124) := ⟨endWheel 523889967120 [593492863,2147477503,2147483647,3204439087,6418333183,29240394751,408683147647,467846316031] emptyKnown (by decide +kernel)⟩
def s125 := point [61,191,283,6121,16381,149503,194911] [] 92 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x125 : PLift (Dead s125) := ⟨endWheel 511611390 [499711,524287,579583,783487,1048573,2209663,4636663,7995391,12535807,15990781,16777183,24948607,31975711,31981567,33548287,55350271,60964741,63963007,72957463,127926013,255852511,338474791,442802167,443453641] (addKnown x122.down (addKnown x123.down (addKnown x124.down emptyKnown))) (by decide +kernel)⟩
def s126 := point [61,6091,6121,16381,149503,216211] [] 89 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x126 : PLift (Dead s126) := ⟨endWheel 211021932 [499711,524287,783487,1048573,1729687,3459373,7995391,12474367,12535807,15990781,16777183,27675007,31975711,31981567,33548287,47558527,55350013,60964741,63963007,72957463,74566021,105510967,127926013,211021813] emptyKnown (by decide +kernel)⟩
def s127 := point [61,191,283,6091,6121,16381,149503] [] 87 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x127 : PLift (Dead s127) := ⟨endWheel 2209662 [499711,524287,579583,783487,1048573] emptyKnown (by decide +kernel)⟩
def s128 := point [61,73,6121,16381,194911,216211] [] 83 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x128 : PLift (Dead s128) := ⟨endWheel 211021812 [499711,524287,569983,783487,1048573,1729687,3459373,7995391,12535807,15990781,16777183,24948607,27675007,31975711,31981567,33548287,38273023,55350013,60964741,63963007,105510967,126267223,127926013,153064063] emptyKnown (by decide +kernel)⟩
def s129 := point [61,283,6121,16381,194911,223087] [] 85 499711
def w129 : WindowCase := ⟨s129,1023410040,[499711,524287,579583,783487,1048573,2209663,4636663,7995391,12535807,15990781,16777183,24948607,31975711,31981567,33548287,60964741,63963007,114220543,126267241,127926013,255852511,443453641,511611391,511703623,511705021,593492863,764684287,798355423,845334583,913764343,1010137927,1023408223],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h129 : PLift (header w129=true) := ⟨by decide +kernel⟩
private def t129 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g129 : PLift (t129.Evidence w129 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x129 : PLift (Dead s129) := ⟨end_tree w129 emptyKnown h129.down t129 g129.down⟩
def s130 := point [61,73,191,283,6121,16381,194911] [] 81 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x130 : PLift (Dead s130) := ⟨endWheel 4636662 [499711,524287,569983,579583,783487,892351,1048573,2209663] emptyKnown (by decide +kernel)⟩
def s131 := point [61,73,6091,6121,16381,216211] [] 78 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x131 : PLift (Dead s131) := ⟨endWheel 1729686 [499711,524287,569983,783487,1048573] emptyKnown (by decide +kernel)⟩
def s132 := point [61,283,6091,6121,16381,223087] [] 80 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x132 : PLift (Dead s132) := ⟨endWheel 2209662 [499711,524287,579583,783487,1048573] emptyKnown (by decide +kernel)⟩
def s133 := point [61,73,191,283,6091,6121,16381] [] 76 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x133 : PLift (Dead s133) := ⟨endWheel 892350 [499711,524287,569983,579583,783487] emptyKnown (by decide +kernel)⟩
def s134 := point [61,73,191,283,6091,6121,16381] [] 76 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x134 : PLift (Dead s134) := ⟨endWheel 499710 [131071,149503,194911,216211,223087] (addKnown x21.down (addKnown x97.down (addKnown x109.down (addKnown x117.down (addKnown x120.down (addKnown x121.down (addKnown x125.down (addKnown x126.down (addKnown x127.down (addKnown x128.down (addKnown x129.down (addKnown x130.down (addKnown x131.down (addKnown x132.down (addKnown x133.down emptyKnown))))))))))))))) (by decide +kernel)⟩
def s135 := point [61,73,191,283,6091,6121,8191] [] 75 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x135 : PLift (Dead s135) := ⟨endWheel 524220 [31231,131071,149503,194911,216211,223087,262111,499711] emptyKnown (by decide +kernel)⟩
def s136 := point [61,191,283,6091,9343,97927] [] 73 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x136 : PLift (Dead s136) := ⟨endRun 2 (by decide +kernel)⟩
def s137 := point [61,191,283,6091,9343,131071,391711] [] 92 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x137 : PLift (Dead s137) := ⟨endWheel 31981566 [2209663,4194271,7995391,12474367,15990781] emptyKnown (by decide +kernel)⟩
def s138 := point [191,524287,31981567,306151423,1604452351,2147483647,28241920423,68718952447] [] 221 410168594431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x138 : PLift (Dead s138) := ⟨endWheel 210298778550270 [410168594431,3614965814143,6562697510911,28919726513143,52501279669507] emptyKnown (by decide +kernel)⟩
def s139 := point [61,191,6091,9343,12241,131071,524287,579583] [] 117 7995391
def w139 : WindowCase := ⟨s139,410168594430,[31981567,47558527,67108351,100278271,255850591,306151423,435421171,511701181,536866807,570479563,870842341,1023408223,1186985983,1604452351,2046820351,2147483647,2385917791,3043745791,3193438207,3208880221,4563836503,4771835581,6386876413,6417760441,6417809407,7284251263,8187218821,8187218911,8187265783,12174983167,27010886131,27771207943,27866954911,28241920423,51095011327,51342474751,55733909821,55733909887,68718952447,73021384063,76612599043,111467819773,113357161471,151934205823,173911498927,195469851523,195741693541,205368334111,216087089047,225935363383,347822997853,389599461247,389599461343,391483387081,408756972031],[s138]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h139 : PLift (header w139=true) := ⟨by decide +kernel⟩
private def t139 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g139 : PLift (t139.Evidence w139 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x139 : PLift (Dead s139) := ⟨end_tree w139 (addKnown x138.down emptyKnown) h139.down t139 g139.down⟩
def s140 := point [6091,9343,1048573,1566847,7995391,55350271,67108351] [] 150 255852511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x140 : PLift (Dead s140) := ⟨endWheel 313498161246 [255852511,306151423,442802167,511705021,536866807,1023410041,2147477503,2147483647,3193438207,6386876413,7284251263,16374560767,32749121311,51095011327,130996485247,261992970493,261992970751] emptyKnown (by decide +kernel)⟩
def s141 := point [61,191,283,6091,9343,131071,1048573,1566847] [] 114 7995391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x141 : PLift (Dead s141) := ⟨endWheel 255852510 [7995391,12474367,15990781,31981567,47558527,55350271,67108351,255850591] (addKnown x140.down emptyKnown) (by decide +kernel)⟩
def s142 := point [191,6091,9343,12241,1048573,2209663,4194271] [] 119 7995391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x142 : PLift (Dead s142) := ⟨endWheel 6386876412 [12474367,33554167,100278271,306151423,1073733343,1604452351,2147477503,2147483647,2385917791,3193438207,3204439087,4771835581] emptyKnown (by decide +kernel)⟩
def s143 := point [61,191,283,6091,9343,12241,1048573,4194271] [] 112 7995391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x143 : PLift (Dead s143) := ⟨endWheel 47558526 [7995391,12474367,15990781,31981567,33554167] emptyKnown (by decide +kernel)⟩
def s144 := point [61,191,283,6091,9343,12241,131071] [] 87 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x144 : PLift (Dead s144) := ⟨endWheel 7995390 [499711,524287,579583,1048573,1566847,2209663,4194271,4636663] (addKnown x139.down (addKnown x141.down (addKnown x142.down (addKnown x143.down emptyKnown)))) (by decide +kernel)⟩
def s145 := point [61,9343,12241,194911,216211] [] 77 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x145 : PLift (Dead s145) := ⟨endWheel 798355422 [1566847,1729687,3459373,7995391,15990781,24948607,27675007,31981567,55350013,100278271,105510967,211021813,211021933,255852511,306151423,422043871,511705021] emptyKnown (by decide +kernel)⟩
def s146 := point [61,191,283,9343,194911,391711] [] 80 499711
def w146 : WindowCase := ⟨s146,3204439086,[499711,524287,579583,783421,1048573,2209663,4636663,6267367,7995391,15990781,16777183,24948607,31981567,55350271,60964741,63963007,127926013,191154967,200555743,255852511,306151423,435421171,442802167,511703623,511705021,593492863,798355423,802224127,870842341,1023408223,1023410041,1186985983,1250669257,1312175911,1604445943,1950871711,1950875281,2046816223,2046820351,2147477503,2147483647,2501338513],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h146 : PLift (header w146=true) := ⟨by decide +kernel⟩
private def t146 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g146 : PLift (t146.Evidence w146 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x146 : PLift (Dead s146) := ⟨end_tree w146 emptyKnown h146.down t146 g146.down⟩
def s147 := point [61,191,283,9343,12241,194911] [] 75 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x147 : PLift (Dead s147) := ⟨endWheel 15990780 [499711,524287,579583,1048573,1566847,2209663,4636663,7995391] emptyKnown (by decide +kernel)⟩
def s148 := point [9343,12474367,16777183,55350013,63963007,802224127,2147483647] [] 182 27771207943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x148 : PLift (Dead s148) := ⟨endRun 2 (by decide +kernel)⟩
def s149 := point [61,6091,9343,216211,391711] [] 77 499711
def w149 : WindowCase := ⟨s149,27771207942,[499711,524287,783421,1048573,1729687,3459373,6267367,7995391,12474367,15990781,16777183,27675007,31981567,47558527,55350013,60964741,63963007,105510967,127926013,191154967,200555743,211021813,211021933,255852511,306151423,422043871,511703623,511705021,802224127,1023408223,1023410041,1604445943,1688174503,1950871711,1950875281,2046816223,2046820351,2147477503,2147483647,3043745791,3193438207,6116958943,6386876413,7284251263,8187265783,12174983167,14169595903,15606973687,15606973951,15607003231,16374529663,16374560767,24349917607,24467804671,27010807423],[s148]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h149 : PLift (header w149=true) := ⟨by decide +kernel⟩
private def t149 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g149 : PLift (t149.Evidence w149 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x149 : PLift (Dead s149) := ⟨end_tree w149 (addKnown x148.down emptyKnown) h149.down t149 g149.down⟩
def s150 := point [61,6091,9343,12241,216211] [] 72 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x150 : PLift (Dead s150) := ⟨endWheel 15990780 [499711,524287,1048573,1566847,1729687,3459373,7995391,12474367] emptyKnown (by decide +kernel)⟩
def s151 := point [61,191,283,6091,9343,391711] [] 75 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x151 : PLift (Dead s151) := ⟨endWheel 7995390 [499711,524287,579583,783421,1048573,2209663,4636663,6267367] emptyKnown (by decide +kernel)⟩
def s152 := point [61,191,283,6091,9343,12241] [] 70 499711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x152 : PLift (Dead s152) := ⟨endWheel 2209662 [499711,524287,579583,1048573,1566847] emptyKnown (by decide +kernel)⟩
def s153 := point [61,191,283,6091,9343,12241] [] 70 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x153 : PLift (Dead s153) := ⟨endWheel 499710 [97927,131071,194911,216211,391711] (addKnown x136.down (addKnown x137.down (addKnown x144.down (addKnown x145.down (addKnown x146.down (addKnown x147.down (addKnown x149.down (addKnown x150.down (addKnown x151.down (addKnown x152.down emptyKnown)))))))))) (by decide +kernel)⟩
def s154 := point [61,191,283,6091,6121,9343] [] 69 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x154 : PLift (Dead s154) := ⟨endWheel 524286 [31231,131071,194911,216211,499711] emptyKnown (by decide +kernel)⟩
def s155 := point [61,73,191,283,6091,24481] [] 64 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x155 : PLift (Dead s155) := ⟨endWheel 223086 [31231,131071,149503,194911,216211] emptyKnown (by decide +kernel)⟩
def s156 := point [61,73,191,283,6091,12241] [] 63 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x156 : PLift (Dead s156) := ⟨endWheel 216210 [31231,97927,131071,149503,194911] emptyKnown (by decide +kernel)⟩
def s157 := point [61,73,191,283,6091,6121] [] 62 8191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x157 : PLift (Dead s157) := ⟨endWheel 31230 [8191,9343,12241,16381,24481] (addKnown x134.down (addKnown x135.down (addKnown x153.down (addKnown x154.down (addKnown x155.down (addKnown x156.down emptyKnown)))))) (by decide +kernel)⟩
def s158 := point [61,73,191,283,3061,6091] [] 61 8191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x158 : PLift (Dead s158) := ⟨endWheel 223086 [8191,9343,16381,31231,131071,149503,194911,216211] emptyKnown (by decide +kernel)⟩
def s159 := point [33554167,105510967,306151423,2147483647,25551699967,25667055487] [] 189 51334110973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x159 : PLift (Dead s159) := ⟨endRun 2 (by decide +kernel)⟩
def s160 := point [1523,33554167,105510967,306151423,2147483647,25667055487] [] 165 51334110973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x160 : PLift (Dead s160) := ⟨endWheel 4981111259325582 [51334110973,54021615103,204411985363,13082470377523,156363702026803] emptyKnown (by decide +kernel)⟩
def s161 := point [1523,105510967,612228103,802193407,1073733343] [] 135 51334110973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x161 : PLift (Dead s161) := ⟨endRun 2 (by decide +kernel)⟩
def s162 := point [9343,7995391,12534271,24952831,27675007,2147205121] [] 149 51334110973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x162 : PLift (Dead s162) := ⟨endWheel 16767550226430 [102680748031,226713657343,274842255487,1642891968511,4191887556607] emptyKnown (by decide +kernel)⟩
def s163 := point [8191,9343,131071,7995391,12534271,24952831,27675007,2147483647] [] 179 51334110973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x163 : PLift (Dead s163) := ⟨endWheel 3285382840350 [68718952447,102680748031,226713657343,1099503239167,1642891968511] emptyKnown (by decide +kernel)⟩
def s164 := point [8191,12534271,55350013,67108351,1023410041,2147483647,3642723583] [] 190 51334110973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x164 : PLift (Dead s164) := ⟨endWheel 70359616389246 [102680748031,113356826623,130996485247,261992970493,523985940991,1642891968511,2199006445567,3285382840351,4191887527903,6570765680701,29019347615743,67070200446463] emptyKnown (by decide +kernel)⟩
def s165 := point [61,1523,8191,9343,24481,131071,216211] [] 101 524287
def w165 : WindowCase := ⟨s165,51334110972,[4194271,7995391,12534271,15990781,24952831,27675007,31981567,33554167,47786911,55350013,67108351,95132671,105510967,149138251,191147647,200548351,211021933,255850591,255852511,306151423,380530687,422043871,511701181,511705021,536866807,612228103,802193407,1023410041,1073733343,1522122751,1950875281,2046820351,2147205121,2147483647,3058362367,3642723583,4093140991,6116724247,6417498301,8187218821,8187218911,12176981983,12775752511,13887883663,15607003231,16374560767,25551699967,25667055487,27010807423,29276925823,31214004511,32748867967,32749121311,48707921971,51103010047],[s159,s160,s161,s162,s163,s164]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h165 : PLift (header w165=true) := ⟨by decide +kernel⟩
private def t165 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g165 : PLift (t165.Evidence w165 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x165 : PLift (Dead s165) := ⟨end_tree w165 (addKnown x159.down (addKnown x160.down (addKnown x161.down (addKnown x162.down (addKnown x163.down (addKnown x164.down emptyKnown)))))) h165.down t165 g165.down⟩
def s166 := point [61,191,283,1523,9343,24481,131071,262111] [] 104 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x166 : PLift (Dead s166) := ⟨endWheel 15990780 [2209663,4194271,6896143,7995391,12534271] emptyKnown (by decide +kernel)⟩
def s167 := point [1523,524287,1048447,442802167,2147483647,16374529663,29276925823,68718952447] [] 223 1158497982217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x167 : PLift (Dead s167) := ⟨endRun 2 (by decide +kernel)⟩
def s168 := point [191,283,1523,9343,24481,131071,499711,524287,1048447] [] 138 12534271
def w168 : WindowCase := ⟨s168,1158497982216,[24952831,55350271,63963007,67108351,127926013,149138251,200548351,306151423,442802167,536866807,593421001,802193407,886799743,2046816223,2147483647,3044239411,3642723583,6417498301,7094397943,8080274863,8588877823,10537308031,12775752511,14188795903,16107668347,16374529663,25551699967,29276925823,51103010047,51103302463,68718952447,102206020087,125313013543,137422045183,152012646451,152511709183,205359945631,226714714111,227020734463,305022836581,338300855587,338757502207,346563411967,389662644607,410168594431,454041466663,467799375871,515445387103,610045673161,698986604047,779325289471,817648160767,1099374264577,1099376361463,1099503239167],[s167]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h168 : PLift (header w168=true) := ⟨by decide +kernel⟩
private def t168 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g168 : PLift (t168.Evidence w168 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x168 : PLift (Dead s168) := ⟨end_tree w168 (addKnown x167.down emptyKnown) h168.down t168 g168.down⟩
def s169 := point [191,283,1523,8191,9343,24481,131071,499711,1048573] [] 132 12534271
def w169 : WindowCase := ⟨s169,1099500093462,[24952831,55350271,63963007,67108351,127926013,149138251,200548351,306151423,442802167,536866807,612228103,802193407,886799743,1770992491,2046816223,2147205121,2147477503,2147483647,3044239411,3204439087,3642723583,6417498301,7094397943,8080274863,10537308031,12775752511,14188795903,16107668347,16374529663,25551699967,25667055487,29276925823,51103010047,51334110973,68718952447,102206020087,125313013543,152012646451,152511709183,205359945631,226714714111,227020734463,274842255487,313498161247,338300855587,338757502207,346563411967,389662644607,453374077951,454041466663,467799375871,515445387103,698986604047,779325289471,817648160767],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h169 : PLift (header w169=true) := ⟨by decide +kernel⟩
private def t169 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g169 : PLift (t169.Evidence w169 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x169 : PLift (Dead s169) := ⟨end_tree w169 emptyKnown h169.down t169 g169.down⟩
def s170 := point [191,1523,9343,24481,131071,499711,1048447,4636663] [] 133 12534271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x170 : PLift (Dead s170) := ⟨endWheel 29276925822 [149138251,200548351,306151423,593492863,802193407,2147483647,3044239411,3642723583,6417498301,8588877823,12775752511,25551699967] emptyKnown (by decide +kernel)⟩
def s171 := point [191,1523,9343,24481,131071,499711,579583,1048447] [] 130 12534271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x171 : PLift (Dead s171) := ⟨endWheel 149138250 [12534271,24952831,63963007,67108351,127926013] emptyKnown (by decide +kernel)⟩
def s172 := point [191,283,1523,8191,9343,24481,131071,499711] [] 112 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x172 : PLift (Dead s172) := ⟨endWheel 12534270 [524287,579583,1048447,1048573,2096893,4194271,4636663,6896143] (addKnown x168.down (addKnown x169.down (addKnown x170.down (addKnown x171.down emptyKnown)))) (by decide +kernel)⟩
def s173 := point [191,9343,1048447,4194271,12534271,1023408223,1186985983,25551699967] [] 190 48707921971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x173 : PLift (Dead s173) := ⟨endWheel 467799375870 [102680748031,137422045183,137437872127,151934205823,313496591623] emptyKnown (by decide +kernel)⟩
def s174 := point [191,1523,9343,524287,4194271,12534271,1186985983,2046820351,2147483647,8588877823] [] 230 48707921971
def w174 : WindowCase := ⟨s174,10272717544620030,[102680748031,137437872127,151934205823,152511709183,305022836581,313496591623,410168594431,467799375871,610045673161,820332299263,1642891968511,5015945465983,5566081636351,6562697510911,9760730770591,12469229578291,13082445430783,13082470377523,14920595800063,16767552315391,19447578345343,22264326545407,29939160055807,44528653090807,59878205902783,59878320111487,59878320111613,78085846164727,89057306181631,160511517711367,281474439839743,418635758501887,420012640698367,420580343939071,462791590939903,477458154921151,624687960817663,642044846538751,840025281396607,954916309842301,958045583999887,1125888901005823,1125891048464383,1284082039291903,1674553015140223,1909832619684601,2146246696370047,2567868336009247,2849833797806131,3360101125578751,4292493392740093,4996888873131877,5699667595624447,10272656314302463,10272656314333183],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h174 : PLift (header w174=true) := ⟨by decide +kernel⟩
private def t174 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g174 : PLift (t174.Evidence w174 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x174 : PLift (Dead s174) := ⟨end_tree w174 emptyKnown h174.down t174 g174.down⟩
def s175 := point [191,1523,9343,524287,1048447,4194271,12534271,1186985983,2046820351,2147483647] [] 217 48707921971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x175 : PLift (Dead s175) := ⟨endWheel 152511709182 [51103302463,102680748031,137422045183,137437872127,151934205823] emptyKnown (by decide +kernel)⟩
def s176 := point [191,1048447,4194271,16777183,47786911,1186985983,3642723583] [] 170 48707921971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x176 : PLift (Dead s176) := ⟨endWheel 1099376361462 [97867593727,137422045183,137437872127,151934205823,820332299263] emptyKnown (by decide +kernel)⟩
def s177 := point [131071,1048447,4636663,16777183,24952831,802193407,27866954911] [] 181 48707921971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x177 : PLift (Dead s177) := ⟨endWheel 8795010891702 [55733909821,68718952447,137422045183,1099376361463,1099503239167] emptyKnown (by decide +kernel)⟩
def s178 := point [191,9343,579583,12534271,16777183,24952831,67108351,2147483647,8588877823,16374560767] [] 245 48707921971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x178 : PLift (Dead s178) := ⟨endWheel 2199006445566 [102680748031,113357161471,467799375871,693125628031,1642891968511] emptyKnown (by decide +kernel)⟩
def s179 := point [61,191,1523,9343,24481,131071,524287,579583,1048447] [] 136 2209663
def w179 : WindowCase := ⟨s179,48707921970,[4194271,4636663,7995391,12534271,15990781,16777183,24952831,31981567,33554167,47786911,67108351,95132671,149138251,191147647,200548351,255850591,255852511,306151423,380530687,435421171,511701181,511705021,536866807,593492863,802193407,870842341,1023408223,1023410041,1073733343,1186985983,1522122751,1950875281,2046820351,2147483647,3058362367,3642723583,6116724247,6417498301,8187218821,8187218911,8187265783,8588877823,12176981983,12775752511,13887883663,15607003231,16374560767,25551699967,27010886131,27866954911,29276925823,31214004511,32748867967,32749121311,36340680703],[s173,s174,s175,s176,s177,s178]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h179 : PLift (header w179=true) := ⟨by decide +kernel⟩
private def t179 : PrefixTree := (.fork .leaf .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g179 : PLift (t179.Evidence w179 0 0) := ⟨⟨(PrefixTree.accept (by decide +kernel)),(PrefixTree.accept (by decide +kernel))⟩⟩
def x179 : PLift (Dead s179) := ⟨end_tree w179 (addKnown x173.down (addKnown x174.down (addKnown x175.down (addKnown x176.down (addKnown x177.down (addKnown x178.down emptyKnown)))))) h179.down t179 g179.down⟩
def s180 := point [191,1523,9343,2147477503,2147483647,4093140991,102680748031,137437872127,151934205823] [] 245 1558649238703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x180 : PLift (Dead s180) := ⟨endWheel 44528653090806 [1640672812291,5566081636351,6562691249167,13082470377523,14920595800063,19447578345343,22264326545407,29939160055807] emptyKnown (by decide +kernel)⟩
def s181 := point [61,191,1523,8191,9343,579583,1048573,4194271,12534271] [] 144 24952831
def w181 : WindowCase := ⟨s181,1558649238702,[511703623,612228103,1186985983,1522122751,2046820351,2147477503,2147483647,3204439087,3642723583,4093140991,6116724247,13887883663,25551699967,27010886131,32748867967,36340680703,65490255871,97867587967,102680748031,113357161471,137437872127,151934205823,152511709183,216087089047,313496591623,313498161247,389663424511,467799375871,693125628031,746240358133,820332299263,998848331287],[s180]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h181 : PLift (header w181=true) := ⟨by decide +kernel⟩
private def t181 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g181 : PLift (t181.Evidence w181 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x181 : PLift (Dead s181) := ⟨end_tree w181 (addKnown x180.down emptyKnown) h181.down t181 g181.down⟩
def s182 := point [61,191,1523,8191,9343,24481,579583,1048573,4194271] [] 135 24952831
def w182 : WindowCase := ⟨s182,32748867966,[24952831,31981567,33554167,47786911,95132671,149138251,191147647,200548351,306151423,380530687,435421171,511703623,612228103,802193407,870842341,1073733343,1186985983,1522122751,2046820351,2147477503,2147483647,3058362367,3204439087,3642723583,4093140991,12176981983,13887883663,25551699967,25667055487,27010886131,27866954911,29276925823],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h182 : PLift (header w182=true) := ⟨by decide +kernel⟩
private def t182 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g182 : PLift (t182.Evidence w182 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x182 : PLift (Dead s182) := ⟨end_tree w182 emptyKnown h182.down t182 g182.down⟩
def s183 := point [61,191,1523,8191,9343,131071,1048573,4636663,12534271] [] 142 24952831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x183 : PLift (Dead s183) := ⟨endWheel 12775752510 [67108351,95132671,255850591,306151423,380530687,435421171,511701181,511703623,536866807,593492863,612228103,870842341,1522122751,2046820351,2147205121,2147477503,2147483647,3204439087,3642723583,4093140991,6116724247,8187218821,8187218911,12176981983] emptyKnown (by decide +kernel)⟩
def s184 := point [61,191,1523,8191,9343,24481,131071,1048573,4636663] [] 133 24952831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x184 : PLift (Dead s184) := ⟨endWheel 802193406 [24952831,31981567,47786911,67108351,95132671,149138251,191147647,200548351,255850591,306151423,380530687,435421171,511701181,511703623,536866807,593492863,612228103] emptyKnown (by decide +kernel)⟩
def s185 := point [191,1523,8191,9343,131071,579583,1048573,12534271,15990781] [] 157 24952831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x185 : PLift (Dead s185) := ⟨endWheel 1186985982 [24952831,67108351,306151423,536866807,612228103] emptyKnown (by decide +kernel)⟩
def s186 := point [191,1523,8191,9343,131071,579583,1048573,7995391,12534271] [] 156 24952831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x186 : PLift (Dead s186) := ⟨endWheel 536866806 [24952831,67108351,255852511,306151423,511705021] emptyKnown (by decide +kernel)⟩
def s187 := point [191,1523,8191,9343,24481,131071,579583,1048573,15990781] [] 148 24952831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x187 : PLift (Dead s187) := ⟨endWheel 536866806 [24952831,67108351,149138251,200548351,306151423] emptyKnown (by decide +kernel)⟩
def s188 := point [61,191,1523,8191,9343,24481,131071,579583,1048573] [] 130 2209663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x188 : PLift (Dead s188) := ⟨endWheel 24952830 [4194271,4636663,7995391,12534271,15990781] (addKnown x181.down (addKnown x182.down (addKnown x183.down (addKnown x184.down (addKnown x185.down (addKnown x186.down (addKnown x187.down emptyKnown))))))) (by decide +kernel)⟩
def s189 := point [61,191,1523,8191,9343,24481,131071,524287,579583] [] 129 2209663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x189 : PLift (Dead s189) := ⟨endWheel 16777182 [4194271,4636663,7995391,12534271,15990781] emptyKnown (by decide +kernel)⟩
def s190 := point [61,191,283,1523,9343,24481,131071,1048573,2096893] [] 127 2209663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x190 : PLift (Dead s190) := ⟨endWheel 511705020 [2209663,4194271,6896143,7995391,12534271,15990781,24952831,31981567,33554167,47786911,55350271,67108351,95132671,149138251,191147647,200548351,255850591,255852511,306151423,380530687,435421171,442802167,511701181,511703623] emptyKnown (by decide +kernel)⟩
def s191 := point [61,191,283,1523,9343,24481,131071,1048447,1048573] [] 126 2209663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x191 : PLift (Dead s191) := ⟨endWheel 15990780 [2209663,4194271,6896143,7995391,12534271] emptyKnown (by decide +kernel)⟩
def s192 := point [61,191,283,1523,9343,24481,131071,524287,2096893] [] 126 2209663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x192 : PLift (Dead s192) := ⟨endWheel 15990780 [2209663,4194271,6896143,7995391,12534271] emptyKnown (by decide +kernel)⟩
def s193 := point [61,191,283,1523,9343,24481,131071,524287,1048447] [] 125 2209663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x193 : PLift (Dead s193) := ⟨endWheel 15990780 [2209663,4194271,6896143,7995391,12534271] emptyKnown (by decide +kernel)⟩
def s194 := point [61,191,283,1523,8191,9343,24481,131071,1048573] [] 119 2209663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x194 : PLift (Dead s194) := ⟨endWheel 15990780 [2209663,4194271,6896143,7995391,12534271] emptyKnown (by decide +kernel)⟩
def s195 := point [61,191,283,1523,8191,9343,24481,131071] [] 99 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x195 : PLift (Dead s195) := ⟨endWheel 2209662 [524287,579583,1048447,1048573,2096893] (addKnown x179.down (addKnown x188.down (addKnown x189.down (addKnown x190.down (addKnown x191.down (addKnown x192.down (addKnown x193.down (addKnown x194.down emptyKnown)))))))) (by decide +kernel)⟩
def s196 := point [1523,9343,24481,216211,499711,524221] [] 103 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x196 : PLift (Dead s196) := ⟨endWheel 3044239410 [12534271,24952831,27675007,55350013,63963007,127926013,149138251,200548351,306151423,802193407,2046816223,2147483647] emptyKnown (by decide +kernel)⟩
def s197 := point [1523,9343,24481,216211,262111,499711] [] 102 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x197 : PLift (Dead s197) := ⟨endWheel 2147483646 [524287,1048573,1729687,3459373,12534271,16777183,24952831,27675007,55350013,63963007,127926013,149138251,200548351,306151423,802193407,2046816223,2147477503] emptyKnown (by decide +kernel)⟩
def s198 := point [61,1523,9343,24481,216211,524221] [] 90 524287
def w198 : WindowCase := ⟨s198,54021615102,[524287,1048573,1729687,3459373,7995391,12534271,15990781,16777183,24952831,27675007,31981567,47786911,55350013,95132671,105510967,149138251,191147647,200548351,211021813,211021933,255852511,306151423,380530687,422043871,511703623,511705021,802193407,1023279391,1023408223,1023410041,1522122751,1688174503,1950875281,2046820351,2147477503,2147483647,3058362367,3642723583,6116724247,8187265783,12176981983,12774217327,13887883663,14169595903,15607003231,16374560767,25551699967,27010807423,29276925823,31214004511,32320931281,32749121311,39182374423,48707921971,51103302463],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h198 : PLift (header w198=true) := ⟨by decide +kernel⟩
private def t198 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g198 : PLift (t198.Evidence w198 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x198 : PLift (Dead s198) := ⟨end_tree w198 emptyKnown h198.down t198 g198.down⟩
def s199 := point [61,1523,9343,24481,216211,262111] [] 89 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x199 : PLift (Dead s199) := ⟨endWheel 24952830 [524287,1048573,1729687,3459373,7995391,12534271,15990781,16777183] emptyKnown (by decide +kernel)⟩
def s200 := point [1523,8191,9343,24481,216211,499711] [] 97 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x200 : PLift (Dead s200) := ⟨endWheel 3459372 [524287,1048447,1048573,1729687,2096893] emptyKnown (by decide +kernel)⟩
def s201 := point [191,283,1523,9343,24481,499711,524221] [] 101 524287
def w201 : WindowCase := ⟨s201,14188795902,[524287,579583,1048573,4636663,6896143,12534271,16777183,24952831,55350271,63963007,127926013,149138251,200548351,306151423,400504843,442802167,593492863,802193407,886799743,1186985983,1312175911,2046816223,2147477503,2147483647,3044239411,3204439087,3642723583,7094397943,8080274863,10497405031,10537308031,12774217327],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h201 : PLift (header w201=true) := ⟨by decide +kernel⟩
private def t201 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g201 : PLift (t201.Evidence w201 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x201 : PLift (Dead s201) := ⟨end_tree w201 emptyKnown h201.down t201 g201.down⟩
def s202 := point [191,283,1523,9343,24481,262111,499711] [] 100 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x202 : PLift (Dead s202) := ⟨endWheel 12534270 [524287,579583,1048573,4636663,6896143] emptyKnown (by decide +kernel)⟩
def s203 := point [61,191,283,1523,9343,24481,524221] [] 88 524287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x203 : PLift (Dead s203) := ⟨endWheel 6896142 [524287,579583,1048573,2209663,4636663] emptyKnown (by decide +kernel)⟩
def s204 := point [61,191,283,1523,8191,9343,24481] [] 82 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x204 : PLift (Dead s204) := ⟨endWheel 524286 [131071,216211,262111,499711,524221] (addKnown x165.down (addKnown x166.down (addKnown x172.down (addKnown x195.down (addKnown x196.down (addKnown x197.down (addKnown x198.down (addKnown x199.down (addKnown x200.down (addKnown x201.down (addKnown x202.down (addKnown x203.down emptyKnown)))))))))))) (by decide +kernel)⟩
def s205 := point [191,9343,31231,524287,2096893,6896143,50138623,67108351] [] 159 191154967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x205 : PLift (Dead s205) := ⟨endWheel 38305907970 [306151423,536866807,2147483647,6408105007,25632420031] emptyKnown (by decide +kernel)⟩
def s206 := point [1523,9343,31231,1048573,1729687,2096893,4194271,6267367] [] 154 191154967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x206 : PLift (Dead s206) := ⟨endWheel 2147483646 [200555743,306151423,761037007,1604445943,2147477503] emptyKnown (by decide +kernel)⟩
def s207 := point [191,1523,9343,31231,524221,783421,4636663,16777183,33554167] [] 165 191154967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x207 : PLift (Dead s207) := ⟨endWheel 112986203982 [306151423,400504843,593492863,761037007,1073733343,2147483647,3642723583,12774217327,25551699967,32743892101,39182374423,102529240063] emptyKnown (by decide +kernel)⟩
def s208 := point [191,9343,31231,524221,579583,6267367,16777183,24952831,33554167] [] 179 191154967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x208 : PLift (Dead s208) := ⟨endWheel 1604445942 [200555743,306151423,400504843,1073733343,1186985983] emptyKnown (by decide +kernel)⟩
def s209 := point [61,191,283,1523,8191,9343,12241] [] 81 31231
def w209 : WindowCase := ⟨s209,191154966,[31231,97927,131071,216211,262111,391711,499711,524221,524287,579583,783421,1048447,1048573,1566847,1729687,2096893,2209663,3459373,3810181,4194271,4636663,6267367,6896143,7995391,15990781,16777183,24952831,27675007,30481447,31981567,33554167,50138623,55350013,55350271,60962911,60964741,63963007,67108351,95132671,100278271,105510967,127926013],[s205,s206,s207,s208]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h209 : PLift (header w209=true) := ⟨by decide +kernel⟩
private def t209 : PrefixTree := .leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def g209 : PLift (t209.Evidence w209 0 0) := ⟨(PrefixTree.accept (by decide +kernel))⟩
def x209 : PLift (Dead s209) := ⟨end_tree w209 (addKnown x205.down (addKnown x206.down (addKnown x207.down (addKnown x208.down emptyKnown)))) h209.down t209 g209.down⟩
def s210 := point [61,191,283,1523,6121,9343,16381] [] 81 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x210 : PLift (Dead s210) := ⟨endWheel 579582 [31231,131071,216211,499711,524287] emptyKnown (by decide +kernel)⟩
def s211 := point [61,73,191,283,1523,16381,24481] [] 76 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x211 : PLift (Dead s211) := ⟨endWheel 499710 [31231,131071,149503,216211,223087] emptyKnown (by decide +kernel)⟩
def s212 := point [61,73,191,283,1523,12241,16381] [] 75 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x212 : PLift (Dead s212) := ⟨endWheel 223086 [31231,97927,131071,149503,216211] emptyKnown (by decide +kernel)⟩
def s213 := point [61,73,191,283,1523,8191,24481] [] 75 31231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x213 : PLift (Dead s213) := ⟨endWheel 262110 [31231,131071,149503,216211,223087] emptyKnown (by decide +kernel)⟩
def s214 := point [61,73,191,283,1523,6121] [] 60 8191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x214 : PLift (Dead s214) := ⟨endWheel 31230 [8191,9343,12241,16381,24481] (addKnown x204.down (addKnown x209.down (addKnown x210.down (addKnown x211.down (addKnown x212.down (addKnown x213.down emptyKnown)))))) (by decide +kernel)⟩
def s215 := point [61,73,191,283,1523,3061] [] 59 8191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x215 : PLift (Dead s215) := ⟨endWheel 149502 [8191,9343,16381,31231,131071] emptyKnown (by decide +kernel)⟩
def s216 := point [61,73,191,283,383,1523] [] 56 1524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x216 : PLift (Dead s216) := ⟨endWheel 8190 [1531,1951,3061,6091,6121] (addKnown x15.down (addKnown x19.down (addKnown x20.down (addKnown x157.down (addKnown x158.down (addKnown x214.down (addKnown x215.down emptyKnown))))))) (by decide +kernel)⟩
end OMA.QA1523

namespace OMA.SixtyOne
open Finset ElevenCensusReplay ElevenReplaySound
theorem exclude_1523 {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(61+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*61)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (61+1 : ℕ).factorization 3 = 5) :
    ¬Begins R [71,73,127,191,283,383,1523] := by
  intro ord
  have r := live_from_h4 ha pr bal unused budget
  have live := follow_prefix (s:=along [2,1,1,1] [31,61]) r ord (by decide)
  exact OMA.QA1523.x216.down ha _ live
end OMA.SixtyOne

namespace OMA.SixtyOneDivision
open Finset SixtyOne

theorem begins_filter {S : Finset ℕ} {prior : List ℕ} {last : ℕ}
    (h : Begins S (prior ++ [last])) (small : ∀ p ∈ prior, p ≤ last) :
    S.filter (· ≤ last) = (prior ++ [last]).toFinset := by
  induction prior generalizing S with
  | nil =>
    obtain ⟨hl,least,_⟩ := h
    ext p
    simp only [mem_filter,List.nil_append,List.toFinset_cons,List.toFinset_nil,
      insert_empty_eq,mem_singleton]
    exact ⟨fun hp => le_antisymm hp.2 (least p hp.1),fun hp => by subst p; exact ⟨hl,le_rfl⟩⟩
  | cons p ps ih =>
    obtain ⟨hp,_,hrest⟩ := h
    have tail := ih hrest (fun x hx => small x (List.mem_cons_of_mem _ hx))
    have spl : S = insert p (S.erase p) := (insert_erase hp).symm
    rw [spl,filter_insert,if_pos (small p List.mem_cons_self),tail]
    simp only [List.cons_append,List.toFinset_cons]

theorem first_slice :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1.H1 := by
  intro a R ha pr bal unused budget
  obtain ⟨_,q,hq,h⟩ := forced_from_h4 ha pr bal unused budget
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact (exclude_487 ha pr bal unused budget h).elim
  · exact (exclude_761 ha pr bal unused budget h).elim
  · exact (exclude_1523 ha pr bal unused budget h).elim
  · exact begins_filter (prior := [71,73,127,191,283,383]) h (by decide)

end OMA.SixtyOneDivision

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1.H1 := OMA.SixtyOneDivision.first_slice
