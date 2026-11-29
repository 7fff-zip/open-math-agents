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
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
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
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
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
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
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

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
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

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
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
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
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

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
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

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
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

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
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

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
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

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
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

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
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

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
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

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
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

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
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

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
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

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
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

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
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

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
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

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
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

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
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

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

end OMA.ElevenReplaySound

namespace OMA.SixtyOneWindow
open Finset ElevenReplaySound ElevenPartitionBridge ElevenCensusReplay

theorem raise_floor {side a s S} (r : Realizes side a s S) {k : ℕ}
    (hs : ∀ p∈S,k≤p) : Realizes side a {s with first:=max s.first k} S :=
  {r with lower := fun p hp => max_le (r.lower p hp) (hs p hp),
          first_two := r.first_two.trans (le_max_left _ _)}

private theorem from_slots {side a s S} (r : Realizes side a s S)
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

private theorem cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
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

private theorem doubles_empty {H z : ℕ} (fuel : ℕ) (above : H<z) :
    doubles H fuel z=[] := by cases fuel <;> simp [doubles,Nat.not_le.mpr above]

private theorem doubles_bounds {H fuel z x : ℕ} (mem : x∈doubles H fuel z) :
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

private theorem filter_skip {H L : ℕ} (fuel z k : ℕ)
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

private theorem window_pred (lo hi : ℕ) (xs : List ℕ) (upper : ∀ x∈xs, x≤hi+1) :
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
private theorem small_product_coprime {p B : ℕ} (hp : p.Prime) (h : B < p) (xs : List ℕ)
    (bound : xs.all (fun n => decide (0 < n ∧ n ≤ B)) = true) : Nat.Coprime p xs.prod := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have lo : 0 < n ∧ n ≤ B := of_decide_eq_true (List.all_eq_true.mp bound n hn)
  exact Nat.coprime_of_lt_prime lo.1.ne' (lo.2.trans_lt h) hp

def wheel127 : ℕ := 4014476939333036189094441199026045136645885247730
private def factors127 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
set_option maxRecDepth 100000 in
private theorem wheel127_coprime {p : ℕ} (hp : p.Prime) (h : 127 < p) : Nat.Coprime p wheel127 := by
  have e : factors127.prod = wheel127 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors127 (by decide +kernel)
def wheel1021 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
private def factors1021 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021]
set_option maxRecDepth 100000 in
private theorem wheel1021_coprime {p : ℕ} (hp : p.Prime) (h : 1021 < p) : Nat.Coprime p wheel1021 := by
  have e : factors1021.prod = wheel1021 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors1021 (by decide +kernel)
def wheel8191 : ℕ := 16255178265053877384476057227203628360596426037712774238424901128382017272219718481680189944001603471361614497372026729071330276912666363905596937518451126264972166011215972518559136741738897083235675474633868732995335758866861881163272621901774166694814870499590268768968879145866618265294908328048113038869956550810611564107105605254604030808978555419838586876734612530993245604520077477858923073371640650665958734995577575314691979535074165021966765788768541058686364449086549124285976623209800850818847019225689360302265339395286248947605587045759434740073815282762189528414642504325605258289017326737679479990447260662939568930356828898799801647788083107178503742043976388972409835326468665417347658330163101456059365867331563801537462941685419893087707841254162921593613458604254612933964356300319288272776886587522371491308172906302038530486868082642950736829404992163662386988338568594329153458366132216390288298553213377389661351859584498644023931367739939674166403623325502067183846343629783651668929439887137020271570745611693110128996936952901897797159691665592631415531720210670582235794632053040945388096911228491550318039769504381975888755388432712659174066991213500517981813858989891897157745845267754190409169624829943727380155411917553612104019794378090124209597839277942193194598065201765781835968137879748000120393702721235572023796950662531803202935629184807053110378168317417682544516947721446491933324718474306684593011184736424097521846845138717107687104317495106765982941270054059761630950806097626439061696535501990066206453115955157514128671355118122714667438226942214955830541816620531067132522842907031465554017639496189289065899219793121626770457387105917377982731476348097083815709107484265710980565777236399104537865740351479267529615464505935271771997054365397019968177584200153592841649549373019524975351033560635001313054382445406358946736336819539068781450641914321187111958007863012829683076030767536938852214813317547870487964376903074285610560893230570665753348322493277432676481958657366185328074024907316968260695405502183553266811407879635266685429868894808136357932080246516714012606646316036916104315572111849176810796651720756120619468564791066810993618401839920064015042687995052187760241651508318572750675783064422411292927360618268844539118675316874865174360542447454584126237161412776127380324165951338325247226202212446423012582191528575321784117520230880388631228840165858563091023244864638851277814112751018782589055988345739237020951050218598888227833540010861599458893312578411457219026794056059197902656042194910219620637249105638327388342489041686681179980011859025368822604399806811534335486244738477024671776834662085994389150996627532935296047233514106131891076500508563985803602955458864466773912863370462608437306709273873707446148287830072103827576762937763360669584655797918069727017050331462505290184616306726894376828381198026409151185939162154691298356758070101783073039865184250604512019248733601709724912114448481184011039949291166425404786230718331247891911805125193879073101221707971734501593011162285929335931904039292661800813826651321625084468171508501867827160832607679511473282258856724826178724246868776920970482596550443277328522413635502598663652248369343022592222713629659282806128273654229865485861315089469126983291209348314202417004645676220196954138466343596836847312709608667801185237001319385724657760263230183318266553836195685030467438807572622451027429885228383543608531294475879343639676125007180695485871042482210
private def factors8191 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191]
set_option maxRecDepth 100000 in
private theorem wheel8191_coprime {p : ℕ} (hp : p.Prime) (h : 8191 < p) : Nat.Coprime p wheel8191 := by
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
private theorem sameNode {s t : Node}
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

namespace OMA.SixtyOneDivision
open Finset ElevenPartitionStart ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private theorem counts_zero_one (R : Finset ℕ) {b : ℕ}
    (h : (∑ r ∈ R, cost r) = b) (hb : b ≤ 1) :
    count R 1 = b ∧ ∀ j, 1 < j → count R j = 0 := by
  have bound (r : ℕ) (hr : r ∈ R) : cost r ≤ b := by
    rw [← h]
    exact single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hr
  have none (j : ℕ) (hj : 1 < j) : count R j = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
    have := bound r hr
    omega
  have eq := partition_value R (fun r hr => (bound r hr).trans (by omega))
  rw [h] at eq
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = b at eq
  rw [none 2 (by decide), none 3 (by decide), none 4 (by decide), none 5 (by decide)] at eq
  exact ⟨by omega,none⟩

theorem normalized_realizes {a : ℕ} {R : Finset ℕ} {s : Node}
    (parts : s.parts = [] ∨ s.parts = [1]) (den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset)
    (nodup : s.openPrimes.Nodup)
    (old : ∀ p ∈ s.openPrimes, p.Prime ∧ 5 ≤ p ∧ p < s.first)
    (excludedLow : ∀ p ∈ excluded true, p < s.first)
    (five : 5 ≤ s.first) (pr : ∀ p ∈ R, s.first ≤ p ∧ p.Prime)
    (bal : (2^a+1)*2^s.twos*(∏ p ∈ R,(p+1)) = 2^(a+1)*s.denominator*(∏ p ∈ R,p))
    (no : ∀ p ∈ R, ¬257 ∣ p+1)
    (total : (∑ p ∈ R,cost p) = s.parts.sum) : Realizes true a s R := by
  have small : s.parts.sum ≤ 1 := by rcases parts with h|h <;> simp [h]
  have split := counts_zero_one R total small
  refine ⟨⟨?_,?_,?_,no,total,?_⟩,den,nodup,?_,?_,by omega,fun p hp => (pr p hp).1,?_,by omega⟩
  · intro p hp
    have h := old p (List.mem_toFinset.mp hp)
    exact ⟨h.1,h.2.1⟩
  · intro p hp
    exact ⟨(pr p hp).2,five.trans (pr p hp).1⟩
  · apply disjoint_left.mpr
    intro p hp hr
    exact (not_lt_of_ge (pr p hr).1) (old p (List.mem_toFinset.mp hp)).2.2
  · simpa only [← den] using bal
  · rcases parts with h | h <;> simp [h]
  · intro j positive
    by_cases same : j = 1
    · subst j
      rw [split.1]
      rcases parts with h | h <;> simp [h]
    · rw [split.2 j (by omega)]
      rcases parts with h | h <;> simp [h,same,Ne.symm same]
  · apply disjoint_left.mpr
    intro p hf hr
    exact (not_lt_of_ge (pr p hr).1) (excludedLow p (List.mem_toFinset.mp hf))

end OMA.SixtyOneDivision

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
namespace OMA.QA1531
open OMA.SixtyOneDivision
open OMA.SixtyOneDirect OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.SixtyOneWindow
def s0 : Node := ⟨[127,191,1697,3061,131071,149503,499423,524287],[],166153514590626857222505718766151029,118,7612801⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v0 : WindowCase := ⟨s0,929901477732,[16777183,27803647,33292033,63926143,67108351,99356671,151895047,165953023,536866807,1984305493,2147483647,4261412863,5319185407,6104946751,8182546303,8522760703,12717556987,12717653887,12838666591,16237221823,21076034047,25435307773,29240394751,38581341937,68718952447,113883742207,170213926933,195677926783,225986320003,225988050943,252006797737,340427866111,406961811391,410168594431,467846316031,504013595473,507982206463,674433085471,679743586303,781433172031,813923622781,821674661887],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h0 : PLift (header v0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b0_0 : PLift (piece v0 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b0_1 : PLift (piece v0 1 1=true) := ⟨by decide +kernel⟩
lemma x0 : Dead s0 := close_halves v0 emptyKnown h0.down b0_0.down b0_1.down
def s1 : Node := ⟨[73,3061,434431,499423,1048573,4194271,6209773],[],340282443874941558220511819545487181707,129,7612801⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1 : PLift (Dead s1) := ⟨endWheel 612366630 [28601983,33554167,38273023,63926143,228815863] emptyKnown (by decide +kernel)⟩
def s2 : Node := ⟨[191,1697,9343,15493,24481,131071,524221,524287],[],10633824126377477305027959696202440497,124,7612801⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x2 : PLift (Dead s2) := ⟨endWheel 68718952446 [67108351,165953023,200548351,306151423,400504843,536866807,802193407,2147483647,2658832447,4632035167,6417498301,12120731647,16245556981,29276925823,39182374423,40173596887,64982227927] emptyKnown (by decide +kernel)⟩
def s3 : Node := ⟨[191,1697,9343,24481,262111,1048573,1983103,4194271],[],43556152822157905059068905540548877739843,136,7612801⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x3 : PLift (Dead s3) := ⟨endWheel 306151422 [12534271,27803647,33554167,165953023,200548351] emptyKnown (by decide +kernel)⟩
def s4 : Node := ⟨[9343,16381,24481,131071,434431,499711,776221,1048573],[],22300747762663906314101053182606071917334693,145,7612801⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v4 : WindowCase := ⟨s4,137412739230,[12534271,33548287,63963007,67108351,99356287,127926013,200548351,306151423,397425151,536866807,802193407,2046816223,2147477503,2147483647,3179401207,4294148101,6417498301,12717604831,16374529663,29276925823,32471110663,68718952447,102680748031,113882611201],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h4 : PLift (header v4=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b4_0 : PLift (piece v4 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b4_1 : PLift (piece v4 1 1=true) := ⟨by decide +kernel⟩
lemma x4 : Dead s4 := close_halves v4 emptyKnown h4.down b4_0.down b4_1.down
def s5 : Node := ⟨[61,73,127,191,1531,1697],[],72124022415367079,57,1698⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v5 : WindowCase := ⟨s5,7612800,[1951,3061,6121,8191,9343,12241,15493,15607,16381,18541,24481,31231,48991,74167,97927,131071,149503,195967,223087,249727,262111,388111,391711,434431,499423,499711,524221,524287,569983,776221,783421,783487,892351,952087,1048447,1048573,1169683,1554733,1566847,1983103,2096893,2338603,2373247,3104887,3109213,3135487,3810181,3995647,4194271,4746493,5975071,6209773,6267367],[s0,s1,s2,s3,s4]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h5 : PLift (header v5=true) := ⟨by decide +kernel⟩
private def trees5 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass5 : PLift (trees5.Evidence v5 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x5 : Dead s5 := OMA.SixtyOneDivision.end_tree v5 (addKnown x0 (addKnown x1.down (addKnown x2.down (addKnown x3.down (addKnown x4 emptyKnown))))) h5.down trees5 pass5.down
def s6 : Node := ⟨[127,283,1951,4583,6121,8191,9343],[],38687980539918953958009733,86,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x6 : PLift (Dead s6) := ⟨endWheel 293310 [71881,73327,131071,249727,262111] emptyKnown (by decide +kernel)⟩
def s7 : Node := ⟨[73,4583,8191,12241,15607,71881,131071],[],1267651335039495064975563966721,101,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x7 : PLift (Dead s7) := ⟨endWheel 36803070 [4194271,9114487,18771967,33554167,36457951] emptyKnown (by decide +kernel)⟩
def s8 : Node := ⟨[4583,8191,12241,15607,71881,149503],[],19807070740851176309968333561,95,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x8 : PLift (Dead s8) := ⟨endWheel 100278270 [1048447,1566847,2096893,18771967,36803071] emptyKnown (by decide +kernel)⟩
def s9 : Node := ⟨[73,12241,15607,71881,262111,293311],[],19807060130041472520230892407,95,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x9 : PLift (Dead s9) := ⟨endWheel 100278270 [1566847,9114487,36457951,36803071,38273023] emptyKnown (by decide +kernel)⟩
def s10 : Node := ⟨[73,4583,12241,15607,71881,262111],[],309486369675805096161474271,89,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x10 : PLift (Dead s10) := ⟨endWheel 36803070 [391711,499423,524221,524287,783421,1048573,1566847,6267367,9114487,16777183,18771967,36457951] emptyKnown (by decide +kernel)⟩
def s11 : Node := ⟨[73,8191,12241,15607,71881,293311],[],618972990546637498667401367,90,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x11 : PLift (Dead s11) := ⟨endWheel 36803070 [391711,499423,524287,783421,1048447,1048573,1566847,2096893,6267367,9114487,16777183,36457951] emptyKnown (by decide +kernel)⟩
def s12 : Node := ⟨[73,4583,8191,12241,15607,71881],[],9671485950664106209425151,84,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v12 : WindowCase := ⟨s12,2147483646,[391711,499423,524287,783421,1048447,1048573,1566847,2096893,6267367,9114487,16777183,18771967,36457951,36803071,38273023,63926143,100278271,150157411,200555743,224402011,291663583,300314821,600629641,600629647,600702943,612366631,802224127,1166654431,1224734431,1604445943,1604452351,2147477503],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h12 : PLift (header v12=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b12_0 : PLift (piece v12 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b12_1 : PLift (piece v12 1 1=true) := ⟨by decide +kernel⟩
lemma x12 : Dead s12 := close_halves v12 emptyKnown h12.down b12_0.down b12_1.down
def s13 : Node := ⟨[73,127,283,8191,12241,15607,73327,131071],[],10141213462425003350212333223189,104,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x13 : PLift (Dead s13) := ⟨endWheel 33554166 [1566847,3109213,4194271,4600447,9114487,10577407,21154813,33292033] emptyKnown (by decide +kernel)⟩
def s14 : Node := ⟨[127,283,8191,12241,15607,73327,149503],[],158456609397304093772746032749,98,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x14 : PLift (Dead s14) := ⟨endWheel 147214302 [579583,1048447,1566847,2096893,3109213,4600447,4636663,100278271] emptyKnown (by decide +kernel)⟩
def s15 : Node := ⟨[73,127,283,12241,15607,73327,262111],[],2475891636634872048453976139,92,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v15 : WindowCase := ⟨s15,4860062160,[391711,499423,524221,524287,579583,783421,1048573,1566847,3109213,4600447,4636663,6267367,9114487,10577407,16777183,21154813,36457951,38273023,63926143,100278271,147214303,169238527,200555743,226972621,291663583,294428671,303792127,338477053,505773637,593492863,612366631,671665261,802224127,1121862373,1166654431,1177714687,1186985983,1224734431,1312175911,1604445943,1604452351,1759814557,2023094551,2130434143,2147477503,2147483647,2261391871,2449165183,2603853001,2707816063,2740669951,4261412863,4666617343,4666617727,4710858751],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h15 : PLift (header v15=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b15_0 : PLift (piece v15 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b15_1 : PLift (piece v15 1 1=true) := ⟨by decide +kernel⟩
lemma x15 : Dead s15 := close_halves v15 emptyKnown h15.down b15_0.down b15_1.down
def s16 : Node := ⟨[73,127,283,8191,12241,15607,73327],[],77371908831282307682190059,87,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v16 : WindowCase := ⟨s16,4666617726,[391711,499423,524287,579583,783421,1048447,1048573,1566847,2096893,3109213,4600447,4636663,6267367,9114487,10577407,16777183,21154813,36457951,38273023,63926143,100278271,147214303,169238527,200555743,226972621,291663583,294428671,303792127,338477053,505773637,532610821,593421001,593492863,612366631,671665261,802224127,1121862373,1166654431,1177714687,1186985983,1224734431,1312175911,1604445943,1604452351,1759814557,2023094551,2147477503,2147483647,2261391871,2603853001,2707816063,2740669951,4260888607,4261412863,4666617343],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h16 : PLift (header v16=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b16_0 : PLift (piece v16 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b16_1 : PLift (piece v16 1 1=true) := ⟨by decide +kernel⟩
lemma x16 : Dead s16 := close_halves v16 emptyKnown h16.down b16_0.down b16_1.down
def s17 : Node := ⟨[18771967,2147483647,2261391871,6417760441,137422045183,155539472383],[],3213876088528780703087901051979053075664662076218673545855047,202,307557503887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x17 : PLift (Dead s17) := ⟨endWheel 3364754786091006 [821473336447,1099376361463,1642946672893,8795010891703,1125761394137983] emptyKnown (by decide +kernel)⟩
def s18 : Node := ⟨[283,4583,8191,12241,15607,74167,131071],[],5070607514387345909608226290237,103,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v18 : WindowCase := ⟨s18,307557503886,[1048447,1566847,2096893,4194271,18771967,20751823,33554167,67108351,100278271,150157411,224402011,300314821,536866807,593421001,600629641,600629647,600702943,607576063,1073733343,1359629443,1604452351,2147205121,2147483647,2261391871,2315048737,2402793571,3208880221,4747365751,4805623807,4860608503,6417760441,6417809407,8588877823,9611247103,11745531817,14361728767,28723439203,28723457407,37040779807,51342474751,68718952447,72355706341,76880594431,80968429291,97815186943,137422045183,137437872127,155539472383,161936858581,169978190383,205368334111,261809672407,274810540063,274842255487,307522086463],[s17]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h18 : PLift (header v18=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b18_0 : PLift (piece v18 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b18_1 : PLift (piece v18 1 1=true) := ⟨by decide +kernel⟩
lemma x18 : Dead s18 := close_halves v18 (addKnown x17.down emptyKnown) h18.down b18_0.down b18_1.down
def s19 : Node := ⟨[283,4583,12241,15607,74167,262111],[],1237946009522961284844887587,91,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v19 : WindowCase := ⟨s19,161936858580,[391711,499423,524221,524287,579583,783421,1048573,1566847,4636663,6267367,16777183,18771967,20751823,63926143,100278271,200555743,224402011,593492863,600702943,607576063,802224127,1186985983,1312175911,1359629443,1604445943,1604452351,2147477503,2147483647,2261391871,2315048737,4805623807,4860608503,6417809407,8182546303,9611247103,10497405031,11745531817,14361673771,14361728767,20994814591,28723439203,28723457407,37040779807,38879973073,51342344191,51342474751,57446695087,80968429291,97815186943,113514550537,114893390167,130904524063,151934205823,153760309951,155539472383],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h19 : PLift (header v19=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b19_0 : PLift (piece v19 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b19_1 : PLift (piece v19 1 1=true) := ⟨by decide +kernel⟩
lemma x19 : Dead s19 := close_halves v19 emptyKnown h19.down b19_0.down b19_1.down
def s20 : Node := ⟨[283,8191,12241,15607,74167,293311],[],2475893023826462635622696699,92,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v20 : WindowCase := ⟨s20,8182546302,[391711,499423,524287,579583,783421,1048447,1048573,1566847,2096893,4636663,6267367,16777183,63926143,100278271,150175231,200555743,593421001,593492863,607576063,664056103,802224127,1186985983,1312175911,1604445943,1604452351,2147477503,2147483647,2261391871,2315048737,4747365751,4860608503,6417809407],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h20 : PLift (header v20=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b20_0 : PLift (piece v20 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b20_1 : PLift (piece v20 1 1=true) := ⟨by decide +kernel⟩
lemma x20 : Dead s20 := close_halves v20 emptyKnown h20.down b20_0.down b20_1.down
def s21 : Node := ⟨[283,4583,8191,12241,15607,74167],[],38685960390836614579946947,86,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v21 : WindowCase := ⟨s21,9611247102,[391711,499423,524287,579583,783421,1048447,1048573,1566847,2096893,4636663,6267367,16777183,18771967,20751823,63926143,100278271,150157411,200555743,224402011,300314821,593421001,593492863,600629641,600629647,600702943,607576063,802224127,1186985983,1312175911,1359629443,1604445943,1604452351,2147477503,2147483647,2261391871,2315048737,4747365751,4805623807,4860608503,6417809407,8182546303,8588877823],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h21 : PLift (header v21=true) := ⟨by decide +kernel⟩
private def trees21 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf) .leaf) .leaf) .leaf))))) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass21 : PLift (trees21.Evidence v21 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩
lemma x21 : Dead s21 := OMA.SixtyOneDivision.end_tree v21 emptyKnown h21.down trees21 pass21.down
def s22 : Node := ⟨[127,15607,97927,262111,18771967,1073733343,2707816063],[],713623846378980108177298449628125383383638143,150,12119064631⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x22 : PLift (Dead s22) := ⟨endWheel 549686607870 [76289273887,130904524063,152578547773,205367803903,407526735871] emptyKnown (by decide +kernel)⟩
def s23 : Node := ⟨[73,127,283,4583,15607,97927,131071,262111],[],162259352221812936721692853937947,108,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v23 : WindowCase := ⟨s23,12119064630,[4194271,4600447,9114487,10577407,18771967,20751823,21154813,33292033,33554167,36457951,38273023,50138623,57189367,67108351,147214303,169238527,169955971,291663583,294428671,303792127,338477053,339911941,536866807,600702943,671665261,1073733343,1121862373,1166654431,1177714687,1830059743,2147483647,2261391871,2402793571,2449165183,2603853001,2707816063,4261412863,4666617343,4666617727,4710858751,4805623807,4860062161,4898908381,5158799641,6059532607,8522758417,8522760703,9260319553,9333235447,9333235453,9421645621,9421717471,9611247103,9720124321,11745531817],[s22]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h23 : PLift (header v23=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b23_0 : PLift (piece v23 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b23_1 : PLift (piece v23 1 1=true) := ⟨by decide +kernel⟩
lemma x23 : Dead s23 := close_halves v23 (addKnown x22.down emptyKnown) h23.down b23_0.down b23_1.down
def s24 : Node := ⟨[73,127,283,8191,15607,97927,131071,293311],[],324518836141646871149650943274419,109,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x24 : PLift (Dead s24) := ⟨endWheel 33292032 [4194271,4600447,9114487,10577407,21154813] emptyKnown (by decide +kernel)⟩
def s25 : Node := ⟨[127,4583,8191,97927,499423,524287,4194271,10577407],[],1393796626746605496165437042300088562749073,141,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x25 : PLift (Dead s25) := ⟨endWheel 173279081472 [33554167,50138623,63926143,150157411,300314821,600629641,600629647,1073733343,2147483647,4261412863,4805623807,8182546303,8522758417,19069991323,76880594431,136348565503,137437872127] emptyKnown (by decide +kernel)⟩
def s26 : Node := ⟨[73,127,283,8191,97927,499423,4194271,16777183,18771967],[],356811929905142351637399972026640326451519941,149,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v26 : WindowCase := ⟨s26,267188722476,[57189367,63926143,169238527,294428671,303792127,338477053,600702943,1177714687,1830059743,2147483647,4261412863,4710858751,8182546303,9333216877,9421717471,9611247103,18843434941,24708824941,29280955903,33398590327,37686869881,38880645631,43325063167,76289273887,85973172223,136348565503,137437872127,149331470047,152578547521,152578547773,197670599527,205367803903],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h26 : PLift (header v26=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b26_0 : PLift (piece v26 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b26_1 : PLift (piece v26 1 1=true) := ⟨by decide +kernel⟩
lemma x26 : Dead s26 := close_halves v26 emptyKnown h26.down b26_0.down b26_1.down
def s27 : Node := ⟨[73,127,8191,97927,499423,4194271,16777183,20751823],[],1393796608275773021549148202683053287434863,141,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x27 : PLift (Dead s27) := ⟨endWheel 9333216876 [50138623,57189367,63926143,303792127,1830059743,2147483647,4261412863,8182546303] emptyKnown (by decide +kernel)⟩
def s28 : Node := ⟨[73,127,283,4583,8191,97927,499423,4194271,16777183],[],87112292215049568196780021603388319195709,137,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v28 : WindowCase := ⟨s28,313532612460,[33554167,38273023,50138623,57189367,63926143,150157411,169238527,169955971,294428671,300314821,303792127,338477053,339911941,600629641,600629647,1073733343,1177714687,1830059743,2147483647,4261412863,4710858751,4805623807,4898908381,6059532607,8182546303,8522758417,9333216877,9421717471,18843434941,19069991323,21662531017,24238130431,24708824941,29280955831,29280955903,33398590327,37686869881,38880645631,43325063167,76880594431,85973172223,96952521727,136348565503,137437872127,149331470047,156765068191,169978190383,174034913791,197670599527,203763363871,205367803903,267188722477,301492588021,301494960127,307557503887],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h28 : PLift (header v28=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b28_0 : PLift (piece v28 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b28_1 : PLift (piece v28 1 1=true) := ⟨by decide +kernel⟩
lemma x28 : Dead s28 := close_halves v28 emptyKnown h28.down b28_0.down b28_1.down
def s29 : Node := ⟨[73,127,283,8191,97927,499423,524287,4194271,18771967],[],11150373474151016181495875626672915043859749,144,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v29 : WindowCase := ⟨s29,18843434940,[33554167,38273023,50138623,57189367,63926143,169238527,294428671,303792127,338477053,600702943,1073733343,1177714687,1224734431,1830059743,2147483647,4261412863,4710858751,4898908381,4898937727,8182546303,8522758417,9333216877,9421717471,9611247103],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h29 : PLift (header v29=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b29_0 : PLift (piece v29 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b29_1 : PLift (piece v29 1 1=true) := ⟨by decide +kernel⟩
lemma x29 : Dead s29 := close_halves v29 emptyKnown h29.down b29_0.down b29_1.down
def s30 : Node := ⟨[73,127,8191,97927,499423,524287,4194271,20751823],[],43556146604771504855668455409951119857807,136,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x30 : PLift (Dead s30) := ⟨endWheel 303792126 [33554167,38273023,50138623,57189367,63926143] emptyKnown (by decide +kernel)⟩
def s31 : Node := ⟨[73,127,283,4583,8191,97927,499423,524287,4194271],[],2722259293979906695968280681350120083101,132,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x31 : PLift (Dead s31) := ⟨endWheel 294428670 [33554167,38273023,50138623,57189367,63926143,150157411,169238527,169955971] emptyKnown (by decide +kernel)⟩
def s32 : Node := ⟨[73,8191,97927,131071,499423,4600447,16777183,18771967],[],1427247749664517458469791310937796807244026047,151,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v32 : WindowCase := ⟨s32,627065224920,[38273023,50138623,57189367,63926143,67108351,147214303,536866807,600702943,671665261,1830059743,2147205121,2147483647,8182546303,9333216877,9611247103,21493288237,21493288351,29280955831,29280955903,33398590327,42986576473,68718952447,149331470047,205367803903,267188722477,274842255487,313532612461,350810518711,357623126911,392252512423,523619045503,626983895623],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h32 : PLift (header v32=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b32_0 : PLift (piece v32 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b32_1 : PLift (piece v32 1 1=true) := ⟨by decide +kernel⟩
lemma x32 : Dead s32 := close_halves v32 emptyKnown h32.down b32_0.down b32_1.down
def s33 : Node := ⟨[73,4583,8191,97927,131071,499423,4600447,16777183],[],348449176195146918389908397880090177422503,139,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x33 : PLift (Dead s33) := ⟨endWheel 1830059742 [38273023,50138623,57189367,63926143,67108351,147214303,150157411,300314821,536866807,600629641,600629647,671665261] emptyKnown (by decide +kernel)⟩
def s34 : Node := ⟨[73,8191,97927,131071,499423,524287,4600447,18771967],[],44601494835477497309813660436179582393513183,146,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x34 : PLift (Dead s34) := ⟨endWheel 147214302 [38273023,50138623,57189367,63926143,67108351] emptyKnown (by decide +kernel)⟩
def s35 : Node := ⟨[73,4583,8191,97927,131071,499423,524287,4600447],[],10889037405136785621393645417073822157767,134,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x35 : PLift (Dead s35) := ⟨endWheel 147214302 [38273023,50138623,57189367,63926143,67108351] emptyKnown (by decide +kernel)⟩
def s36 : Node := ⟨[73,127,283,4583,8191,97927,131071,499423,524287],[],85070623219443939256013385206926683901,127,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x36 : PLift (Dead s36) := ⟨endWheel 33554166 [4194271,4600447,10577407,16777183,18771967,20751823,21154813,33292033] (addKnown x25.down (addKnown x26 (addKnown x27.down (addKnown x28 (addKnown x29 (addKnown x30.down (addKnown x31.down (addKnown x32 (addKnown x33.down (addKnown x34.down (addKnown x35.down emptyKnown))))))))))) (by decide +kernel)⟩
def s37 : Node := ⟨[73,127,4583,8191,97927,131071,499423,579583],[],332307182422055639311207012472865223,119,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v37 : WindowCase := ⟨s37,9333216876,[4194271,4636663,18771967,33292033,33554167,38273023,50138623,57189367,63926143,67108351,150157411,169955971,300314821,303792127,339911941,536866807,593492863,600629641,600629647,600702943,1073733343,1186985983,1830059743,2147205121,2147483647,2402793571,4261412863,4805623807,4898908381,8182546303,8522758417,8522760703],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h37 : PLift (header v37=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b37_0 : PLift (piece v37 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b37_1 : PLift (piece v37 1 1=true) := ⟨by decide +kernel⟩
lemma x37 : Dead s37 := close_halves v37 emptyKnown h37.down b37_0.down b37_1.down
def s38 : Node := ⟨[73,127,283,4583,97927,131071,499423,1048447],[],20769214926602142388775595119260291,115,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x38 : PLift (Dead s38) := ⟨endWheel 20751822 [2096893,4194271,4600447,10577407,18771967] emptyKnown (by decide +kernel)⟩
def s39 : Node := ⟨[127,8191,4194271,4636663,16777183,50138623,4805623807,37332938623],[],784637716973866695915161998685229465560642813496704262473,190,68718952447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x39 : PLift (Dead s39) := ⟨endWheel 13040855287806 [75373593727,136348565503,137437872127,203763363871,3285483687943] emptyKnown (by decide +kernel)⟩
def s40 : Node := ⟨[127,8191,4194271,4636663,16777183,50138623,291663583,4805623807],[],6129982164022531248651007446893080734449640400804339433,183,68718952447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x40 : PLift (Dead s40) := ⟨endWheel 13040855287806 [75373593727,136348565503,137437872127,203763363871,3285483687943] emptyKnown (by decide +kernel)⟩
def s41 : Node := ⟨[127,8191,16777183,50138623,593492863,1073733343,4666617727,9611247103],[],6427752177076993695439769234006562522248161131647872194858689,203,68718952447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x41 : PLift (Dead s41) := ⟨endRun 2 (by decide +kernel)⟩
def s42 : Node := ⟨[127,8191,4636663,16777183,50138623,600702943,1073733343,9333235453],[],6277101735534245050498633291477744597736854476491275589051,193,68718952447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x42 : PLift (Dead s42) := ⟨endWheel 3285483687942 [75373593727,136348565503,152578547521,203763363871,1194654137983] emptyKnown (by decide +kernel)⟩
def s43 : Node := ⟨[73,127,4583,8191,15607,97927,131071,524287,579583],[],5444521393804941365312826246150200368609,133,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v43 : WindowCase := ⟨s43,68718952446,[4194271,4636663,9114487,16777183,18771967,33292033,33554167,36457951,38273023,50138623,57189367,67108351,150157411,169955971,291663583,300314821,303792127,339911941,536866807,593492863,600629641,600629647,600702943,1073733343,1166654431,1186985983,1224734431,1830059743,2147205121,2147483647,2402793571,4261412863,4666617343,4666617727,4805623807,4898908381,4898937727,8522758417,8522760703,9260319553,9333235447,9333235453,9611247103,18664192801,19069991323,20885849251,21662494207,29280955831,29280955903,33398590327,36335655547,37332938623,37332938743,37332942847,38880645631],[s39,s40,s41,s42]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h43 : PLift (header v43=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b43_0 : PLift (piece v43 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b43_1 : PLift (piece v43 1 1=true) := ⟨by decide +kernel⟩
lemma x43 : Dead s43 := close_halves v43 (addKnown x39.down (addKnown x40.down (addKnown x41.down (addKnown x42.down emptyKnown)))) h43.down b43_0.down b43_1.down
def s44 : Node := ⟨[73,4583,15607,97927,1048447,1048573,4194271,4600447],[],2787593175473599093943133387127279213551229,142,57189367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x44 : PLift (Dead s44) := ⟨endWheel 21493288236 [147214303,612366631,671665261,2147477503,2147483647,4805623807,8588877823,20885849251] emptyKnown (by decide +kernel)⟩
def s45 : Node := ⟨[127,283,1048447,1048573,9114487,18771967,33554167,50138623],[],2923003315118015810981840383949654711170215247583,162,57189367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x45 : PLift (Dead s45) := ⟨endWheel 1177714686 [291663583,294428671,593421001,600702943,1073733343] emptyKnown (by decide +kernel)⟩
def s46 : Node := ⟨[127,15607,97927,1048447,1048573,18771967,21154813,33554167],[],730750819899750969759591535280644466687884391057,160,57189367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x46 : PLift (Dead s46) := ⟨endWheel 407526735870 [600702943,1073733343,2147477503,2147483647,2707816063,4260888607,4261412863,8522758417,8588877823,9611247103,76289273887,137422045183,152578547521,152578547773,205367803903,272696870911,272729643007] emptyKnown (by decide +kernel)⟩
def s47 : Node := ⟨[73,127,283,4583,15607,97927,131071,1048447,1048573],[],680565050300930555128130694661883025487,130,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x47 : PLift (Dead s47) := ⟨endWheel 57189366 [4194271,4600447,9114487,10577407,18771967,20751823,21154813,33292033,33554167,36457951,38273023,50138623] (addKnown x44.down (addKnown x45.down (addKnown x46.down emptyKnown))) (by decide +kernel)⟩
def s48 : Node := ⟨[73,127,283,4583,15607,97927,131071,524287,1048447],[],340282849670098293544142618122147590853,129,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x48 : PLift (Dead s48) := ⟨endWheel 16777182 [2096893,4194271,4600447,9114487,10577407] emptyKnown (by decide +kernel)⟩
def s49 : Node := ⟨[73,127,283,4583,8191,15607,97927,131071,1048573],[],5316919526704661444073490143016751311,123,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x49 : PLift (Dead s49) := ⟨endWheel 20751822 [4194271,4600447,9114487,10577407,18771967] emptyKnown (by decide +kernel)⟩
def s50 : Node := ⟨[73,127,4583,15607,97927,131071,579583,1048447],[],1329230123408486085687893848709321119,121,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x50 : PLift (Dead s50) := ⟨endWheel 33292032 [2096893,4194271,4636663,9114487,18771967] emptyKnown (by decide +kernel)⟩
def s51 : Node := ⟨[73,127,283,4583,8191,15607,97927,131071],[],5070624102189033518957182898107,103,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x51 : PLift (Dead s51) := ⟨endWheel 2096892 [499423,524287,579583,1048447,1048573] (addKnown x36.down (addKnown x37 (addKnown x38.down (addKnown x43 (addKnown x47.down (addKnown x48.down (addKnown x49.down (addKnown x50.down emptyKnown)))))))) (by decide +kernel)⟩
def s52 : Node := ⟨[127,283,8191,15607,97927,149503,293311],[],5070611584214540229580293873179,103,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x52 : PLift (Dead s52) := ⟨endWheel 50138622 [579583,1048447,2096893,4600447,4636663] emptyKnown (by decide +kernel)⟩
def s53 : Node := ⟨[127,283,4583,8191,15607,97927,149503],[],79228576120415660756556988387,97,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v53 : WindowCase := ⟨s53,2603853000,[499423,524287,579583,1048447,1048573,2096893,4600447,4636663,16777183,18771967,20751823,50138623,63926143,147214303,150157411,151895047,294428671,300314821,338474791,532610821,593421001,593492863,600629641,600629647,600702943,1121862373,1177714687,1186985983,1312175911,2147477503,2147483647,2261391871],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h53 : PLift (header v53=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b53_0 : PLift (piece v53 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b53_1 : PLift (piece v53 1 1=true) := ⟨by decide +kernel⟩
lemma x53 : Dead s53 := close_halves v53 emptyKnown h53.down b53_0.down b53_1.down
def s54 : Node := ⟨[73,127,283,15607,97927,262111,293311],[],79228533677019798990500133869,97,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x54 : PLift (Dead s54) := ⟨endWheel 150175230 [499423,524221,524287,579583,1048573,4600447,4636663,9114487,10577407,16777183,21154813,36457951,38273023,50138623,57189367,63926143,147214303] emptyKnown (by decide +kernel)⟩
def s55 : Node := ⟨[73,127,283,4583,15607,97927,262111],[],1237950059294679499825993957,91,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x55 : PLift (Dead s55) := ⟨endWheel 21154812 [499423,524221,524287,579583,1048573,4600447,4636663,9114487,10577407,16777183,18771967,20751823] emptyKnown (by decide +kernel)⟩
def s56 : Node := ⟨[73,127,283,8191,15607,97927,293311],[],2475901123373186068235162189,92,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x56 : PLift (Dead s56) := ⟨endWheel 9114486 [499423,524287,579583,1048447,1048573,2096893,4600447,4636663] emptyKnown (by decide +kernel)⟩
def s57 : Node := ⟨[73,127,283,4583,8191,15607,97927],[],38686086946685639988686917,86,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x57 : PLift (Dead s57) := ⟨endWheel 2096892 [499423,524287,579583,1048447,1048573] emptyKnown (by decide +kernel)⟩
def s58 : Node := ⟨[127,283,12241,15607,131071,149503,262111,293311],[],2658457528496873278775862687672579587,122,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x58 : PLift (Dead s58) := ⟨endWheel 536866806 [3109213,4194271,4600447,33292033,33554167,67108351,100278271,147214303,150175231,151895047,294428671,338474791] emptyKnown (by decide +kernel)⟩
def s59 : Node := ⟨[4583,12241,262111,499423,16777183,67108351,338474791,4261412863],[],3064991082093326015772836568211699680621761825382792607,182,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x59 : PLift (Dead s59) := ⟨endWheel 549686607870 [10831193311,14361728767,307521206527,410688096127,459575320543] emptyKnown (by decide +kernel)⟩
def s60 : Node := ⟨[127,12241,262111,499423,16777183,67108351,338474791,4805623807],[],95780971317961762300898678553363555855437121723274487,177,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x60 : PLift (Dead s60) := ⟨endRun 2 (by decide +kernel)⟩
def s61 : Node := ⟨[127,4583,262111,499423,16777183,67108351,338474791,6417809407],[],47890485661484266423336989921731183659916530215851281,176,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x61 : PLift (Dead s61) := ⟨endRun 2 (by decide +kernel)⟩
def s62 : Node := ⟨[127,4583,12241,262111,499423,16777183,67108351,338474791],[],91343852365391521089786095237326423642271657503,157,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x62 : PLift (Dead s62) := ⟨endRun 3 (by decide +kernel)⟩
def s63 : Node := ⟨[4583,12241,149503,262111,499423,16777183,536866807,1177714687,2147483647],[],6427752177869200877501364770524867068516271277960495979363601,203,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x63 : PLift (Dead s63) := ⟨endRun 2 (by decide +kernel)⟩
def s64 : Node := ⟨[283,131071,262111,524287,63926143,151895047,600702943,1604452351],[],12259964327265990868954013465711197891321791178606250621,184,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x64 : PLift (Dead s64) := ⟨endWheel 35184036545022 [68718952447,274842779713,549686607871,1099503239167,9262642416127] emptyKnown (by decide +kernel)⟩
def s65 : Node := ⟨[283,131071,262111,524287,63926143,151895047,600702943,2147483647,6417809407],[],105312291671656435016497989196691749895238656648319614318097462659,217,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x65 : PLift (Dead s65) := ⟨endWheel 14529920497446 [68718952447,274842779713,549686607871,1099503239167,9262642416127] emptyKnown (by decide +kernel)⟩
def s66 : Node := ⟨[283,262111,499423,524287,18771967,151895047,536866807,1604452351,2147483647],[],26328072919925176842621806101870322939366703431460611514414243611,215,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x66 : PLift (Dead s66) := ⟨endRun 2 (by decide +kernel)⟩
def s67 : Node := ⟨[149503,262111,4194271,224402011,1186985983,4261412863,8182546303],[],392318858488148770112953292848994864302911038548212663707,189,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x67 : PLift (Dead s67) := ⟨endWheel 5015856746622 [28723457407,137437872127,151934205823,549686607871,1254122061823] emptyKnown (by decide +kernel)⟩
def s68 : Node := ⟨[127,4583,149503,262111,63926143,100278271,536866807,593492863],[],11972621413614690040741829548145890150123944153954433,174,9421717471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x68 : PLift (Dead s68) := ⟨endWheel 1392270009966 [51342474751,175404095743,307521206527,549686607871,1254122061823] emptyKnown (by decide +kernel)⟩
def s69 : Node := ⟨[127,283,4583,12241,15607,131071,149503,262111],[],41538540501724007066321340480252811,116,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v69 : WindowCase := ⟨s69,9421717470,[391711,499423,524221,524287,579583,783421,1048573,1566847,3109213,4194271,4600447,4636663,6267367,16777183,18771967,20751823,33292033,33554167,63926143,67108351,100278271,147214303,151895047,200555743,224402011,294428671,338474791,536866807,593492863,600702943,802224127,1073733343,1121862373,1177714687,1186985983,1312175911,1604445943,1604452351,1759814557,2130434143,2147477503,2147483647,2261391871,2402793571,2603853001,3208880221,4261412863,4710858751,4805623807,6417760441,6417809407,8182546303,8522758417,8522760703,9421645621],[s59,s60,s61,s62,s63,s64,s65,s66,s67,s68]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h69 : PLift (header v69=true) := ⟨by decide +kernel⟩
private def trees69 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf) (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass69 : PLift (trees69.Evidence v69 0 0) := ⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x69 : Dead s69 := OMA.SixtyOneDivision.end_tree v69 (addKnown x59.down (addKnown x60.down (addKnown x61.down (addKnown x62.down (addKnown x63.down (addKnown x64.down (addKnown x65.down (addKnown x66.down (addKnown x67.down (addKnown x68.down emptyKnown)))))))))) h69.down trees69 pass69.down
def s70 : Node := ⟨[127,283,8191,12241,15607,131071,149503,293311],[],83077114718260160872504745221398947,117,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v70 : WindowCase := ⟨s70,2147483646,[391711,499423,524287,579583,783421,1048447,1048573,1566847,2096893,3109213,4194271,4600447,4636663,6267367,16777183,33292033,33554167,63926143,67108351,100278271,147214303,150175231,151895047,200555743,294428671,338474791,532610821,536866807,593421001,593492863,664056103,802224127,1073733343,1121862373,1177714687,1186985983,1312175911,1604445943,1604452351,1759814557,2147205121,2147477503],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h70 : PLift (header v70=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b70_0 : PLift (piece v70 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b70_1 : PLift (piece v70 1 1=true) := ⟨by decide +kernel⟩
lemma x70 : Dead s70 := close_halves v70 emptyKnown h70.down b70_0.down b70_1.down
def s71 : Node := ⟨[4583,149503,499423,783421,16777183,2147205121,18843434941],[],46768052394865497500907009549858567116261836228897,166,152578547521⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x71 : PLift (Dead s71) := ⟨endWheel 5016478380096 [175404095743,274842255487,410738229247,919147121407,1254122061823] emptyKnown (by decide +kernel)⟩
def s72 : Node := ⟨[4583,8191,131071,149503,499423,783421,16777183,2147483647,18843434941],[],50216813883393480794273485360889920923227196663206229137119,196,152578547521⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x72 : PLift (Dead s72) := ⟨endWheel 13143623335902 [175404095743,410738229247,523619045503,919147121407,1099503239167,1254122061823,5016478380097,10032956760193] emptyKnown (by decide +kernel)⟩
def s73 : Node := ⟨[127,283,4583,8191,131071,149503,499423,524287,783421],[],1393796663598246185226016746677811187082953,141,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v73 : WindowCase := ⟨s73,152578547520,[16777183,18771967,20751823,33292033,63926143,67108351,150157411,151895047,294428671,300314821,338474791,536866807,600629641,600629647,600702943,1177714687,2147205121,2147483647,2402793571,4261412863,4710858751,4805623807,8182546303,8522760703,9421645621,9421717471,9611247103,9796632583,10831193311,11745531817,14361673771,18843434941,19069991323,37686798133,37686869881,38581341937,57446695087,68718952447,76289273887,76880594431,114893390167,136348565503],[s71,s72]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h73 : PLift (header v73=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b73_0 : PLift (piece v73 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b73_1 : PLift (piece v73 1 1=true) := ⟨by decide +kernel⟩
lemma x73 : Dead s73 := close_halves v73 (addKnown x71.down (addKnown x72.down emptyKnown)) h73.down b73_0.down b73_1.down
def s74 : Node := ⟨[149503,499423,1048447,16777183,33554167,600702943,9421717471,51342344191],[],3291009114667034384235408966295675567910537761184536642804050953,212,76289273887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x74 : PLift (Dead s74) := ⟨endWheel 4290002465489406 [137422045183,1099376361463,1254122061823,1642955014111,3285910028221,5015871098911,5016478380097,8795010891703,10031742197821,10032956760193,152914404902911,420596483612287,600009731803777,1125761394137983,1259610396959041,1682385934450687,2568436930609663] emptyKnown (by decide +kernel)⟩
def s75 : Node := ⟨[149503,499423,16777183,1073733343,2147483647,8588877823,9611247103,18843434941,51342344191],[],59285549689604513762467565818987833253914318152470423018013812050976835461974941,266,76289273887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x75 : PLift (Dead s75) := ⟨endWheel 35184094183422 [1254122061823,1642955014111,3285910028221,5016478380097,10032956760193] emptyKnown (by decide +kernel)⟩
def s76 : Node := ⟨[127,391711,499423,1048447,16777183,33554167,600702943,2147483647,10831193311],[],52656145835178377235630521030019798420245045234362609275647531159,216,76289273887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x76 : PLift (Dead s76) := ⟨endWheel 1386392743806 [137422045183,152578547521,272696870911,407529857023,1099376361463] emptyKnown (by decide +kernel)⟩
def s77 : Node := ⟨[127,499423,1048447,16777183,18771967,338474791,802224127,1073733343],[],1569275433943850868297597384652770449489750283635816974649,191,76289273887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x77 : PLift (Dead s77) := ⟨endWheel 1099376361462 [76289273887,137422045183,152578547773,272696870911,815059713031] emptyKnown (by decide +kernel)⟩
def s78 : Node := ⟨[127,283,4583,8191,131071,149503,391711,499423,524287],[],696899221357013165923645454816646602405923,140,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v78 : WindowCase := ⟨s78,76289273886,[1048447,1048573,2096893,4194271,4600447,16777183,18771967,20751823,33292033,33554167,63926143,67108351,147214303,150157411,151895047,294428671,300314821,338474791,532610821,536866807,593421001,600629641,600629647,600702943,802224127,1073733343,1177714687,2147205121,2147477503,2147483647,2402793571,2603853001,4260888607,4261412863,4710858751,4747365751,4805623807,8182546303,8522758417,8522760703,8588877823,9421645621,9421717471,9611247103,9796632583,10831193311,11745531817,17043546271,18843434941,19069991323,37686798133,37686869881,38581341937,51342344191,68718952447],[s74,s75,s76,s77]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h78 : PLift (header v78=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b78_0 : PLift (piece v78 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b78_1 : PLift (piece v78 1 1=true) := ⟨by decide +kernel⟩
lemma x78 : Dead s78 := close_halves v78 (addKnown x74.down (addKnown x75.down (addKnown x76.down (addKnown x77.down emptyKnown)))) h78.down b78_0.down b78_1.down
def s79 : Node := ⟨[127,579583,6267367,63926143,67108351,600702943,2147483647,9796632583],[],6427752177043719873231740341986777199582481738496977838187121,203,38581341937⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x79 : PLift (Dead s79) := ⟨endRun 3 (by decide +kernel)⟩
def s80 : Node := ⟨[127,4583,8191,131071,149503,499423,579583,783421],[],5444519207938892954085363315592952189419,133,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v80 : WindowCase := ⟨s80,38581341936,[4194271,4636663,6267367,18771967,33292033,33554167,63926143,67108351,150157411,151895047,200555743,300314821,536866807,593492863,600629641,600629647,600702943,1073733343,1186985983,1604445943,2147205121,2147483647,2402793571,4261412863,4805623807,8182546303,8522758417,8522760703,9611247103,9796632583,14361673771,19069991323],[s79]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h80 : PLift (header v80=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b80_0 : PLift (piece v80 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b80_1 : PLift (piece v80 1 1=true) := ⟨by decide +kernel⟩
lemma x80 : Dead s80 := close_halves v80 (addKnown x79.down emptyKnown) h80.down b80_0.down b80_1.down
def s81 : Node := ⟨[391711,2096893,18771967,67108351,151895047,1186985983,8182546303],[],392318858464430972088116490549399194708020756279778486261,189,137422045183⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x81 : PLift (Dead s81) := ⟨endWheel 18012036026040702 [151934205823,2199006445567,19447578345343,52574560452607,637015321577941] emptyKnown (by decide +kernel)⟩
def s82 : Node := ⟨[127,4583,8191,131071,149503,391711,499423,579583],[],2722263078805586904024441200471050552729,132,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v82 : WindowCase := ⟨s82,137422045182,[1048447,2096893,4194271,4636663,18771967,33292033,33554167,63926143,67108351,150157411,151895047,300314821,532610821,536866807,593492863,600629641,600629647,600702943,802224127,1073733343,1186985983,2147205121,2147483647,2402793571,4260888607,4261412863,4805623807,8182546303,8522758417,8522760703,8588877823,9611247103,9796632583,17043546271,19069991323,38581341937,51342344191,68718952447,75373593727,76289273887,76880594431,136348565503],[s81]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h82 : PLift (header v82=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b82_0 : PLift (piece v82 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b82_1 : PLift (piece v82 1 1=true) := ⟨by decide +kernel⟩
lemma x82 : Dead s82 := close_halves v82 (addKnown x81.down emptyKnown) h82.down b82_0.down b82_1.down
def s83 : Node := ⟨[127,283,4583,8191,131071,149503,499423,783421],[],2658461231345133839339935467936094519,122,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v83 : WindowCase := ⟨s83,4261412862,[1048447,2096893,4194271,4600447,6267367,18771967,20751823,33292033,33554167,63926143,67108351,147214303,150157411,151895047,200555743,294428671,300314821,338474791,532610821,536866807,593421001,600629641,600629647,600702943,1073733343,1177714687,1604445943,2147205121,2147483647,2402793571,2603853001,4260888607],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h83 : PLift (header v83=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b83_0 : PLift (piece v83 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b83_1 : PLift (piece v83 1 1=true) := ⟨by decide +kernel⟩
lemma x83 : Dead s83 := close_halves v83 emptyKnown h83.down b83_0.down b83_1.down
def s84 : Node := ⟨[127,283,4583,8191,131071,149503,391711,499423],[],1329232312372828557495504284517156829,121,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x84 : PLift (Dead s84) := ⟨endWheel 20751822 [1048447,2096893,4194271,4600447,18771967] emptyKnown (by decide +kernel)⟩
def s85 : Node := ⟨[127,4583,8191,15607,131071,149503,524287,579583,783421],[],89203011173428695082126683684484088873762077,147,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v85 : WindowCase := ⟨s85,1386390056976,[4194271,4636663,6267367,16777183,18771967,33292033,33554167,67108351,150157411,151895047,200555743,300314821,536866807,593492863,600629641,600629647,600702943,1073733343,1186985983,1604445943,2147205121,2147483647,2402793571,4261412863,4805623807,8522758417,8522760703,9611247103,9796632583,14361673771,19069991323,36335655547,38581341937,57446695087,68718952447,75373593727,76289273887,76880594431,114893390167,136348565503,137437872127,151934205823,152578547521,152578547773,175404095743,272695050493,274842255487,307557503887,410738229247,607732187143,919147121407,1099494588481,1099503239167,1234602941983,1254122061823],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h85 : PLift (header v85=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b85_0 : PLift (piece v85 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b85_1 : PLift (piece v85 1 1=true) := ⟨by decide +kernel⟩
lemma x85 : Dead s85 := close_halves v85 emptyKnown h85.down b85_0.down b85_1.down
def s86 : Node := ⟨[127,4583,8191,15607,131071,149503,391711,524287,579583],[],44601562518435078430773396925449977645263807,146,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x86 : PLift (Dead s86) := ⟨endWheel 300314820 [1048447,1048573,2096893,4194271,4636663,16777183,18771967,33292033,33554167,67108351,150157411,151895047] emptyKnown (by decide +kernel)⟩
def s87 : Node := ⟨[127,283,4583,8191,15607,131071,149503,524287,783421],[],43556232950380395401938724018318337755377,136,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x87 : PLift (Dead s87) := ⟨endWheel 300314820 [1048447,1048573,2096893,4194271,4600447,6267367,16777183,18771967,20751823,33292033,33554167,67108351,147214303,150157411,151895047,200555743,294428671] emptyKnown (by decide +kernel)⟩
def s88 : Node := ⟨[127,283,4583,8191,15607,131071,149503,391711,524287],[],21778144273929924093544619717801149574107,135,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x88 : PLift (Dead s88) := ⟨endWheel 16777182 [1048447,1048573,2096893,4194271,4600447] emptyKnown (by decide +kernel)⟩
def s89 : Node := ⟨[127,4583,8191,15607,131071,149503,579583,783421],[],170141565923680532002751706001644307171,128,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x89 : PLift (Dead s89) := ⟨endWheel 67108350 [1048447,2096893,4194271,4636663,6267367,18771967,33292033,33554167] emptyKnown (by decide +kernel)⟩
def s90 : Node := ⟨[149503,1048447,4194271,63926143,1186985983,2147477503,4261412863,28723457407],[],3369993333532848850004374986759877262002473150764131803501778111649,222,101882659327⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x90 : PLift (Dead s90) := ⟨endWheel 5015871098910 [137422045183,137437872127,151934205823,1099376361463,1254122061823] emptyKnown (by decide +kernel)⟩
def s91 : Node := ⟨[149503,1048447,1048573,4194271,63926143,1186985983,2147483647,4261412863,28723457407],[],3533694129702545223581960670225420271262707019959251125945797486204690973,242,101882659327⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x91 : PLift (Dead s91) := ⟨endWheel 2198746432260 [137422045183,137437872127,151934205823,1099376361463,1254122061823] emptyKnown (by decide +kernel)⟩
def s92 : Node := ⟨[127,149503,1048573,4194271,1186985983,2147483647,8182546303,8588877823,28723457407],[],110427941552765362343785150246896688141239012730534029164463222620362013,237,101882659327⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x92 : PLift (Dead s92) := ⟨endWheel 19447578345342 [137437872127,151934205823,272729643007,1254122061823,8796067856383] emptyKnown (by decide +kernel)⟩
def s93 : Node := ⟨[4583,149503,1048447,1048573,536866807,593492863,4261412863,8182546303,51342474751],[],110427941551495320716301391498472301550461761130809914090540711113073117,237,101882659327⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x93 : PLift (Dead s93) := ⟨endWheel 1642959192030 [137422045183,175404095743,307522086463,1099376361463,1254122061823] emptyKnown (by decide +kernel)⟩
def s94 : Node := ⟨[127,4583,8191,12241,131071,149503,499423,524287,579583],[],44601587075642995413507304199119216215061513,146,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v94 : WindowCase := ⟨s94,101882659326,[1048447,1048573,1566847,2096893,3109213,4194271,4636663,16777183,18771967,33292033,33554167,63926143,67108351,100278271,150157411,151895047,224402011,300314821,532610821,536866807,593492863,600629641,600629647,600702943,1073733343,1186985983,1604452351,2147205121,2147477503,2147483647,2402793571,3208880221,4260888607,4261412863,4805623807,6417760441,6417809407,8182546303,8522758417,8522760703,8588877823,9611247103,9796632583,14361728767,17043546271,19069991323,25470664831,28723439203,28723457407,38581341937,51342474751,68718952447,75373593727,76289273887,76880594431],[s90,s91,s92,s93]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h94 : PLift (header v94=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b94_0 : PLift (piece v94 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b94_1 : PLift (piece v94 1 1=true) := ⟨by decide +kernel⟩
lemma x94 : Dead s94 := close_halves v94 (addKnown x90.down (addKnown x91.down (addKnown x92.down (addKnown x93.down emptyKnown)))) h94.down b94_0.down b94_1.down
def s95 : Node := ⟨[127,283,4583,8191,12241,131071,149503,499423,524287],[],21778156264774791017028738055379019379213,135,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x95 : PLift (Dead s95) := ⟨endWheel 18771966 [1048447,1048573,1566847,2096893,3109213,4194271,4600447,16777183] emptyKnown (by decide +kernel)⟩
def s96 : Node := ⟨[127,4583,8191,12241,131071,149503,499423,579583],[],85070938389933367437123758931881233399,127,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x96 : PLift (Dead s96) := ⟨endWheel 4636662 [1048447,1566847,2096893,3109213,4194271] emptyKnown (by decide +kernel)⟩
def s97 : Node := ⟨[127,4583,8191,12241,15607,131071,149503,524287,579583],[],1393802386933641881568547096620807626938417,141,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x97 : PLift (Dead s97) := ⟨endWheel 4194270 [1048447,1048573,1566847,2096893,3109213] emptyKnown (by decide +kernel)⟩
def s98 : Node := ⟨[127,283,4583,8191,12241,15607,131071,149503,524287],[],680568745981543027459222972971409717717,130,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x98 : PLift (Dead s98) := ⟨endWheel 4194270 [1048447,1048573,1566847,2096893,3109213] emptyKnown (by decide +kernel)⟩
def s99 : Node := ⟨[127,283,4583,8191,12241,15607,131071,149503],[],1298084343082210749950357290894891,111,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x99 : PLift (Dead s99) := ⟨endWheel 1048446 [391711,499423,524287,579583,783421] (addKnown x73 (addKnown x78 (addKnown x80 (addKnown x82 (addKnown x83 (addKnown x84.down (addKnown x85 (addKnown x86.down (addKnown x87.down (addKnown x88.down (addKnown x89.down (addKnown x94 (addKnown x95.down (addKnown x96.down (addKnown x97.down (addKnown x98.down emptyKnown)))))))))))))))) (by decide +kernel)⟩
def s100 : Node := ⟨[579583,536866807,2147477503,2147483647,4666617343,407529857023,549686607871,615117750271],[],237142198758029919558060292534190580941596273960573845707352743658236219493964553,268,52574560452607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x100 : PLift (Dead s100) := ⟨endRun 2 (by decide +kernel)⟩
def s101 : Node := ⟨[127,131071,262111,293311,391711,579583,1048573,9114487],[],713623859137887937825112719867353104657754587,150,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v101 : WindowCase := ⟨s101,52574560452606,[67108351,150175231,291663583,536866807,802224127,1186985983,2147477503,2147483647,4261412863,4666617343,8522760703,37332938623,37332938743,51342344191,68718952447,151934205823,272729643007,307558873087,407529857023,549686607871,607732187143,615040316167,615117750271,815059713031,1099500093463,1099503239167,1185320805121,1230226114591,1359984554503,1642955014111,1816232292103,2199006445567,2460452229181,3260238856183,3285910028221,4861880680471,8796067856383,9557232318463,9647822077951,9723761360941,9764919784573,9764994220543,9840645058687,9841808916727,13040855930173,19295644155901,19447578345343,19683617833471,21759752872063,29182858860733,34909127967481,34909394288767,38895045443767,39362580234751,39367235404801],[s100]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h101 : PLift (header v101=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b101_0 : PLift (piece v101 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b101_1 : PLift (piece v101 1 1=true) := ⟨by decide +kernel⟩
lemma x101 : Dead s101 := close_halves v101 (addKnown x100.down emptyKnown) h101.down b101_0.down b101_1.down
def s102 : Node := ⟨[73,127,15607,131071,262111,293311,391711,579583,1048573],[],89202992179180928595483980391303858683514611,147,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x102 : PLift (Dead s102) := ⟨endWheel 303792126 [33292033,36457951,38273023,67108351,150175231] emptyKnown (by decide +kernel)⟩
def s103 : Node := ⟨[262111,293311,783421,1048573,4194271,4600447,9114487],[],2854495416953355989059557380647219726998804719,152,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x103 : PLift (Dead s103) := ⟨endWheel 8796067856382 [147214303,150175231,291663583,2147477503,2147483647,4666617343,37332938623,37332938743,137437872127,307558873087,410686523461,410738229247,549686607871,615040316167,615117750271,2411655527233,7353151901791] emptyKnown (by decide +kernel)⟩
def s104 : Node := ⟨[73,15607,262111,293311,783421,1048573,4194271,4600447],[],356811966266948975323727312234091129252445607,149,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x104 : PLift (Dead s104) := ⟨endWheel 612366630 [33554167,36457951,38273023,147214303,150175231] emptyKnown (by decide +kernel)⟩
def s105 : Node := ⟨[127,283,262111,293311,1048573,4194271,6267367,9114487],[],178405973873864280159147889104334934000450639,148,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x105 : PLift (Dead s105) := ⟨endWheel 664056102 [33554167,150175231,200555743,291663583,294428671] emptyKnown (by decide +kernel)⟩
def s106 : Node := ⟨[127,15607,262111,293311,1048573,4194271,6267367,21154813],[],22835963922905788463929110463811937933843208169,155,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x106 : PLift (Dead s106) := ⟨endWheel 272729643006 [33554167,150175231,200555743,1073733343,1604445943,2147477503,2147483647,2707816063,4261412863,8522758417,130904524063,137437872127] emptyKnown (by decide +kernel)⟩
def s107 : Node := ⟨[127,15607,262111,293311,1048573,4194271,6267367,10577407],[],11417982501187372690975005098069060642842774691,154,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x107 : PLift (Dead s107) := ⟨endWheel 2147477502 [33554167,150175231,200555743,1073733343,1604445943] emptyKnown (by decide +kernel)⟩
def s108 : Node := ⟨[73,127,283,15607,262111,293311,1048573,4194271,6267367],[],22300749180969393767570126621865710927119367,145,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x108 : PLift (Dead s108) := ⟨endWheel 200555742 [33554167,36457951,38273023,150175231,169238527] emptyKnown (by decide +kernel)⟩
def s109 : Node := ⟨[131071,293311,499423,524221,1048573,3109213,21154813],[],178405967399180342237400485320237986071871407,148,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x109 : PLift (Dead s109) := ⟨endWheel 68718952446 [63926143,67108351,150175231,536866807,2147477503,2147483647,2707816063,8182546303] emptyKnown (by decide +kernel)⟩
def s110 : Node := ⟨[499423,1048573,38273023,147214303,1604452351,137437872127,274842779647,307558873087],[],14134776518228041472557169433325412069849349791973731541635712932783192771,244,627065224921⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x110 : PLift (Dead s110) := ⟨endWheel 1072499657480190 [20066086682623,160528693460983,210298778550271,321057386921983,588177670777351] emptyKnown (by decide +kernel)⟩
def s111 : Node := ⟨[73,12241,293311,499423,524221,1048573,4194271,4600447],[],356811937526491565266507170832912469631226913,149,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v111 : WindowCase := ⟨s111,627065224920,[33554167,38273023,63926143,100278271,147214303,150175231,612366631,671665261,1073733343,1604452351,2147477503,2147483647,4898908381,6417809407,8182546303,9333216877,21493288237,21493288351,42986576473,51342474751,58562510263,87702334903,137437872127,149331470047,156765068191,274842779647,307558873087,313532612461,357622112503,357623126911,392252512423,615117750271],[s110]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h111 : PLift (header v111=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b111_0 : PLift (piece v111 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b111_1 : PLift (piece v111 1 1=true) := ⟨by decide +kernel⟩
lemma x111 : Dead s111 := close_halves v111 (addKnown x110.down emptyKnown) h111.down b111_0.down b111_1.down
def s112 : Node := ⟨[127,12241,293311,499423,524221,1048573,4194271,21154813],[],2854495715893247057281525165404261528216213173,152,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x112 : PLift (Dead s112) := ⟨endWheel 1604452350 [33554167,63926143,100278271,150175231,1073733343] emptyKnown (by decide +kernel)⟩
def s113 : Node := ⟨[73,127,262111,579583,1566847,63926143,150175231,536866807,2147477503,2147483647],[],13479973333576801455244603818814667315661358707839531262034591693007,224,346599907033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x113 : PLift (Dead s113) := ⟨endWheel 951991568760822 [9647822077951,9764994220543,19295644155901,19909320900607,29059772313631,34909394288767,59967972835327,70368206127103,70368542818303,77790313447423,118998946095103,178211144524927,239871891341311,562879086460927,617382883953631,637098268522783,929912714036191] emptyKnown (by decide +kernel)⟩
def s114 : Node := ⟨[73,127,131071,262111,293311,499423,579583,1048573,1566847],[],11417981998336213661715513106945022190510491483,154,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v114 : WindowCase := ⟨s114,346599907032,[33292033,38273023,63926143,67108351,150175231,303792127,536866807,612366631,1186985983,2147477503,2147483647,2449165183,4261412863,4860062161,8182546303,8522760703,9333216877,9720124321,21662494207,25470664831,29052477073,68718952447,87017160991,87702334903,101882659327,149331470047,151934205823,173299953517,234249893887,272729643007,307558873087,313532612461],[s113]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h114 : PLift (header v114=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b114_0 : PLift (piece v114 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b114_1 : PLift (piece v114 1 1=true) := ⟨by decide +kernel⟩
lemma x114 : Dead s114 := close_halves v114 (addKnown x113.down emptyKnown) h114.down b114_0.down b114_1.down
def s115 : Node := ⟨[73,262111,293311,499423,579583,1048573,3109213,4194271],[],5708991445491520864770700080481892404580958191,153,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x115 : PLift (Dead s115) := ⟨endWheel 1073733342 [33554167,38273023,63926143,150175231,612366631] emptyKnown (by decide +kernel)⟩
def s116 : Node := ⟨[127,131071,293311,524221,579583,1048573,1566847,9114487],[],5708990913548277118288325393916837429189607889,153,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v116 : WindowCase := ⟨s116,4861880680470,[67108351,150175231,291663583,536866807,1186985983,2130434143,2147477503,2147483647,4261412863,4666617343,8522760703,25470664831,37332938623,37332938743,68718952447,101882659327,151934205823,272729643007,274842779647,307558873087,410736406273,607732187143,615117750271,1099500093463,1099503239167,1185320805121,1230226114591,1359984554503,2199006445567,2430636638743,2460452229181,3260245098367],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h116 : PLift (header v116=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b116_0 : PLift (piece v116 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b116_1 : PLift (piece v116 1 1=true) := ⟨by decide +kernel⟩
lemma x116 : Dead s116 := close_halves v116 emptyKnown h116.down b116_0.down b116_1.down
def s117 : Node := ⟨[73,127,15607,131071,293311,524221,579583,1048573,1566847],[],713623942489094685407329045822193390400078617,150,33292033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x117 : PLift (Dead s117) := ⟨endWheel 303792126 [33292033,36457951,38273023,67108351,150175231] emptyKnown (by decide +kernel)⟩
def s118 : Node := ⟨[73,127,283,12241,15607,131071,262111,293311],[],1298083647687817296981585494606117,111,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x118 : PLift (Dead s118) := ⟨endWheel 33292032 [391711,499423,524221,524287,579583,783421,1048573,1566847,3109213,4194271,4600447,4636663,6267367,9114487,10577407,16777183,21154813] (addKnown x101 (addKnown x102.down (addKnown x103.down (addKnown x104.down (addKnown x105.down (addKnown x106.down (addKnown x107.down (addKnown x108.down (addKnown x109.down (addKnown x111 (addKnown x112.down (addKnown x114 (addKnown x115.down (addKnown x116 (addKnown x117.down emptyKnown))))))))))))))) (by decide +kernel)⟩
def s119 : Node := ⟨[127,391711,524221,524287,4636663,18771967,33554167,38273023,63926143],[],25108406987132956820564346520872060227336609972823038046509,195,536866807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x119 : PLift (Dead s119) := ⟨endWheel 815059713030 [593492863,600702943,802224127,1073733343,2130434143,2147483647,4261412863,8182546303,8522758417,9611247103,51342344191,75373593727,76289273887,152578547521,152578547773,274842779647,407529857023] emptyKnown (by decide +kernel)⟩
def s120 : Node := ⟨[73,127,4583,131071,391711,499423,524221,524287,579583],[],44601516299514688713277404663740248464501283,146,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x120 : PLift (Dead s120) := ⟨endWheel 536866806 [4194271,4636663,16777183,18771967,33292033,33554167,38273023,63926143,67108351,169955971,303792127,339911941] (addKnown x119.down emptyKnown) (by decide +kernel)⟩
def s121 : Node := ⟨[783421,169238527,2130434143,2147477503,8182546303,9611247103,68718952447],[],842498333350593341238905708272380370862351997121326833409138442973,220,174034913791⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x121 : PLift (Dead s121) := ⟨endWheel 3364767573991422 [410738229247,13143623335903,22182432210943,26287246671871,70368542818303] emptyKnown (by decide +kernel)⟩
def s122 : Node := ⟨[783421,1048573,169238527,2130434143,2147483647,8182546303,9611247103,68718952447],[],883423532391432940342870037416426182383677752727870298835504772873346921,240,174034913791⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x122 : PLift (Dead s122) := ⟨endRun 3 (by decide +kernel)⟩
def s123 : Node := ⟨[131071,524221,783421,18771967,63926143,169238527,2147477503,2147483647,4261412863],[],55213970775009491043194183226449559487413423723626107218880113985832567,236,174034913791⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x123 : PLift (Dead s123) := ⟨endWheel 26287246671870 [274842779647,410738229247,1099503239167,13143623335903,22182432210943] emptyKnown (by decide +kernel)⟩
def s124 : Node := ⟨[524221,783421,18771967,169238527,2147477503,2147483647,8182546303,8522760703],[],107839786669414125612054194205714410608467670879736748915601071363977,227,174034913791⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x124 : PLift (Dead s124) := ⟨endRun 3 (by decide +kernel)⟩
def s125 : Node := ⟨[127,524221,783421,169238527,2147477503,2147483647,8182546303,9611247103,68718952447],[],56539106073262331969638358830595827273529646537435291544595870818651298039,246,174034913791⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x125 : PLift (Dead s125) := ⟨endWheel 70368542818302 [274842779647,410738229247,687785373727,9765027056647,13143623335903,22182432210943,26287246671871,33253868175391,34909394288767,44018263918591,52567774725247,70359751589887] emptyKnown (by decide +kernel)⟩
def s126 : Node := ⟨[73,127,283,4583,131071,499423,524221,783421,1048573],[],87112292552397643909919258585031262343527,137,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v126 : WindowCase := ⟨s126,174034913790,[18771967,20751823,33292033,38273023,63926143,67108351,169238527,169955971,294428671,303792127,338477053,339911941,536866807,600702943,612366631,1177714687,2130434143,2147477503,2147483647,2402793571,4261412863,4710858751,4805623807,6059532607,7320285823,8182546303,8522760703,9333216877,9421645621,9421717471,9611247103,11745531817,12119064631,14361673771,18843434941,21659763277,21662366311,21662531017,24238130431,24708824941,37682053921,37686869881,43325063167,57446695087,58104768727,68718952447,76289273887,85973172223,96952521727,114893390167,117124573183,149331470047,152578547521,152578547773,153760309951],[s121,s122,s123,s124,s125]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h126 : PLift (header v126=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b126_0 : PLift (piece v126 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b126_1 : PLift (piece v126 1 1=true) := ⟨by decide +kernel⟩
lemma x126 : Dead s126 := close_halves v126 (addKnown x121.down (addKnown x122.down (addKnown x123.down (addKnown x124.down (addKnown x125.down emptyKnown))))) h126.down b126_0.down b126_1.down
def s127 : Node := ⟨[73,127,283,4583,131071,499423,524221,524287,783421],[],43556187814695689792317595747525718705613,136,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x127 : PLift (Dead s127) := ⟨endWheel 18771966 [4194271,4600447,6267367,10577407,16777183] emptyKnown (by decide +kernel)⟩
def s128 : Node := ⟨[73,127,283,4583,131071,391711,499423,524221,1048573],[],43556201873567639230501075028115382155757,136,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x128 : PLift (Dead s128) := ⟨endWheel 21154812 [4194271,4600447,10577407,18771967,20751823] emptyKnown (by decide +kernel)⟩
def s129 : Node := ⟨[73,127,4583,131071,499423,524221,579583,783421],[],170141389612380066729836707502212940599,128,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x129 : PLift (Dead s129) := ⟨endWheel 33554166 [4194271,4636663,6267367,18771967,33292033] emptyKnown (by decide +kernel)⟩
def s130 : Node := ⟨[4583,262111,783421,1048573,4194271,63926143,303792127,1186985983],[],24519928654275299539349684603848161561409785505229964769,185,76289273887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x130 : PLift (Dead s130) := ⟨endWheel 157450857742326 [137437872127,151934205823,307521206527,307557503887,410686523461,410738229247,549686607871,919147121407,8796067856383,13143623335903,19447578345343,19681357217791,26283937501567,26287246671871,75001219422463,105148159394911,105148685853823] emptyKnown (by decide +kernel)⟩
def s131 : Node := ⟨[131071,262111,4636663,38273023,63926143,2147477503,4261412863,14361673771],[],13164036458588711743551553865761138672092806874059680173407797661,214,76289273887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x131 : PLift (Dead s131) := ⟨endRun 2 (by decide +kernel)⟩
def s132 : Node := ⟨[131071,262111,1048573,4636663,38273023,63926143,2147483647,4261412863,14361673771],[],13803492693601135395205427336651533581402490990567774954858797204185897,234,76289273887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x132 : PLift (Dead s132) := ⟨endWheel 321057386921982 [1099500093463,1099503239167,8796067856383,20066086682623,160528693460983] emptyKnown (by decide +kernel)⟩
def s133 : Node := ⟨[127,262111,6267367,38273023,600702943,1186985983,2147477503,2147483647,8182546303,68718952447],[],3794275180283606024940582896409526487444554418549052963105043379763357286400639321,272,76289273887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x133 : PLift (Dead s133) := ⟨endWheel 19447578345342 [151934205823,152578547521,549686607871,2488665047551,9954660190207] emptyKnown (by decide +kernel)⟩
def s134 : Node := ⟨[73,127,4583,131071,262111,499423,579583,783421,1048573],[],89203003827659421955475762945384718063631657,147,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v134 : WindowCase := ⟨s134,76289273886,[4194271,4636663,6267367,18771967,33292033,33554167,38273023,63926143,67108351,169955971,200555743,303792127,339911941,536866807,593492863,600702943,612366631,1073733343,1186985983,1604445943,2147477503,2147483647,2402793571,2449165183,4261412863,4805623807,4860062161,4898908381,7320285823,8182546303,8522758417,8522760703,9333216877,9611247103,9720124321,14361673771,21662494207,57446695087,58104768727,58562277247,68718952447,75373593727],[s130,s131,s132,s133]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h134 : PLift (header v134=true) := ⟨by decide +kernel⟩
private def trees134 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf)) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass134 : PLift (trees134.Evidence v134 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x134 : Dead s134 := OMA.SixtyOneDivision.end_tree v134 (addKnown x130.down (addKnown x131.down (addKnown x132.down (addKnown x133.down emptyKnown)))) h134.down trees134 pass134.down
def s135 : Node := ⟨[73,127,4583,131071,262111,499423,524287,579583,783421],[],44601544449258254178555542940116632489514083,146,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x135 : PLift (Dead s135) := ⟨endWheel 33292032 [4194271,4636663,6267367,16777183,18771967] emptyKnown (by decide +kernel)⟩
def s136 : Node := ⟨[73,127,283,4583,131071,262111,499423,783421,1048573],[],43556229363572803918333769129777573206957,136,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x136 : PLift (Dead s136) := ⟨endWheel 20751822 [4194271,4600447,6267367,10577407,18771967] emptyKnown (by decide +kernel)⟩
def s137 : Node := ⟨[127,4583,524221,579583,783421,1048573,4194271,9114487],[],1427247699552542799771585000940653049012731931,151,291663583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v137 : WindowCase := ⟨s137,2673388410942,[291663583,1186985983,2130434143,2147477503,2147483647,4261412863,4666617343,4805623807,14361673771,37332938623,37332938743,57446695087,114893390167,137437872127,151934205823,153760309951,272729643007,274842779647,307557503887,410738229247,919147121407,1185320805121,2430636638743,2441256894463],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h137 : PLift (header v137=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b137_0 : PLift (piece v137 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b137_1 : PLift (piece v137 1 1=true) := ⟨by decide +kernel⟩
lemma x137 : Dead s137 := close_halves v137 emptyKnown h137.down b137_0.down b137_1.down
def s138 : Node := ⟨[127,524221,579583,783421,1048573,18771967,33554167,36457951],[],187072210328544172300946149664614966614866864274899,168,291663583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v138 : WindowCase := ⟨s138,2389308274686,[600702943,1073733343,1166654431,1186985983,2130434143,2147477503,2147483647,4261412863,4666617727,8522758417,9260319553,9333235447,9333235453,9611247103,76289273887,151934205823,152578547521,152578547773,272729643007,274842779647,298663534591,410738229247,1185320902783,1194654137983],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h138 : PLift (header v138=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b138_0 : PLift (piece v138 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b138_1 : PLift (piece v138 1 1=true) := ⟨by decide +kernel⟩
lemma x138 : Dead s138 := close_halves v138 emptyKnown h138.down b138_0.down b138_1.down
def s139 : Node := ⟨[127,15607,524221,579583,783421,1048573,18771967,33554167,38273023],[],3064991098009792475810999336940494567269736546067366389,182,291663583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x139 : PLift (Dead s139) := ⟨endWheel 9611247102 [600702943,1073733343,1186985983,2130434143,2147477503,2147483647,4261412863,8522758417] emptyKnown (by decide +kernel)⟩
def s140 : Node := ⟨[127,4583,524221,783421,1048573,4636663,9114487,67108351],[],182687706976244112489983991193198283920217857171,158,291663583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x140 : PLift (Dead s140) := ⟨endWheel 2147483646 [291663583,536866807,593492863,2130434143,2147477503] emptyKnown (by decide +kernel)⟩
def s141 : Node := ⟨[524221,579583,1048573,6267367,9114487,18771967,33292033],[],2923003275692803005777102247910822431744959357737,162,291663583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x141 : PLift (Dead s141) := ⟨endWheel 4861880680470 [4666617343,9611247103,37332938743,274842779647,2430636638743] emptyKnown (by decide +kernel)⟩
def s142 : Node := ⟨[127,524221,579583,1048573,9114487,18771967,67108351,200555743],[],23945243077514774736520819563781986224206305377029937,175,291663583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x142 : PLift (Dead s142) := ⟨endWheel 4261412862 [291663583,536866807,600702943,1186985983,1604445943,2130434143,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s143 : Node := ⟨[127,524221,579583,1048573,6267367,9114487,18771967,67108351],[],748288849903413342773755819832103315316406568880553,170,291663583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x143 : PLift (Dead s143) := ⟨endWheel 2147477502 [291663583,536866807,600702943,1186985983,2130434143] emptyKnown (by decide +kernel)⟩
def s144 : Node := ⟨[73,127,4583,15607,131071,524221,579583,783421,1048573],[],5575188267299777009307174005671484352556243,143,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x144 : PLift (Dead s144) := ⟨endWheel 291663582 [4194271,4636663,6267367,9114487,18771967,33292033,33554167,36457951,38273023,67108351,169955971,200555743] (addKnown x137 (addKnown x138 (addKnown x139.down (addKnown x140.down (addKnown x141.down (addKnown x142.down (addKnown x143.down emptyKnown))))))) (by decide +kernel)⟩
def s145 : Node := ⟨[73,127,4583,15607,131071,524221,524287,579583,783421],[],2787596792114424259330185249774203147276017,142,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x145 : PLift (Dead s145) := ⟨endWheel 18771966 [4194271,4636663,6267367,9114487,16777183] emptyKnown (by decide +kernel)⟩
def s146 : Node := ⟨[73,127,283,4583,15607,131071,524221,783421,1048573],[],2722264593070943926295164357141306890943,132,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x146 : PLift (Dead s146) := ⟨endWheel 18771966 [4194271,4600447,6267367,9114487,10577407] emptyKnown (by decide +kernel)⟩
def s147 : Node := ⟨[73,127,4583,12241,131071,499423,524221,579583,1048573],[],2787599226707991993612166525571159285014567,142,3109213⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x147 : PLift (Dead s147) := ⟨endWheel 33554166 [3109213,4194271,4636663,18771967,33292033] emptyKnown (by decide +kernel)⟩
def s148 : Node := ⟨[73,127,283,4583,12241,15607,131071,262111],[],20282626145467666306639049751901,105,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x148 : PLift (Dead s148) := ⟨endWheel 3109212 [391711,499423,524221,524287,579583,783421,1048573,1566847] (addKnown x120.down (addKnown x126 (addKnown x127.down (addKnown x128.down (addKnown x129.down (addKnown x134 (addKnown x135.down (addKnown x136.down (addKnown x144.down (addKnown x145.down (addKnown x146.down (addKnown x147.down emptyKnown)))))))))))) (by decide +kernel)⟩
def s149 : Node := ⟨[127,524287,2096893,150175231,200555743,8182546303,21662494207,68718952447],[],13164036458599236058756425905799153577447990940559753210003687779,214,156765068191⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x149 : PLift (Dead s149) := ⟨endRun 3 (by decide +kernel)⟩
def s150 : Node := ⟨[73,127,8191,131071,293311,499423,524287,579583,783421],[],89203125099419919944223688610687123863256891,147,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v150 : WindowCase := ⟨s150,156765068190,[1048447,1048573,2096893,4194271,4636663,6267367,16777183,33292033,33554167,38273023,63926143,67108351,150175231,200555743,303792127,532610821,536866807,593492863,612366631,1073733343,1186985983,1224734431,1604445943,2147205121,2147477503,2147483647,4260888607,4261412863,4898342047,4898908381,4898937727,7320285823,8182546303,8522758417,8522760703,8588877823,9333216877,17043546271,21662494207,38880645631,39186755071,58104768727,58562277247,68718952447,75373593727,86649957997,87017160991,87702334903,117124553911,117124573183,136348565503,137422045183,137437872127,149331470047,151934205823],[s149]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h150 : PLift (header v150=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b150_0 : PLift (piece v150 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b150_1 : PLift (piece v150 1 1=true) := ⟨by decide +kernel⟩
lemma x150 : Dead s150 := close_halves v150 (addKnown x149.down emptyKnown) h150.down b150_0.down b150_1.down
def s151 : Node := ⟨[127,2096893,63926143,150175231,593492863,802224127,2147477503,156765068191],[],105312291668607281854573456268308327982691903212070467972763182243,217,1244322728773⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x151 : PLift (Dead s151) := ⟨endRun 2 (by decide +kernel)⟩
def s152 : Node := ⟨[127,1048573,2096893,63926143,150175231,593492863,802224127,2147483647,156765068191],[],110427941548701696297934121859386676272612983210458029943490651059890711,237,1244322728773⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x152 : PLift (Dead s152) := ⟨endWheel 139620731322366 [8796067856383,9764994220543,34905182830591,69810365661181,80263714913791] emptyKnown (by decide +kernel)⟩
def s153 : Node := ⟨[73,127,293311,391711,499423,1048573,2096893,4194271,4636663],[],5846006875019940215585336106485621044038602037497,163,16777183⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v153 : WindowCase := ⟨s153,1244322728772,[33554167,38273023,63926143,150175231,303792127,532610821,593492863,612366631,802224127,1073733343,2147477503,2147483647,4261412863,4898342047,4898908381,8182546303,8522758417,9333216877,17043546271,51342344191,58562361343,75373593727,86649957997,87017160991,87702334903,117124722541,137437872127,149331470047,156765068191,173299915993,272729643007,307558873087,313532612461,357622112503,357623126911,407529857023,464838743167,592659281023,615117750271,627065224921,701618683903,815059713031],[s151,s152]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h153 : PLift (header v153=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b153_0 : PLift (piece v153 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b153_1 : PLift (piece v153 1 1=true) := ⟨by decide +kernel⟩
lemma x153 : Dead s153 := close_halves v153 (addKnown x151.down (addKnown x152.down emptyKnown)) h153.down b153_0.down b153_1.down
def s154 : Node := ⟨[73,127,8191,131071,293311,391711,499423,524287,579583],[],44601619481503401442228131859346205904105481,146,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x154 : PLift (Dead s154) := ⟨endWheel 16777182 [1048447,1048573,2096893,4194271,4636663] (addKnown x153 emptyKnown) (by decide +kernel)⟩
def s155 : Node := ⟨[73,127,283,8191,131071,293311,499423,524287,783421],[],43556288578401777388597153258160532750791,136,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x155 : PLift (Dead s155) := ⟨endWheel 21154812 [1048447,1048573,2096893,4194271,4600447,6267367,10577407,16777183] emptyKnown (by decide +kernel)⟩
def s156 : Node := ⟨[73,127,283,8191,131071,293311,391711,499423,524287],[],21778172087976118361219292691805964410381,135,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x156 : PLift (Dead s156) := ⟨endWheel 10577406 [1048447,1048573,2096893,4194271,4600447] emptyKnown (by decide +kernel)⟩
def s157 : Node := ⟨[73,127,8191,15607,131071,293311,524287,579583,783421],[],2787603240993399764467193357428460327485619,142,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x157 : PLift (Dead s157) := ⟨endWheel 33292032 [1048447,1048573,2096893,4194271,4636663,6267367,9114487,16777183] emptyKnown (by decide +kernel)⟩
def s158 : Node := ⟨[73,127,8191,15607,131071,293311,391711,524287,579583],[],1393803399618807276214460395153639771386929,141,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x158 : PLift (Dead s158) := ⟨endWheel 9114486 [1048447,1048573,2096893,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s159 : Node := ⟨[73,127,283,8191,15607,131071,293311,524287,783421],[],1361136743488218483537674017616552370719,131,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x159 : PLift (Dead s159) := ⟨endWheel 6267366 [1048447,1048573,2096893,4194271,4600447] emptyKnown (by decide +kernel)⟩
def s160 : Node := ⟨[73,127,8191,12241,131071,293311,499423,524287,579583],[],1393804167034071386951897092729734182783111,141,1048447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x160 : PLift (Dead s160) := ⟨endWheel 4194270 [1048447,1048573,1566847,2096893,3109213] emptyKnown (by decide +kernel)⟩
def s161 : Node := ⟨[73,127,283,8191,12241,15607,131071,293311],[],40565268753356064719054777503877,106,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x161 : PLift (Dead s161) := ⟨endWheel 1048446 [391711,499423,524287,579583,783421] (addKnown x150 (addKnown x154.down (addKnown x155.down (addKnown x156.down (addKnown x157.down (addKnown x158.down (addKnown x159.down (addKnown x160.down emptyKnown)))))))) (by decide +kernel)⟩
def s162 : Node := ⟨[73,127,283,4583,8191,12241,15607,131071],[],633834485227730445184217589181,100,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x162 : PLift (Dead s162) := ⟨endWheel 2096892 [391711,499423,524287,579583,783421,1048447,1048573,1566847] emptyKnown (by decide +kernel)⟩
def s163 : Node := ⟨[127,283,12241,15607,149503,262111,293311],[],20282576073249408936956784396797,105,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v163 : WindowCase := ⟨s163,10831193310,[391711,499423,524221,524287,579583,783421,1048573,1566847,3109213,4600447,4636663,6267367,16777183,63926143,100278271,147214303,150175231,151895047,200555743,294428671,338474791,593492863,664056103,802224127,1121862373,1177714687,1186985983,1312175911,1604445943,1604452351,1759814557,2130434143,2147477503,2147483647,2261391871,2603853001,4261412863,4710858751,6417809407,8182546303,9421717471,10497405031],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h163 : PLift (header v163=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b163_0 : PLift (piece v163 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b163_1 : PLift (piece v163 1 1=true) := ⟨by decide +kernel⟩
lemma x163 : Dead s163 := close_halves v163 emptyKnown h163.down b163_0.down b163_1.down
def s164 : Node := ⟨[127,283,4583,12241,15607,149503,262111],[],316916331619687093760796365941,99,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v164 : WindowCase := ⟨s164,1759814556,[391711,499423,524221,524287,579583,783421,1048573,1566847,3109213,4600447,4636663,6267367,16777183,18771967,20751823,63926143,100278271,147214303,151895047,200555743,224402011,294428671,338474791,593492863,600702943,802224127,1121862373,1177714687,1186985983,1312175911,1604445943,1604452351],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h164 : PLift (header v164=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b164_0 : PLift (piece v164 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b164_1 : PLift (piece v164 1 1=true) := ⟨by decide +kernel⟩
lemma x164 : Dead s164 := close_halves v164 emptyKnown h164.down b164_0.down b164_1.down
def s165 : Node := ⟨[127,283,8191,12241,15607,149503,293311],[],633832920464940077305466084957,100,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v165 : WindowCase := ⟨s165,6417809406,[391711,499423,524287,579583,783421,1048447,1048573,1566847,2096893,3109213,4600447,4636663,6267367,16777183,63926143,100278271,147214303,150175231,151895047,200555743,294428671,338474791,532610821,593421001,593492863,664056103,802224127,1121862373,1177714687,1186985983,1312175911,1604445943,1604452351,1759814557,2147477503,2147483647,2261391871,2603853001,4260888607,4261412863,4710858751,4747365751],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h165 : PLift (header v165=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b165_0 : PLift (piece v165 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b165_1 : PLift (piece v165 1 1=true) := ⟨by decide +kernel⟩
lemma x165 : Dead s165 := close_halves v165 emptyKnown h165.down b165_0.down b165_1.down
def s166 : Node := ⟨[127,283,4583,8191,12241,15607,149503],[],9903673147242416323598334421,94,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x166 : PLift (Dead s166) := ⟨endWheel 1048446 [391711,499423,524287,579583,783421] emptyKnown (by decide +kernel)⟩
def s167 : Node := ⟨[73,127,283,12241,15607,262111,293311],[],9903667841763756261732843227,94,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x167 : PLift (Dead s167) := ⟨endWheel 3109212 [391711,499423,524221,524287,579583,783421,1048573,1566847] emptyKnown (by decide +kernel)⟩
def s168 : Node := ⟨[73,127,283,4583,12241,15607,262111],[],154745337606851754443309731,88,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x168 : PLift (Dead s168) := ⟨endWheel 783420 [391711,499423,524221,524287,579583] emptyKnown (by decide +kernel)⟩
def s169 : Node := ⟨[73,127,283,8191,12241,15607,293311],[],309490800812964459865681787,89,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x169 : PLift (Dead s169) := ⟨endWheel 1048446 [391711,499423,524287,579583,783421] emptyKnown (by decide +kernel)⟩
def s170 : Node := ⟨[73,127,283,4583,8191,12241,15607],[],4835810249618378170489411,83,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x170 : PLift (Dead s170) := ⟨endWheel 391710 [71881,73327,74167,97927,131071,149503,262111,293311] (addKnown x7.down (addKnown x8.down (addKnown x9.down (addKnown x10.down (addKnown x11.down (addKnown x12 (addKnown x13.down (addKnown x14.down (addKnown x15 (addKnown x16 (addKnown x18 (addKnown x19 (addKnown x20 (addKnown x21 (addKnown x23 (addKnown x24.down (addKnown x51.down (addKnown x52.down (addKnown x53 (addKnown x54.down (addKnown x55.down (addKnown x56.down (addKnown x57.down (addKnown x58.down (addKnown x69 (addKnown x70 (addKnown x99.down (addKnown x118.down (addKnown x148.down (addKnown x161.down (addKnown x162.down (addKnown x163 (addKnown x164 (addKnown x165 (addKnown x166.down (addKnown x167.down (addKnown x168.down (addKnown x169.down emptyKnown)))))))))))))))))))))))))))))))))))))) (by decide +kernel)⟩
def s171 : Node := ⟨[73,1951,12241,16381,71881,131071,293311],[],20282413611628947485879806445891,105,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x171 : PLift (Dead s171) := ⟨endWheel 100278270 [33548287,36803071,38273023,63918661,67108351] emptyKnown (by decide +kernel)⟩
def s172 : Node := ⟨[16381,131071,1566847,36803071,38273023,2147477503,2147483647,9611247103,32732348413],[],1766847064785966878436924060719977633469422467619229440022114011000314743,241,234249893887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x172 : PLift (Dead s172) := ⟨endRun 2 (by decide +kernel)⟩
def s173 : Node := ⟨[1048573,1566847,18771967,36803071,255721471,536866807,19592200063],[],784637716923872267843107623951559582165717263343760827109,190,234249893887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x173 : PLift (Dead s173) := ⟨endRun 3 (by decide +kernel)⟩
def s174 : Node := ⟨[73,1951,4583,16381,71881,131071,1048573,1566847],[],42535300446251556798774464612907704593,126,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v174 : WindowCase := ⟨s174,234249893886,[18771967,33548287,36803071,38273023,63918661,67108351,153064063,255721471,511442941,536866807,600702943,612366631,1022698591,1201185967,1224512503,2147477503,2147483647,2289006847,2402793571,4091543551,4294148101,4805623807,4898049901,9611247103,9796099801,16366174207,19592200063,28723439203,32726354431,32732348413,51333041413,65452708861,65452709887,68718952447,73248215233,73248219103,78368798407,130905415873,130905419647,130929393631,137412739231,149340200263],[s172,s173]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h174 : PLift (header v174=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b174_0 : PLift (piece v174 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b174_1 : PLift (piece v174 1 1=true) := ⟨by decide +kernel⟩
lemma x174 : Dead s174 := close_halves v174 (addKnown x172.down (addKnown x173.down emptyKnown)) h174.down b174_0.down b174_1.down
def s175 : Node := ⟨[73,4583,12241,16381,71881,1048573,3995647,4194271],[],21778077084988017253842725782158746384863,135,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x175 : PLift (Dead s175) := ⟨endWheel 100278270 [18771967,33548287,33554167,36803071,38273023] emptyKnown (by decide +kernel)⟩
def s176 : Node := ⟨[1951,4583,16381,71881,149503,391711,524287],[],83076756990860276189650357018818211,117,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v176 : WindowCase := ⟨s176,261858787326,[16777183,18771967,33548287,36803071,63918661,255721471,511442941,600702943,802224127,1022698591,1201185967,2147483647,2289006847,4091543551,4805623807,9611247103,16366174207,24455301151,32726354431,32732348413,51342344191,65452708861,65452709887,73248215233,73248219103,130905415873,130905419647,130929393631,175404095743,249410615221,261810839551,261858787261],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h176 : PLift (header v176=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b176_0 : PLift (piece v176 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b176_1 : PLift (piece v176 1 1=true) := ⟨by decide +kernel⟩
lemma x176 : Dead s176 := close_halves v176 emptyKnown h176.down b176_0.down b176_1.down
def s177 : Node := ⟨[4583,16381,71881,149503,783421,3995647],[],649037411031593853610198398211351,110,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x177 : PLift (Dead s177) := ⟨endWheel 600702942 [6267367,18771967,33548287,36803071,200555743] emptyKnown (by decide +kernel)⟩
def s178 : Node := ⟨[73,4583,16381,71881,249727,783421,1048573],[],20769198683433894061977761138676013,115,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x178 : PLift (Dead s178) := ⟨endWheel 127860222 [6267367,18771967,33548287,36803071,38273023] emptyKnown (by decide +kernel)⟩
def s179 : Node := ⟨[73,1951,4583,12241,16381,71881],[],2417878807274018464367413,82,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x179 : PLift (Dead s179) := ⟨endWheel 6267366 [97927,131071,149503,249727,293311,391711,524287,783421,1048573,1566847,3995647,4194271] (addKnown x171.down (addKnown x174 (addKnown x175.down (addKnown x176 (addKnown x177.down (addKnown x178.down emptyKnown)))))) (by decide +kernel)⟩
def s180 : Node := ⟨[73,127,283,1951,16381,73327,97927],[],154742705933325166064817599,88,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x180 : PLift (Dead s180) := ⟨endWheel 33548286 [3995647,4600447,7928863,10577407,21154813] emptyKnown (by decide +kernel)⟩
def s181 : Node := ⟨[73,127,283,1951,16381,73327,131071,783421],[],162259285256763359175505801115867,108,7928863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v181 : WindowCase := ⟨s181,16366174206,[33292033,33548287,38273023,63918661,66572383,67108351,70673023,80611417,140241781,153064063,169238527,255721471,294428671,303792127,338477053,511442941,536866807,676830157,1022698591,1130768383,1177499041,1177714687,1224512503,1289782687,2147483647,2354998081,2707320631,2740669951,4091543551,4261412863,4294148101,4709996167,4710858751,4898049901,5159130751,7320285823,8522760703,9046147063,9421645621,9421717471,9796099801,10962679807],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h181 : PLift (header v181=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b181_0 : PLift (piece v181 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b181_1 : PLift (piece v181 1 1=true) := ⟨by decide +kernel⟩
lemma x181 : Dead s181 := close_halves v181 emptyKnown h181.down b181_0.down b181_1.down
def s182 : Node := ⟨[73,127,283,1951,16381,73327,131071,391711],[],81129746186548525232278114654697,107,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x182 : PLift (Dead s182) := ⟨endWheel 7928862 [783421,3995647,4194271,4600447,6267367] (addKnown x181 emptyKnown) (by decide +kernel)⟩
def s183 : Node := ⟨[1951,524287,579583,4194271,10962679807,17042530303,1642959192031],[],196159429230850592526151004264916175343966067760932321887,188,8314016496901⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x183 : PLift (Dead s183) := ⟨endWheel 1125888901005822 [16758962388991,77790313447423,134071699111927,281474439839743,311158805631103] emptyKnown (by decide +kernel)⟩
def s184 : Node := ⟨[73,127,1951,16381,73327,524287,579583,4194271,100278271],[],713623846474343631534770914194339949405767179,150,6417809407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v184 : WindowCase := ⟨s184,8314016496900,[10962679807,16366174207,17042530303,21662494207,32732348413,51342474751,58562510263,65452709887,76888785697,137437872127,149341054801,259812519997,261810839551,261858787327,298627988863,298682109601,346599907327,519625039993,693199814623,693199814653,1039250079991,1047243358207,1047435149311,1254128058367,1642959192031,2181439718137,2315809654783,2389456876831,2389461434221,2430942658567,2460441142303,2806446030847,3162724154221,3285918384061,4328802696961,4595434783711,4778913753661,5015593682647,5439882578047,5612881355953,6402205007287,8314000639927],[s183]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h184 : PLift (header v184=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b184_0 : PLift (piece v184 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b184_1 : PLift (piece v184 1 1=true) := ⟨by decide +kernel⟩
lemma x184 : Dead s184 := close_halves v184 (addKnown x183.down emptyKnown) h184.down b184_0.down b184_1.down
def s185 : Node := ⟨[12241,16381,73327,524287,4194271,303792127,511442941,1186985983],[],1532495541084063192410635488378846243750944595806275703,181,6417809407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x185 : PLift (Dead s185) := ⟨endRun 2 (by decide +kernel)⟩
def s186 : Node := ⟨[73,127,1951,12241,16381,73327,524287,579583,4194271],[],87112286815280654306625717157138811464709,137,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x186 : PLift (Dead s186) := ⟨endWheel 6417809406 [100278271,153064063,226972621,255721471,303792127,511442941,764230111,1022698591,1186985983,1224512503,1224734431,1604452351,2147483647,2740669951,4091543551,4261412863,4898937727] (addKnown x184 (addKnown x185.down emptyKnown)) (by decide +kernel)⟩
def s187 : Node := ⟨[73,1951,12241,16381,73327,524287,4636663,33292033],[],43556143090154589255079647508522097241101,136,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v187 : WindowCase := ⟨s187,2772798660606,[593492863,764230111,1022698591,1224734431,1604452351,2147483647,2740669951,4091543551,4898937727,6417809407,10962679807,16366174207,28723065823,32732348413,48910727167,65452709887,76888785697,86649957997,130905419647,130929393631,149341054801,173299915993,261810839551,261858787261,261858787327,298627988863,298682109601,313532612461,410664593407,446310384823,627065224921,679985175601,1047243358207,1047435149311,1254128058367,1386399327967,1873657207423,2094486714367,2389456876831,2389461434221,2460441142303,2772798655903],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h187 : PLift (header v187=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b187_0 : PLift (piece v187 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b187_1 : PLift (piece v187 1 1=true) := ⟨by decide +kernel⟩
lemma x187 : Dead s187 := close_halves v187 emptyKnown h187.down b187_0.down b187_1.down
def s188 : Node := ⟨[73327,131071,524287,33548287,1604452351,2147483647,4261412863,16366174207,86649957997],[],904625697167856740448770805494944423524505087183390429963608362058053438909,250,821329162333⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x188 : PLift (Dead s188) := ⟨endRun 3 (by decide +kernel)⟩
def s189 : Node := ⟨[127,1951,73327,131071,524287,593492863,1604452351,2147483647,9796099801],[],6427752177052194376790309919998729251670089511067844722708041,203,821329162333⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x189 : PLift (Dead s189) := ⟨endWheel 4189708632060 [1039250079991,1047435149311,1099503239167,2094854316031,2488209349453] emptyKnown (by decide +kernel)⟩
def s190 : Node := ⟨[127,593492863,2147483647,4091543551,4898049901,6417760441,76888785697],[],411376139331538701103902902337433550462249948149162269164447333,209,821329162333⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x190 : PLift (Dead s190) := ⟨endWheel 624952050145206 [821473336447,1642946672893,2460441142303,78119006268151,536286796316671] emptyKnown (by decide +kernel)⟩
def s191 : Node := ⟨[73,127,1951,12241,73327,131071,524287,4636663,33548287],[],44601490534551449550851139009297432529522223,146,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v191 : WindowCase := ⟨s191,821329162332,[593492863,764230111,1224734431,1604452351,2147483647,2740669951,3208880221,4091543551,4261412863,4898049901,4898937727,6417760441,6417809407,8522760703,9796099801,10962679807,16366174207,28723065823,32732348413,48910727167,68718952447,75373593727,76888785697,78368798407,86649957997,130905415873,130929393631,149340200263,149341054801,173299915993,194114448193,205368334111,259812519997,261858787261,261858787327,298682109601,313532612461,446310384823,519625039993,622161531391,627065224921,679985175601],[s188,s189,s190]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h191 : PLift (header v191=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b191_0 : PLift (piece v191 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b191_1 : PLift (piece v191 1 1=true) := ⟨by decide +kernel⟩
lemma x191 : Dead s191 := close_halves v191 (addKnown x188.down (addKnown x189.down (addKnown x190.down emptyKnown))) h191.down b191_0.down b191_1.down
def s192 : Node := ⟨[127,1951,12241,16381,73327,131071,524287,4636663,38273023],[],11417981618860112019447838157313865196785883099,154,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v192 : WindowCase := ⟨s192,1099503239166,[255721471,511442941,593492863,764230111,1022698591,1604452351,2147483647,3208880221,4091543551,4261412863,4294148101,6417760441,6417809407,8522760703,16366174207,17042530303,28723065823,32732348413,48910727167,65452709887,68718952447,75373593727,76888785697,130905419647,130929393631,137412739231,194114448193,205368334111,259812519997,261810839551,261858787261,261858787327,274825478461,410664593407,519625039993,597365342983,679985175601,814912552543,821473336447,1039250079991,1047243358207,1047435149311],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h192 : PLift (header v192=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b192_0 : PLift (piece v192 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b192_1 : PLift (piece v192 1 1=true) := ⟨by decide +kernel⟩
lemma x192 : Dead s192 := close_halves v192 emptyKnown h192.down b192_0.down b192_1.down
def s193 : Node := ⟨[73,127,12241,73327,524287,4636663,63918661,67108351],[],22300745250809356349288840007587853066457739,145,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v193 : WindowCase := ⟨s193,19144892806656,[536866807,593492863,1224734431,1604452351,2147483647,2740669951,4261412863,4898937727,6417809407,10962679807,28723065823,32726354431,65452708861,75373593727,76888785697,86649957997,173299915993,313532612461,523621670911,627065224921,679985175601,1254128058367,1386399327967,1630123589377,1642946649181,2199006445567,2460441142303,2772798655903,2772798660607,2806446030847,4188973367167,5502272342143,5545597311871,5612881355953,5612892059647,6259426634407,6402205007287,8377946734207,11004544684141,11091194623741,11443918530271,12518853268813],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h193 : PLift (header v193=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b193_0 : PLift (piece v193 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b193_1 : PLift (piece v193 1 1=true) := ⟨by decide +kernel⟩
lemma x193 : Dead s193 := close_halves v193 emptyKnown h193.down b193_0.down b193_1.down
def s194 : Node := ⟨[73,127,73327,131071,524287,4636663,63918661,100278271],[],356811925771684572003320192619898877268223589,149,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x194 : PLift (Dead s194) := ⟨endWheel 4261412862 [303792127,593492863,1224734431,2147483647,2740669951] emptyKnown (by decide +kernel)⟩
def s195 : Node := ⟨[73,127,12241,73327,131071,524287,4636663,63918661],[],43556143717029094427571876242862046919819,136,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x195 : PLift (Dead s195) := ⟨endRun 2 (by decide +kernel)⟩
def s196 : Node := ⟨[73,1951,12241,73327,524287,4636663,66572383,67108351],[],356811924235471727873161863342975196896359921,149,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v196 : WindowCase := ⟨s196,100169169108990,[536866807,593492863,764230111,1224734431,1604452351,2147483647,2740669951,4091543551,4898937727,6417809407,10962679807,16366174207,28723065823,32732348413,48910727167,76888785697,86649957997,130929393631,149341054801,173299915993,261858787261,261858787327,298682109601,313532612461,446310384823,627065224921,679985175601,1047435149311,1254128058367,1386399327967,1642946649181,2199006445567,2389456876831,2389461434221,2460441142303,2772798655903,2772798660607,2806446030847,4778913753661,5545597311871,5612881355953,5612892059647,6402205007287,11091194623741,11443918530271,11928103572487,16758962388991,22887837060541,33517668494623,39052425025927,44364778494943,70368206127103,80264195735551,88729557139423,89806101695263],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h196 : PLift (header v196=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b196_0 : PLift (piece v196 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b196_1 : PLift (piece v196 1 1=true) := ⟨by decide +kernel⟩
lemma x196 : Dead s196 := close_halves v196 emptyKnown h196.down b196_0.down b196_1.down
def s197 : Node := ⟨[73,1951,73327,131071,524287,4636663,66572383,100278271],[],5708990815907305590154835710253816330120943071,153,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x197 : PLift (Dead s197) := ⟨endWheel 58562510262 [255721471,511442941,593492863,1224734431,2147483647,2740669951,4091543551,4898937727,10962679807,16366174207,32732348413,51342474751] emptyKnown (by decide +kernel)⟩
def s198 : Node := ⟨[73,1951,12241,73327,131071,524287,4636663,66572383],[],696898299907078849904435866561929111213041,140,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x198 : PLift (Dead s198) := ⟨endWheel 1604452350 [255721471,511442941,593492863,764230111,1224734431] emptyKnown (by decide +kernel)⟩
def s199 : Node := ⟨[127,1951,73327,524287,4636663,67108351,100278271,153064063],[],11692013115994435774436001843416798053952987316089,164,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x199 : PLift (Dead s199) := ⟨endWheel 261858787260 [1224512503,2147483647,4091543551,4261412863,16366174207,19592200063,32732348413,51342474751,75373593727,76888785697,130929393631,259812519997] emptyKnown (by decide +kernel)⟩
def s200 : Node := ⟨[73,127,16381,73327,524287,67108351,100278271,511442941,593492863,2147483647],[],6582018229288340469193722786850640618922630314198052541419508703,213,1642959192031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v200 : WindowCase := ⟨s200,562842571638270,[2181439718137,2199006445567,2806446030847,5015593682647,5545597311871,5612881355953,10031206498303,11091194623741,19526212806271,19909320900607,52574694146047,69806070980383,79636674831487,80249651986423,80264195735551,89806101695263,160528391471101,177459113979871,179579657934847,281474439839743,354918227959741,354918227959807,475996083425791,558550841556991],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h200 : PLift (header v200=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b200_0 : PLift (piece v200 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b200_1 : PLift (piece v200 1 1=true) := ⟨by decide +kernel⟩
lemma x200 : Dead s200 := close_halves v200 emptyKnown h200.down b200_0.down b200_1.down
def s201 : Node := ⟨[127,16381,524287,100278271,255721471,536866807,593492863,2147483647,10962679807],[],53919893334404190584038368075772865742661991261172624613576411353317,226,1642959192031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x201 : PLift (Dead s201) := ⟨endRun 2 (by decide +kernel)⟩
def s202 : Node := ⟨[255721471,536866807,2147483647,17042530303,51342474751,76888785697,1386399327967],[],7067388259122345319569589412351243752828959597452139351150674503161081161,243,1642959192031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x202 : PLift (Dead s202) := ⟨endWheel 70368206127102 [1642959192031,2460441142303,3285918384061,26287347072487,44364778494943] emptyKnown (by decide +kernel)⟩
def s203 : Node := ⟨[73,255721471,536866807,593492863,2147483647,17042530303,51342474751,76888785697],[],220855883097732593018253093511866401372589393410272109767470573208807217,238,1642959192031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x203 : PLift (Dead s203) := ⟨endWheel 26287347072486 [1642959192031,2460441142303,3285918384061,5545597311871,11091194623741] emptyKnown (by decide +kernel)⟩
def s204 : Node := ⟨[73,127,1951,16381,73327,524287,4636663,67108351,100278271],[],91343853065475298579625700072928101557657486339,157,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v204 : WindowCase := ⟨s204,1642959192030,[255721471,303792127,511442941,536866807,593492863,1022698591,1224734431,2147483647,2740669951,4091543551,4261412863,4898937727,10962679807,16366174207,17042530303,32732348413,51342474751,58562510263,65452709887,75373593727,76888785697,86649957997,130905419647,130929393631,149341054801,173299915993,259812519997,261810839551,261858787261,261858787327,298627988863,298682109601,298682677543,313532612461,519625039993,627065224921,679985175601,1039250079991,1047243358207,1047435149311,1254128058367,1386399327967],[s200,s201,s202,s203]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h204 : PLift (header v204=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b204_0 : PLift (piece v204 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b204_1 : PLift (piece v204 1 1=true) := ⟨by decide +kernel⟩
lemma x204 : Dead s204 := close_halves v204 (addKnown x200 (addKnown x201.down (addKnown x202.down (addKnown x203.down emptyKnown)))) h204.down b204_0.down b204_1.down
def s205 : Node := ⟨[127,1951,12241,73327,524287,4636663,67108351,153064063],[],1427247709056410519033291854077390554314987319,151,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x205 : PLift (Dead s205) := ⟨endWheel 19592200062 [255721471,511442941,536866807,593492863,764230111,1224512503,1604452351,2147483647,4091543551,4261412863,6417809407,16366174207] emptyKnown (by decide +kernel)⟩
def s206 : Node := ⟨[1951,16381,73327,524287,4636663,67108351,226972621],[],22300745501448895943303771974315049330608559,145,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x206 : PLift (Dead s206) := ⟨endWheel 2147483646 [255721471,511442941,536866807,593492863,1022698591] emptyKnown (by decide +kernel)⟩
def s207 : Node := ⟨[73,127,1951,12241,16381,73327,524287,4636663,67108351],[],11150372799850958039685369072555238723325069,144,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x207 : PLift (Dead s207) := ⟨endWheel 764230110 [255721471,303792127,511442941,536866807,593492863] emptyKnown (by decide +kernel)⟩
def s208 : Node := ⟨[73,127,1951,16381,73327,131071,524287,4636663,100278271],[],178405965676982777599916292597604718364540419,148,255721471⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x208 : PLift (Dead s208) := ⟨endWheel 1224734430 [255721471,303792127,511442941,593492863,1022698591] emptyKnown (by decide +kernel)⟩
def s209 : Node := ⟨[73,127,1951,12241,16381,73327,131071,524287,4636663],[],21778072199229942652287805577414466564749,135,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x209 : PLift (Dead s209) := ⟨endWheel 255721470 [33548287,38273023,63918661,66572383,67108351,100278271,153064063,226972621] (addKnown x191 (addKnown x192 (addKnown x193 (addKnown x194.down (addKnown x195.down (addKnown x196 (addKnown x197.down (addKnown x198.down (addKnown x199.down (addKnown x204 (addKnown x205.down (addKnown x206.down (addKnown x207.down (addKnown x208.down emptyKnown)))))))))))))) (by decide +kernel)⟩
def s210 : Node := ⟨[73,12241,16381,73327,131071,579583,7928863,16777183],[],2787593324978938797073000741620446023788539,142,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x210 : PLift (Dead s210) := ⟨endWheel 1604452350 [33548287,38273023,67108351,100278271,153064063,536866807,1186985983,1224512503] emptyKnown (by decide +kernel)⟩
def s211 : Node := ⟨[73,12241,16381,73327,131071,524287,579583,7928863],[],87112296597899235235200828400212287394971,137,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x211 : PLift (Dead s211) := ⟨endWheel 536866806 [33548287,38273023,67108351,100278271,153064063] emptyKnown (by decide +kernel)⟩
def s212 : Node := ⟨[73,1951,12241,16381,73327,579583,16777183,33292033],[],174224599551425310621721135358086280571269,138,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x212 : PLift (Dead s212) := ⟨endWheel 255721470 [33548287,38273023,63918661,100278271,153064063] emptyKnown (by decide +kernel)⟩
def s213 : Node := ⟨[73,127,1951,12241,16381,73327,131071,579583,16777183],[],87112302392323655777928929375685928037381,137,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x213 : PLift (Dead s213) := ⟨endWheel 100278270 [33548287,38273023,63918661,66572383,67108351] emptyKnown (by decide +kernel)⟩
def s214 : Node := ⟨[73,127,1951,12241,16381,73327,131071,524287,579583],[],2722259612019740889566682594783060311909,132,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x214 : PLift (Dead s214) := ⟨endWheel 33548286 [4194271,4636663,7928863,16777183,33292033] (addKnown x186.down (addKnown x187 (addKnown x209.down (addKnown x210.down (addKnown x211.down (addKnown x212.down (addKnown x213.down emptyKnown))))))) (by decide +kernel)⟩
def s215 : Node := ⟨[127,73327,1048573,1566847,4194271,21154813,1022698591],[],356811923472271521781811401581722980065858599,149,1177714687⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x215 : PLift (Dead s215) := ⟨endWheel 101882659326 [2147477503,2147483647,2707816063,4261412863,25470664831] emptyKnown (by decide +kernel)⟩
def s216 : Node := ⟨[127,1951,16381,73327,1048573,1566847,4194271,21154813],[],11150372619411377370811905580032434277824459,144,1177714687⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x216 : PLift (Dead s216) := ⟨endWheel 272729643006 [2147477503,2147483647,2707816063,4091543551,4261412863,16366174207,17042530303,25470664831,32732348413,51333041413,65452709887,101882659327,130929393631,137437872127,261810839551,261858787261,261858787327] emptyKnown (by decide +kernel)⟩
def s217 : Node := ⟨[73,127,283,1951,16381,73327,131071,1048573,1566847],[],340282496922057090021642661997791950437,129,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v217 : WindowCase := ⟨s217,1177714686,[3995647,4194271,4600447,7928863,10577407,21154813,33292033,33548287,33554167,38273023,63918661,66572383,67108351,70673023,80611417,140241781,147214303,153064063,169238527,255721471,294428671,303792127,338477053,511442941,536866807,612366631,671665261,676830157,1022698591,1073733343,1130768383,1177499041],[s215,s216]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h217 : PLift (header v217=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b217_0 : PLift (piece v217 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b217_1 : PLift (piece v217 1 1=true) := ⟨by decide +kernel⟩
lemma x217 : Dead s217 := close_halves v217 (addKnown x215.down (addKnown x216.down emptyKnown)) h217.down b217_0.down b217_1.down
def s218 : Node := ⟨[73,283,1951,16381,73327,131071,1048573,3109213],[],5316915697739512622581044165376028849,123,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x218 : PLift (Dead s218) := ⟨endWheel 67108350 [3995647,4194271,10577407,21154813,33548287,33554167,38273023,63918661] emptyKnown (by decide +kernel)⟩
def s219 : Node := ⟨[73,127,283,1951,12241,16381,73327,131071,1048573],[],2658458703895722325763094817499712011,122,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x219 : PLift (Dead s219) := ⟨endWheel 21154812 [3995647,4194271,4600447,7928863,10577407] emptyKnown (by decide +kernel)⟩
def s220 : Node := ⟨[73,127,283,1951,16381,73327,131071,524287,1566847],[],170141410720831592608408729130767574903,128,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x220 : PLift (Dead s220) := ⟨endWheel 16777182 [3995647,4194271,4600447,7928863,10577407] emptyKnown (by decide +kernel)⟩
def s221 : Node := ⟨[73,127,283,1951,12241,16381,73327,131071,524287],[],1329230619603381520416180554508338009,121,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x221 : PLift (Dead s221) := ⟨endWheel 16777182 [3995647,4194271,4600447,7928863,10577407] emptyKnown (by decide +kernel)⟩
def s222 : Node := ⟨[73,127,1951,16381,73327,131071,579583,1566847],[],664615006570570689024533318285229269,120,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x222 : PLift (Dead s222) := ⟨endWheel 33548286 [3995647,4194271,4636663,7928863,33292033] emptyKnown (by decide +kernel)⟩
def s223 : Node := ⟨[73,127,283,1951,12241,16381,73327,131071],[],2535311040715069266291516964007,102,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x223 : PLift (Dead s223) := ⟨endWheel 3995646 [524287,579583,1048573,1566847,3109213] (addKnown x214.down (addKnown x217 (addKnown x218.down (addKnown x219.down (addKnown x220.down (addKnown x221.down (addKnown x222.down emptyKnown))))))) (by decide +kernel)⟩
def s224 : Node := ⟨[127,283,12241,16381,73327,149503,249727],[],5070606546346999255391524683599,103,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x224 : PLift (Dead s224) := ⟨endWheel 100278270 [1566847,3109213,4600447,33548287,66572383] emptyKnown (by decide +kernel)⟩
def s225 : Node := ⟨[127,283,1951,16381,73327,149503,391711],[],1267653476540693689470746428577,101,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v225 : WindowCase := ⟨s225,1022698590,[524287,579583,783421,1048573,3995647,4600447,4636663,6267367,7928863,16777183,33548287,63918661,66572383,70673023,140241781,147214303,151895047,200555743,255721471,294428671,338474791,511442941,593492863,802224127],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h225 : PLift (header v225=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b225_0 : PLift (piece v225 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b225_1 : PLift (piece v225 1 1=true) := ⟨by decide +kernel⟩
lemma x225 : Dead s225 := close_halves v225 emptyKnown h225.down b225_0.down b225_1.down
def s226 : Node := ⟨[127,283,1951,12241,16381,73327,149503],[],39614272273014113601127890287,96,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v226 : WindowCase := ⟨s226,6417809406,[524287,579583,1048573,1566847,3109213,3995647,4600447,4636663,7928863,16777183,33548287,63918661,66572383,70673023,100278271,140241781,147214303,151895047,255721471,294428671,338474791,511442941,593492863,764230111,1022698591,1130768383,1177499041,1177714687,1186985983,1312175911,1604452351,1759814557,2147477503,2147483647,2261536201,2354998081,2603853001,4059577351,4091543551,4261412863,4709996167,4710858751],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h226 : PLift (header v226=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b226_0 : PLift (piece v226 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b226_1 : PLift (piece v226 1 1=true) := ⟨by decide +kernel⟩
lemma x226 : Dead s226 := close_halves v226 emptyKnown h226.down b226_0.down b226_1.down
def s227 : Node := ⟨[73,127,283,16381,73327,249727,391711],[],79228554967957270499818888439,97,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v227 : WindowCase := ⟨s227,1312175910,[524287,579583,783421,1048573,4600447,4636663,6267367,10577407,16777183,21154813,33548287,38273023,66572383,127860223,141345481,147214303,153064063,169238527,200555743,294428671,303792127,338477053,593492863,612366631,671665261,676830157,802224127,1177499041,1177714687,1186985983,1224512503,1224734431],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h227 : PLift (header v227=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b227_0 : PLift (piece v227 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b227_1 : PLift (piece v227 1 1=true) := ⟨by decide +kernel⟩
lemma x227 : Dead s227 := close_halves v227 emptyKnown h227.down b227_0.down b227_1.down
def s228 : Node := ⟨[73,127,283,12241,16381,73327,249727],[],2475898663460472001522252409,92,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x228 : PLift (Dead s228) := ⟨endWheel 4600446 [524287,579583,1048573,1566847,3109213] emptyKnown (by decide +kernel)⟩
def s229 : Node := ⟨[73,127,283,1951,16381,73327,391711],[],618975564286139002771613207,90,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x229 : PLift (Dead s229) := ⟨endWheel 4600446 [524287,579583,783421,1048573,3995647] emptyKnown (by decide +kernel)⟩
def s230 : Node := ⟨[73,127,283,1951,12241,16381,73327],[],19343035764700576529449817,85,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x230 : PLift (Dead s230) := ⟨endWheel 524286 [97927,131071,149503,249727,391711] (addKnown x180.down (addKnown x182.down (addKnown x223.down (addKnown x224.down (addKnown x225 (addKnown x226 (addKnown x227 (addKnown x228.down (addKnown x229.down emptyKnown))))))))) (by decide +kernel)⟩
def s231 : Node := ⟨[283,4583,12241,16381,74167,131071,249727],[],162259281920784291306821782676287,108,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v231 : WindowCase := ⟨s231,51342474750,[33548287,67108351,100278271,127860223,141345481,224402011,536866807,607576063,1201185967,1359629443,1604452351,2045763583,2147483647,2402793571,3208880221,4294148101,4805623807,4860608503,6417760441,6417809407,9046110847,14361728767,16366108543,28723457407],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h231 : PLift (header v231=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b231_0 : PLift (piece v231 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b231_1 : PLift (piece v231 1 1=true) := ⟨by decide +kernel⟩
lemma x231 : Dead s231 := close_halves v231 emptyKnown h231.down b231_0.down b231_1.down
def s232 : Node := ⟨[283,4583,74167,6267367,33548287,536866807,4091543551],[],11417981541874897458001463074548444075600887323,154,10497405031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x232 : PLift (Dead s232) := ⟨endWheel 79635600949536 [130929393631,155539472383,261858787261,44017670684671,70368206127103] emptyKnown (by decide +kernel)⟩
def s233 : Node := ⟨[283,1951,4583,6267367,33548287,67108351,607576063,2147483647],[],11972621413199377330681916454660041577078095725928437,174,10497405031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x233 : PLift (Dead s233) := ⟨endRun 2 (by decide +kernel)⟩
def s234 : Node := ⟨[283,1951,6267367,33548287,67108351,4805623807,4860608503],[],46768052397734345808902544911963130114517216098779,166,10497405031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x234 : PLift (Dead s234) := ⟨endRun 2 (by decide +kernel)⟩
def s235 : Node := ⟨[283,1951,4583,12241,16381,74167,131071],[],1267655716151838416909702587231,101,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v235 : WindowCase := ⟨s235,10497405030,[293311,391711,524287,579583,783421,1048573,1566847,3995647,4194271,4636663,6267367,16777183,18771967,20751823,33548287,33554167,63918661,67108351,70673023,100278271,150175231,200555743,224402011,255721471,511442941,536866807,593492863,600702943,607576063,664056103,764230111,802224127,1022698591,1073733343,1130768383,1186985983,1201185967,1312175911,1359629443,1604445943,1604452351,2147477503,2147483647,2261536201,2289006847,2402793571,3208880221,4091543551,4294148101,4805623807,4860608503,6417760441,6417809407,9046147063,9611247103],[s232,s233,s234]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h235 : PLift (header v235=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b235_0 : PLift (piece v235 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b235_1 : PLift (piece v235 1 1=true) := ⟨by decide +kernel⟩
lemma x235 : Dead s235 := close_halves v235 (addKnown x232.down (addKnown x233.down (addKnown x234.down emptyKnown))) h235.down b235_0.down b235_1.down
def s236 : Node := ⟨[283,4583,12241,16381,74167,249727],[],1237949522936303921590754497,91,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v236 : WindowCase := ⟨s236,172062685440,[293311,391711,524287,579583,783421,1048573,1566847,4636663,6267367,16777183,18771967,20751823,33548287,100278271,127860223,141345481,150175231,200555743,224402011,593492863,600702943,607576063,664056103,802224127,1186985983,1201185967,1312175911,1359629443,1604445943,1604452351,2045763583,2147477503,2147483647,4805623807,4860608503,6417809407,9046110847,9611247103,10497405031,11745531817,14361673771,14361728767,16366108543,20994814591,28723439203,28723457407,51333041413,51342344191,51342474751,57446695087,113514550537,114893390167,146495352193,151934205823,155539472383],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h236 : PLift (header v236=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b236_0 : PLift (piece v236 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b236_1 : PLift (piece v236 1 1=true) := ⟨by decide +kernel⟩
lemma x236 : Dead s236 := close_halves v236 emptyKnown h236.down b236_0.down b236_1.down
def s237 : Node := ⟨[283,1951,4583,12241,16381,74167],[],9671519376153675617868961,84,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x237 : PLift (Dead s237) := ⟨endWheel 20751822 [293311,391711,524287,579583,783421,1048573,1566847,3995647,4636663,6267367,16777183,18771967] emptyKnown (by decide +kernel)⟩
def s238 : Node := ⟨[127,283,1951,4583,16381,97927,131071,149503],[],2596150034455535491891270606564351,112,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v238 : WindowCase := ⟨s238,8522758416,[3995647,4194271,4600447,7928863,18771967,20751823,33292033,33548287,33554167,50138623,63918661,66572383,67108351,70673023,140241781,147214303,151895047,255721471,294428671,338474791,511442941,536866807,600702943,1022698591,1073733343,1130768383,1177499041,1177714687,1201185967,2147483647,2261536201,2289006847,2354998081,2402793571,2603853001,4059577351,4091543551,4261412863,4294148101,4709996167,4710858751,4805623807],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h238 : PLift (header v238=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b238_0 : PLift (piece v238 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b238_1 : PLift (piece v238 1 1=true) := ⟨by decide +kernel⟩
lemma x238 : Dead s238 := close_halves v238 emptyKnown h238.down b238_0.down b238_1.down
def s239 : Node := ⟨[127,16381,97927,1048573,4194271,18771967,127860223,2707816063],[],1496577676652615854791850479728596704569689499879777,171,24708824941⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x239 : PLift (Dead s239) := ⟨endWheel 35177828993022 [76289273887,137437872127,152578547773,205367803903,272729643007,407526735871,821320799743,8796067856383] emptyKnown (by decide +kernel)⟩
def s240 : Node := ⟨[97927,1048573,21154813,33548287,1073733343,2045763583,4261412863,4805623807],[],842498333352877745408880406968699671911192791172137687575012928353,220,24708824941⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x240 : PLift (Dead s240) := ⟨endRun 3 (by decide +kernel)⟩
def s241 : Node := ⟨[127,4583,97927,249727,21154813,33548287,1073733343,2147477503,2147483647],[],12855504354142514543532417708728014304052055327083690313748269,204,24708824941⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x241 : PLift (Dead s241) := ⟨endWheel 42263423888406 [205367803903,407526735871,1171966813183,1551240127663,2441256894463,9302486579647,34909394288767,35184094183423] emptyKnown (by decide +kernel)⟩
def s242 : Node := ⟨[97927,21154813,33548287,33554167,2045763583,2147477503,2147483647,4261412863,4805623807],[],115792089237924407651060628109354785334111671550967036179415334961189663671869,257,24708824941⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x242 : PLift (Dead s242) := ⟨endRun 2 (by decide +kernel)⟩
def s243 : Node := ⟨[73,127,283,4583,16381,97927,249727,1048573,4194271],[],5444518977552109718381260005151402050661,133,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v243 : WindowCase := ⟨s243,24708824940,[10577407,18771967,20751823,21154813,33548287,33554167,38273023,50138623,57189367,66572383,127860223,141345481,153064063,169238527,169955971,294428671,303792127,338477053,339911941,600702943,612366631,676830157,1073733343,1177499041,1177714687,1201185967,1224512503,1830059743,2045763583,2147477503,2147483647,2354998081,2707320631,2707816063,4261412863,4709996167,4710858751,4805623807,4898049901,4898908381,6059532607,8522758417,9046110847,9421717471,9611247103,9796099801,11745531817,12119064631,12354410791,16366108543,17042530303,18843434941,19592200063,21662531017,24238130431],[s239,s240,s241,s242]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h243 : PLift (header v243=true) := ⟨by decide +kernel⟩
private def trees243 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))) .leaf) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass243 : PLift (trees243.Evidence v243 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩
lemma x243 : Dead s243 := OMA.SixtyOneDivision.end_tree v243 (addKnown x239.down (addKnown x240.down (addKnown x241.down (addKnown x242.down emptyKnown)))) h243.down trees243 pass243.down
def s244 : Node := ⟨[73,4583,16381,97927,131071,249727,1048573,4600447],[],21778076368642789352656227153755894384287,135,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x244 : PLift (Dead s244) := ⟨endWheel 67108350 [18771967,33548287,38273023,50138623,57189367] emptyKnown (by decide +kernel)⟩
def s245 : Node := ⟨[73,127,283,4583,16381,97927,131071,249727,1048573],[],170141258613650041425065316507969899461,128,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x245 : PLift (Dead s245) := ⟨endWheel 33548286 [10577407,18771967,20751823,21154813,33292033] emptyKnown (by decide +kernel)⟩
def s246 : Node := ⟨[73,127,283,4583,16381,97927,131071,249727],[],162259812729919654068019409719657,108,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x246 : PLift (Dead s246) := ⟨endWheel 4636662 [524287,579583,1048573,4194271,4600447] (addKnown x243 (addKnown x244.down (addKnown x245.down emptyKnown))) (by decide +kernel)⟩
def s247 : Node := ⟨[131071,524287,150175231,153064063,2147483647,4059577351,151934205823,205367803903],[],110427941548649445045392837494124966145383500164252035308881698896735481,237,2860461207007⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x247 : PLift (Dead s247) := ⟨endRun 3 (by decide +kernel)⟩
def s248 : Node := ⟨[73,127,16381,97927,131071,293311,524287,579583,3995647],[],178405964221163231887272828497735920059442883,148,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v248 : WindowCase := ⟨s248,2860461207006,[150175231,153064063,303792127,1186985983,1224512503,1224734431,2147483647,4059577351,4261412863,4294148101,4898937727,8522760703,17042530303,19592200063,21662494207,68718952447,74087286673,87017160991,87702334903,113513648881,130905387013,137412739231,151934205823,173299953517,205367803903,274825478461,307558873087,313475201023,313532612461,346599907033,346599907327,407526735871,607732187143,615117750271,622161531391,627065224921,693199814071,693199814623,693199814653,701618683903,821320799743,936819037207,936990605311,1099503239167,1230226114591,1254128058367,1359984554503,2094486192223,2181439718137,2370793172983,2389460836351,2430942658567,2460452229181,2507801608063,2805960854743],[s247]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h248 : PLift (header v248=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b248_0 : PLift (piece v248 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b248_1 : PLift (piece v248 1 1=true) := ⟨by decide +kernel⟩
lemma x248 : Dead s248 := close_halves v248 (addKnown x247.down emptyKnown) h248.down b248_0.down b248_1.down
def s249 : Node := ⟨[127,97927,524287,4194271,38273023,2147483647,65452709887,1359984554503],[],51422017416296920272678102089437900771542955541976908981066321,206,8314000639927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x249 : PLift (Dead s249) := ⟨endWheel 265999812980766 [9954660190207,20066086682623,40132096819201,104326844383231,160528693460983] emptyKnown (by decide +kernel)⟩
def s250 : Node := ⟨[127,1951,16381,293311,524287,38273023,2147483647,113513648881,137437872127],[],205688069665172867545854028474740913954419748870797808926095411,208,8314000639927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v250 : WindowCase := ⟨s250,8935194123862776,[9954660190207,16628001279871,16755893731327,16758962388991,20066086682623,33511787462653,40132096819201,67023574925311,89807189193223,134071699049503,134071699111927,157470144069631,160528693460983,266048020477951,281474439839743,300023682695167,321057386921983,536282577039553,558547512324127,558550841556991,1117101683113981,1125891048464383,1283994398234623,2145143094247423,3719615246532607,4255988890087237,5039044610228191,5096786017386241,5136908392857727,8513536655293951,8580521232632863,8580588743163391],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h250 : PLift (header v250=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b250_0 : PLift (piece v250 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b250_1 : PLift (piece v250 1 1=true) := ⟨by decide +kernel⟩
lemma x250 : Dead s250 := close_halves v250 emptyKnown h250.down b250_0.down b250_1.down
def s251 : Node := ⟨[16381,293311,579583,38273023,2147483647,137437872127,205367803903,259812519997],[],431359146674495980382746662224252049188189389768958144764558839736457,229,8314000639927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x251 : PLift (Dead s251) := ⟨endWheel 133024010238462 [19444017403903,20066086682623,21759752872063,77790313447423,89807189193223] emptyKnown (by decide +kernel)⟩
def s252 : Node := ⟨[127,293311,524287,579583,38273023,2147483647,137437872127,205367803903,261810839551],[],1766847064778787441484755502591949897008937506215742568753995487671521599,241,8314000639927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x252 : PLift (Dead s252) := ⟨endWheel 558547512324126 [9647822077951,9954660190207,19295644155901,20066086682623,21759752872063,40132096819201,77790313447423,89807189193223,157470144069631,160528693460983,281474439839743,321057386921983] emptyKnown (by decide +kernel)⟩
def s253 : Node := ⟨[127,16381,293311,524287,579583,38273023,2147483647,137437872127,205367803903,261858787327],[],28948022309335673686976609032287848560520308990543600917968778642894263888963,255,8314000639927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x253 : PLift (Dead s253) := ⟨endWheel 321057386921982 [9647822077951,9954660190207,19295644155901,19444017403903,20066086682623,21759752872063,40132096819201,77790313447423,89807189193223,157470144069631,160528693460983,281474439839743] emptyKnown (by decide +kernel)⟩
def s254 : Node := ⟨[127,1951,16381,97927,293311,524287,579583,4194271,38273023,2147483647],[],3138550867744163036858759206351793690476680872292218122283,192,29280955903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v254 : WindowCase := ⟨s254,8314000639926,[65452709887,97820455423,113513648881,137437872127,205367803903,259812519997,261810839551,261858787327,407526735871,519625039993,597365342983,615117750271,782563643383,821320799743,1039250079991,1047243358207,1047435149311,1359984554503,2181439718137,2315809654783,2430942658567,2488665047551,4595434783711,4687870042111],[s249,s250,s251,s252,s253]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h254 : PLift (header v254=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b254_0 : PLift (piece v254 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b254_1 : PLift (piece v254 1 1=true) := ⟨by decide +kernel⟩
lemma x254 : Dead s254 := close_halves v254 (addKnown x249.down (addKnown x250 (addKnown x251.down (addKnown x252.down (addKnown x253.down emptyKnown))))) h254.down b254_0.down b254_1.down
def s255 : Node := ⟨[16381,97927,293311,524287,579583,4194271,38273023,4091543551,4261412863],[],102844034832861677361350821984246061269623016647895217423988341,207,29280955903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x255 : PLift (Dead s255) := ⟨endWheel 20066086682622 [615117750271,821320799743,1359984554503,2430942658567,19444017403903] emptyKnown (by decide +kernel)⟩
def s256 : Node := ⟨[73,127,1951,16381,524287,579583,4194271,50138623,150175231],[],730750818670074575929323860277237814554562771931,160,29280955903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v256 : WindowCase := ⟨s256,268092190385400,[203763363871,259812519997,261810839551,261858787327,298627988863,307558873087,346599907327,519625039993,693199814653,1039250079991,1047243358207,1047435149311,1254128058367,2181439718137,2315809654783,2389456876831,2430942658567,4595434783711,4778913753661,5015593682647,8314000639927,8314016497663,9190869567421,9647822077951,9764994220543,10031206498303,13040855287807,14281786207057,16628001279871,16755893731327,16758962388991,18526477238263,19295644155901,19444017403903,19909320900607,33511787462623,33511787462653,38224382574463,40124510298583,57127144828231,67023574925311,69806070980383,74419936422973,77790313447423,80249651986423,80264195735551,105129060270463,133024010238463,134071699111927,160528391471101,174398745495991,177459152551423,178211144524927,228508579312927,266048020477951],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h256 : PLift (header v256=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b256_0 : PLift (piece v256 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b256_1 : PLift (piece v256 1 1=true) := ⟨by decide +kernel⟩
lemma x256 : Dead s256 := close_halves v256 emptyKnown h256.down b256_0.down b256_1.down
def s257 : Node := ⟨[127,293311,524287,579583,4194271,50138623,16366174207,19592200063],[],196159429234729442918152180555431243711901544467548801377,188,29280955903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x257 : PLift (Dead s257) := ⟨endWheel 2507801608062 [137437872127,203763363871,615117750271,1359984554503,2430942658567] emptyKnown (by decide +kernel)⟩
def s258 : Node := ⟨[127,293311,524287,579583,4194271,50138623,153064063,16366174207],[],1532495540974543448789962941086566980289764911236257377,181,29280955903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x258 : PLift (Dead s258) := ⟨endWheel 1359984554502 [32732348413,137437872127,203763363871,313475201023,615117750271] emptyKnown (by decide +kernel)⟩
def s259 : Node := ⟨[73,127,1951,16381,97927,293311,524287,579583,4194271],[],2787593223993954359359823792347181105462339,142,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v259 : WindowCase := ⟨s259,29280955902,[38273023,50138623,57189367,63918661,66572383,150175231,153064063,255721471,303792127,511442941,1022698591,1186985983,1224512503,1224734431,1830059743,2147483647,4091543551,4261412863,4898937727,16366174207,17042530303,19592200063,21662494207,29280955831],[s254,s255,s256,s257,s258]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h259 : PLift (header v259=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b259_0 : PLift (piece v259 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b259_1 : PLift (piece v259 1 1=true) := ⟨by decide +kernel⟩
lemma x259 : Dead s259 := close_halves v259 (addKnown x254 (addKnown x255.down (addKnown x256 (addKnown x257.down (addKnown x258.down emptyKnown))))) h259.down b259_0.down b259_1.down
def s260 : Node := ⟨[73,1951,16381,97927,293311,524287,4636663,33292033],[],1393796601837433399633134159017602308770171,141,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v260 : WindowCase := ⟨s260,261858787260,[57189367,63918661,150175231,153064063,255721471,511442941,593492863,1022698591,1224512503,1224734431,1830059743,2147483647,4091543551,4898937727,16366174207,19592200063,29280955903,32726354431,32732348413,33398590327,65452708861,65452709887,86649957997,87702334903,97820455423,130905419647,130929393631,149341054801,173299915993,205367803903,249410615221,261810839551],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h260 : PLift (header v260=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b260_0 : PLift (piece v260 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b260_1 : PLift (piece v260 1 1=true) := ⟨by decide +kernel⟩
lemma x260 : Dead s260 := close_halves v260 emptyKnown h260.down b260_0.down b260_1.down
def s261 : Node := ⟨[293311,524287,33548287,57189367,593492863,8522760703,130929393631],[],50216813883603304241318050140122209172303159546771352066839,196,261810839551⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x261 : PLift (Dead s261) := ⟨endRun 3 (by decide +kernel)⟩
def s262 : Node := ⟨[97927,293311,524287,536866807,593492863,2147483647,4261412863,9796099801,32732348413],[],3618502788677499118735827929418879821541594242350473908786494031318351138699,252,261810839551⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x262 : PLift (Dead s262) := ⟨endRun 2 (by decide +kernel)⟩
def s263 : Node := ⟨[127,293311,524287,50138623,255721471,536866807,593492863,2147483647,19592200063],[],862718293352290112491962234808282005565122206277239562938596792443959,230,261810839551⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x263 : PLift (Dead s263) := ⟨endRun 3 (by decide +kernel)⟩
def s264 : Node := ⟨[73,127,1951,16381,97927,131071,293311,524287,4636663],[],696898321851601781322905242052586915645179,140,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v264 : WindowCase := ⟨s264,261810839550,[33548287,38273023,50138623,57189367,63918661,66572383,67108351,150175231,153064063,255721471,303792127,511442941,536866807,593492863,1022698591,1224512503,1224734431,1830059743,2147483647,4091543551,4261412863,4294148101,4898049901,4898937727,8522760703,9796099801,16366174207,17042530303,19592200063,29280955831,29280955903,32726354431,32732348413,33398590327,48528116557,65452708861,65452709887,68718952447,75373593727,78368798407,86649957997,87017160991,87702334903,97820455423,130905415873,130905419647,130929393631,137412739231,149340200263,149341054801,173299915993,203763363871,205367803903,249410615221,259812519997],[s261,s262,s263]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h264 : PLift (header v264=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b264_0 : PLift (piece v264 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b264_1 : PLift (piece v264 1 1=true) := ⟨by decide +kernel⟩
lemma x264 : Dead s264 := close_halves v264 (addKnown x261.down (addKnown x262.down (addKnown x263.down emptyKnown))) h264.down b264_0.down b264_1.down
def s265 : Node := ⟨[73,16381,97927,131071,293311,579583,7928863,16777183],[],89202987868285268401474640411610387961614269,147,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x265 : PLift (Dead s265) := ⟨endWheel 4294148100 [33548287,38273023,50138623,57189367,67108351,150175231,153064063,536866807,1186985983,1224512503,1830059743,2147483647] emptyKnown (by decide +kernel)⟩
def s266 : Node := ⟨[73,16381,97927,131071,293311,524287,579583,7928863],[],2787593537037754104154668563696418848934941,142,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x266 : PLift (Dead s266) := ⟨endWheel 150175230 [33548287,38273023,50138623,57189367,67108351] emptyKnown (by decide +kernel)⟩
def s267 : Node := ⟨[73,1951,16381,97927,293311,579583,16777183,33292033],[],5575187277455570442333310118878956697148099,143,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x267 : PLift (Dead s267) := ⟨endWheel 150175230 [33548287,38273023,50138623,57189367,63918661] emptyKnown (by decide +kernel)⟩
def s268 : Node := ⟨[73,127,1951,16381,97927,131071,293311,579583,16777183],[],2787593722459338614970668805510649773866051,142,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x268 : PLift (Dead s268) := ⟨endWheel 66572382 [33548287,38273023,50138623,57189367,63918661] emptyKnown (by decide +kernel)⟩
def s269 : Node := ⟨[73,127,1951,16381,97927,131071,293311,524287,579583],[],87112309019162469910897856692316108013539,137,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x269 : PLift (Dead s269) := ⟨endWheel 33548286 [4194271,4636663,7928863,16777183,33292033] (addKnown x259 (addKnown x260 (addKnown x264 (addKnown x265.down (addKnown x266.down (addKnown x267.down (addKnown x268.down emptyKnown))))))) (by decide +kernel)⟩
def s270 : Node := ⟨[73,127,283,16381,97927,131071,293311,1048573,3995647],[],174224708883944925183223118720754401422157,138,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x270 : PLift (Dead s270) := ⟨endWheel 33548286 [4194271,4600447,10577407,21154813,33292033] emptyKnown (by decide +kernel)⟩
def s271 : Node := ⟨[73,127,283,1951,16381,97927,131071,293311,1048573],[],85070679925573142230149035844305524781,127,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x271 : PLift (Dead s271) := ⟨endWheel 33292032 [4194271,4600447,7928863,10577407,21154813] emptyKnown (by decide +kernel)⟩
def s272 : Node := ⟨[73,127,283,16381,97927,131071,293311,524287,3995647],[],87112437519025220933150576302029675433583,137,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x272 : PLift (Dead s272) := ⟨endWheel 33292032 [4194271,4600447,10577407,16777183,21154813] emptyKnown (by decide +kernel)⟩
def s273 : Node := ⟨[73,127,283,1951,16381,97927,131071,293311,524287],[],42535380527763890564050521571415066639,126,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x273 : PLift (Dead s273) := ⟨endWheel 21154812 [4194271,4600447,7928863,10577407,16777183] emptyKnown (by decide +kernel)⟩
def s274 : Node := ⟨[73,127,283,1951,4583,16381,97927,131071],[],1267659863114814357625350356041,101,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x274 : PLift (Dead s274) := ⟨endWheel 4194270 [293311,524287,579583,1048573,3995647] (addKnown x248 (addKnown x269.down (addKnown x270.down (addKnown x271.down (addKnown x272.down (addKnown x273.down emptyKnown)))))) (by decide +kernel)⟩
def s275 : Node := ⟨[127,283,4583,16381,97927,149503,249727],[],2535311958661448891825240571937,102,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x275 : PLift (Dead s275) := ⟨endWheel 20751822 [293311,524287,579583,1048573,4600447,4636663,16777183,18771967] emptyKnown (by decide +kernel)⟩
def s276 : Node := ⟨[127,16381,97927,149503,293311,579583,1048573,3995647],[],5575186309101806222078693144845324534107137,143,4600447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x276 : PLift (Dead s276) := ⟨endWheel 17042530302 [1186985983,2147477503,2147483647,4059577351,4261412863] emptyKnown (by decide +kernel)⟩
def s277 : Node := ⟨[127,1951,16381,97927,149503,293311,579583,1048573],[],2722259621297282752774589528452645633121,132,4600447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v277 : WindowCase := ⟨s277,1386390056976,[4636663,7928863,33548287,50138623,63918661,66572383,150175231,151895047,255721471,511442941,593492863,1022698591,1186985983,2147477503,2147483647,4091543551,4261412863,16366174207,17042530303,32726354431,32732348413,38581341937,48528116557,65452708861,65452709887,74086809661,75373593727,97820455423,113513648881,130905415873,130905419647,130929393631,151934205823,203763363871,205367803903,249410615221,261810839551,261858787261,261858787327,272729643007,296347238647,307558873087,407526735871,515566387711,523621670911,592694477293,615117750271,782563643383,821320799743,1047243358207,1047435149311,1082200658047,1234602941983,1254122061823,1359984554503],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h277 : PLift (header v277=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b277_0 : PLift (piece v277 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b277_1 : PLift (piece v277 1 1=true) := ⟨by decide +kernel⟩
lemma x277 : Dead s277 := close_halves v277 emptyKnown h277.down b277_0.down b277_1.down
def s278 : Node := ⟨[127,283,1951,4583,16381,97927,149503],[],19807203992153378641280455681,95,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x278 : PLift (Dead s278) := ⟨endWheel 4600446 [293311,524287,579583,1048573,3995647] (addKnown x276.down (addKnown x277 emptyKnown)) (by decide +kernel)⟩
def s279 : Node := ⟨[73,127,283,4583,16381,97927,249727],[],1237953572719515789671394967,91,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x279 : PLift (Dead s279) := ⟨endWheel 4636662 [293311,524287,579583,1048573,4600447] emptyKnown (by decide +kernel)⟩
def s280 : Node := ⟨[73,127,283,1951,4583,16381,97927],[],9671551015211712412550071,84,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x280 : PLift (Dead s280) := ⟨endWheel 4600446 [293311,524287,579583,1048573,3995647] emptyKnown (by decide +kernel)⟩
def s281 : Node := ⟨[127,149503,16777183,33548287,127860223,593492863,600702943,802224127,1073733343],[],107839786670026668581727726392476104408689986461119478366799595099039,227,4805623807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x281 : PLift (Dead s281) := ⟨endRun 2 (by decide +kernel)⟩
def s282 : Node := ⟨[127,149503,16777183,33548287,33554167,127860223,593492863,600702943,802224127,2147483647],[],7237005580797879145044306272979825146675926695454919577031135494821389909577,253,4805623807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x282 : PLift (Dead s282) := ⟨endRun 3 (by decide +kernel)⟩
def s283 : Node := ⟨[127,283,4583,12241,16381,131071,149503,249727],[],41538658392214634078659776934250041,116,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v283 : WindowCase := ⟨s283,4805623806,[293311,391711,524287,579583,783421,1048573,1566847,3109213,4194271,4600447,4636663,6267367,16777183,18771967,20751823,33292033,33548287,33554167,66572383,67108351,100278271,127860223,141345481,147214303,150175231,151895047,200555743,224402011,294428671,338474791,536866807,593492863,600702943,664056103,802224127,1073733343,1177499041,1177714687,1186985983,1201185967,1312175911,1604445943,1604452351,1759814557,2045763583,2147477503,2147483647,2354998081,2402793571,2603853001,3208880221,4261412863,4294148101,4709996167,4710858751],[s281,s282]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h283 : PLift (header v283=true) := ⟨by decide +kernel⟩
private def trees283 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf))) .leaf) .leaf))) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf)))) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass283 : PLift (trees283.Evidence v283 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x283 : Dead s283 := OMA.SixtyOneDivision.end_tree v283 (addKnown x281.down (addKnown x282.down emptyKnown)) h283.down trees283 pass283.down
def s284 : Node := ⟨[131071,149503,293311,579583,33548287,2147477503,2147483647,4059577351,51342344191],[],27606985387349791720771846364316103346740250372000277363776056402058951,235,307558873087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x284 : PLift (Dead s284) := ⟨endWheel 1359984554502 [607732187143,615117750271,1099503239167,1230226114591,1254122061823] emptyKnown (by decide +kernel)⟩
def s285 : Node := ⟨[149503,293311,579583,3995647,33548287,2147477503,2147483647,4261412863,51342344191,68718952447],[],60708402882291291852248416682114573681695557031212837544450672851584198225180090177,276,307558873087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x285 : PLift (Dead s285) := ⟨endWheel 21759752872062 [615117750271,1254122061823,1359984554503,1642955014111,3285910028221] emptyKnown (by decide +kernel)⟩
def s286 : Node := ⟨[127,1951,16381,131071,149503,293311,391711,579583,1048573],[],1427248094168004193607216053530649663059529463,151,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v286 : WindowCase := ⟨s286,307558873086,[3995647,4194271,4636663,7928863,33292033,33548287,33554167,63918661,66572383,67108351,150175231,151895047,255721471,511442941,536866807,593492863,802224127,1022698591,1073733343,1186985983,2147477503,2147483647,4059577351,4091543551,4261412863,4294148101,8522758417,8522760703,16366174207,17042530303,24455301151,32726354431,32732348413,38581341937,51342344191,65452708861,65452709887,68718952447,74086809661,75373593727,130905387013,130905415873,130905419647,130929393631,137412739231,137437872127,151934205823,249410615221,249456233503,261810839551,261858787261,261858787327,272729643007,274825478461,296347238647],[s284,s285]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h286 : PLift (header v286=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b286_0 : PLift (piece v286 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b286_1 : PLift (piece v286 1 1=true) := ⟨by decide +kernel⟩
lemma x286 : Dead s286 := close_halves v286 (addKnown x284.down (addKnown x285.down emptyKnown)) h286.down b286_0.down b286_1.down
def s287 : Node := ⟨[127,1951,16381,131071,149503,293311,391711,524287,579583],[],713624727650874488141261011925181861345363197,150,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x287 : PLift (Dead s287) := ⟨endWheel 33292032 [3995647,4194271,4636663,7928863,16777183] emptyKnown (by decide +kernel)⟩
def s288 : Node := ⟨[127,283,1951,16381,131071,149503,293311,783421,1048573],[],1393797592671182265604791804572569011105593,141,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v288 : WindowCase := ⟨s288,2354998080,[3995647,4194271,4600447,6267367,7928863,33292033,33548287,33554167,63918661,66572383,67108351,70673023,140241781,147214303,150175231,151895047,200555743,255721471,294428671,338474791,511442941,536866807,664056103,1022698591,1073733343,1130768383,1177499041,1177714687,1604445943,2147477503,2147483647,2261536201],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h288 : PLift (header v288=true) := ⟨by decide +kernel⟩
private def trees288 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf)) .leaf)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass288 : PLift (trees288.Evidence v288 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩
lemma x288 : Dead s288 := OMA.SixtyOneDivision.end_tree v288 emptyKnown h288.down trees288 pass288.down
def s289 : Node := ⟨[127,283,1951,16381,131071,149503,293311,524287,783421],[],696899460951975815214715123166378010043667,140,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x289 : PLift (Dead s289) := ⟨endWheel 16777182 [3995647,4194271,4600447,6267367,7928863] emptyKnown (by decide +kernel)⟩
def s290 : Node := ⟨[127,1951,16381,131071,149503,293311,579583,783421],[],2722264014723580065095373478682779732841,132,3995647⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x290 : PLift (Dead s290) := ⟨endWheel 33292032 [3995647,4194271,4636663,6267367,7928863] emptyKnown (by decide +kernel)⟩
def s291 : Node := ⟨[127,283,1951,4583,12241,16381,131071,149503],[],324522068191307912590409626507033,109,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x291 : PLift (Dead s291) := ⟨endWheel 3995646 [293311,391711,524287,579583,783421,1048573,1566847,3109213] (addKnown x286 (addKnown x287.down (addKnown x288 (addKnown x289.down (addKnown x290.down emptyKnown))))) (by decide +kernel)⟩
def s292 : Node := ⟨[73,127,283,4583,12241,16381,131071,249727],[],20282683709568826630516870672831,105,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x292 : PLift (Dead s292) := ⟨endWheel 4194270 [293311,391711,524287,579583,783421,1048573,1566847,3109213] emptyKnown (by decide +kernel)⟩
def s293 : Node := ⟨[73,127,283,1951,4583,12241,16381,131071],[],158459101007775613995036238303,98,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x293 : PLift (Dead s293) := ⟨endWheel 1048572 [293311,391711,524287,579583,783421] emptyKnown (by decide +kernel)⟩
def s294 : Node := ⟨[127,283,4583,12241,16381,149503,249727],[],316917231059613751925748464071,99,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x294 : PLift (Dead s294) := ⟨endWheel 1048572 [293311,391711,524287,579583,783421] emptyKnown (by decide +kernel)⟩
def s295 : Node := ⟨[127,283,1951,4583,12241,16381,149503],[],2475925782143326232274184423,92,293311⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x295 : PLift (Dead s295) := ⟨endWheel 1048572 [293311,391711,524287,579583,783421] emptyKnown (by decide +kernel)⟩
def s296 : Node := ⟨[73,127,283,1951,4583,12241,16381],[],1208956222259505260469793,81,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x296 : PLift (Dead s296) := ⟨endWheel 293310 [74167,97927,131071,149503,249727] (addKnown x231 (addKnown x235 (addKnown x236 (addKnown x237.down (addKnown x238 (addKnown x246.down (addKnown x274.down (addKnown x275.down (addKnown x278.down (addKnown x279.down (addKnown x280.down (addKnown x283 (addKnown x291.down (addKnown x292.down (addKnown x293.down (addKnown x294.down (addKnown x295.down emptyKnown))))))))))))))))) (by decide +kernel)⟩
def s297 : Node := ⟨[283,73327,97927,2096893,9492991,127860223,2147477503,2147483647],[],6129982165347081633074973012968258275376785737794068391,183,3208880221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x297 : PLift (Dead s297) := ⟨endWheel 1859240259312 [4747365751,16366108543,205367803903,311066329087,1215325632511] emptyKnown (by decide +kernel)⟩
def s298 : Node := ⟨[283,73327,97927,2096893,9492991,127860223,2147477503],[],2854495387618232993731836791476279062616203353,152,3208880221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x298 : PLift (Dead s298) := ⟨endRun 2 (by decide +kernel)⟩
def s299 : Node := ⟨[283,73327,97927,1048573,2096893,9492991,127860223,2147483647],[],2993155355567180267330755677363277823631134147176181,172,3208880221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x299 : PLift (Dead s299) := ⟨endRun 2 (by decide +kernel)⟩
def s300 : Node := ⟨[1951,73327,97927,262111,151887871,1186985983,2147477503,2147483647],[],784637717353011389829215975416005436580993735363907461129,190,3208880221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x300 : PLift (Dead s300) := ⟨endRun 2 (by decide +kernel)⟩
def s301 : Node := ⟨[283,1951,8191,12241,18541,73327],[],19343173321289845978682177,85,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v301 : WindowCase := ⟨s301,3208880220,[97927,131071,249727,262111,391711,524221,524287,579583,783421,1048447,1048573,1566847,2096893,2373247,3995647,4194271,4636663,4746493,6267367,9492991,16777183,33554167,50138623,67108351,70673023,100278271,127860223,141345481,151887871,200555743,255721471,303775741,511442941,536866807,593421001,593492863,607551103,607551487,764230111,802224127,974434753,1022757121,1073733343,1130768383,1186985983,1312175911,1604445943,1604452351,2045763583,2147205121,2147477503,2147483647,2261536201,2430205927,2430205951],[s297,s298,s299,s300]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h301 : PLift (header v301=true) := ⟨by decide +kernel⟩
private def trees301 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf))) .leaf))) (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf))) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass301 : PLift (trees301.Evidence v301 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x301 : Dead s301 := OMA.SixtyOneDivision.end_tree v301 (addKnown x297.down (addKnown x298.down (addKnown x299.down (addKnown x300.down emptyKnown)))) h301.down trees301 pass301.down
def s302 : Node := ⟨[283,18541,262111,293311,1048573,33554167,50138623,127860223],[],23384026959818997718549864022911887527850828558149,165,150175231⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x302 : PLift (Dead s302) := ⟨endWheel 1073733342 [150175231,151887871,303775741,607551487,664056103] emptyKnown (by decide +kernel)⟩
def s303 : Node := ⟨[18541,524221,579583,1048573,18771967,50138623,67108351,127860223],[],12259964437716977771538663341229270644163645554350901099,184,150175231⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x303 : PLift (Dead s303) := ⟨endWheel 622132717566 [151887871,303775741,536866807,600702943,607551487,1186985983,2147477503,2147483647,2430205927,2430205951,4860411901,9611247103,16366108543,38883294847,151934205823,155533180927,274842779647] emptyKnown (by decide +kernel)⟩
def s304 : Node := ⟨[18541,249727,524221,579583,1048573,18771967,50138623,67108351],[],23945243229692691119059254106065199574656261262358251,175,150175231⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x304 : PLift (Dead s304) := ⟨endWheel 9611247102 [151887871,303775741,536866807,600702943,607551487,1186985983,2045763583,2147477503,2147483647,2430205927,2430205951,4860411901] emptyKnown (by decide +kernel)⟩
def s305 : Node := ⟨[131071,293311,524221,579583,1048573,2373247,3995647,50138623],[],1496577689219289443108048800910964658676639008668041,171,150175231⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x305 : PLift (Dead s305) := ⟨endWheel 151934205822 [150175231,1186985983,2147477503,2147483647,68718952447] emptyKnown (by decide +kernel)⟩
def s306 : Node := ⟨[97927,293311,524221,579583,1048573,2373247,3995647,67108351],[],1496577696767172652271223967924869034708584658356929,171,150175231⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x306 : PLift (Dead s306) := ⟨endWheel 102670779732 [150175231,536866807,1186985983,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s307 : Node := ⟨[1951,97927,293311,524221,579583,1048573,2373247,33554167],[],365375413135629067516445361412448036536191068969,159,150175231⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x307 : PLift (Dead s307) := ⟨endWheel 16366174206 [150175231,255721471,511442941,1073733343,1186985983,2147477503,2147483647,4091543551] emptyKnown (by decide +kernel)⟩
def s308 : Node := ⟨[1951,293311,524221,579583,1048573,2373247,4194271,50138623],[],23384026671196566151026131113108013144059557599753,165,150175231⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x308 : PLift (Dead s308) := ⟨endWheel 2147483646 [150175231,255721471,511442941,1186985983,2147477503] emptyKnown (by decide +kernel)⟩
def s309 : Node := ⟨[1951,293311,524221,1048573,2373247,4636663,50138623,67108351],[],2993155437399930132057700615451780352909921644813873,172,150175231⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x309 : PLift (Dead s309) := ⟨endWheel 2147477502 [150175231,255721471,511442941,536866807,593492863] emptyKnown (by decide +kernel)⟩
def s310 : Node := ⟨[283,1951,4583,8191,12241,18541],[],1208964819663580456316233,81,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v310 : WindowCase := ⟨s310,150175230,[97927,131071,249727,262111,293311,391711,524221,524287,579583,783421,1048447,1048573,1566847,2096893,2373247,3995647,4194271,4636663,4746493,6267367,9492991,16777183,18771967,20751823,33554167,50138623,67108351,70673023,100278271,127860223,141345481,150157411],[s302,s303,s304,s305,s306,s307,s308,s309]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h310 : PLift (header v310=true) := ⟨by decide +kernel⟩
private def trees310 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)))) .leaf) .leaf)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass310 : PLift (trees310.Evidence v310 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩⟩
lemma x310 : Dead s310 := OMA.SixtyOneDivision.end_tree v310 (addKnown x302.down (addKnown x303.down (addKnown x304.down (addKnown x305.down (addKnown x306.down (addKnown x307.down (addKnown x308.down (addKnown x309.down emptyKnown)))))))) h310.down trees310 pass310.down
def s311 : Node := ⟨[1951,71881,73327,131071,149503,2096893,12534271,16777183,2147483647],[],49039857313076335370084242029085747554165745763800842251,186,4898908381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x311 : PLift (Dead s311) := ⟨endWheel 5016478380096 [16366174207,32728305943,32732348413,48908725441,68718952447,102680748031,195634901767,261826447543,261858787327,391269803527,1047435149311,1099503239167,1254122061823,1642891968511,2094854316031,2411926126591,4189708632061] emptyKnown (by decide +kernel)⟩
def s312 : Node := ⟨[73,1951,8191,24481,71881,73327],[],38686314692057095948700447,86,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v312 : WindowCase := ⟨s312,4898908380,[131071,149503,249727,262111,524221,524287,1048447,1048573,2096893,3995647,4194271,12534271,14296903,16777183,33554167,36803071,38273023,67108351,114375223,127860223,200548351,255721471,511442941,536866807,612366631,802193407,974434753,1022757121,1073733343,1224734431,1396956031,2045763583,2147205121,2147477503,2147483647,2449165183,2740669951,2793912061,3660007423,4091543551,4710218167,4898342047],[s311]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h312 : PLift (header v312=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b312_0 : PLift (piece v312 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b312_1 : PLift (piece v312 1 1=true) := ⟨by decide +kernel⟩
lemma x312 : Dead s312 := close_halves v312 (addKnown x311.down emptyKnown) h312.down b312_0.down b312_1.down
def s313 : Node := ⟨[73,1951,4583,8191,24481,71881],[],2417927642392265751127063,82,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x313 : PLift (Dead s313) := ⟨endWheel 12534270 [131071,149503,249727,262111,293311,524221,524287,1048447,1048573,2096893,3995647,4194271] emptyKnown (by decide +kernel)⟩
def s314 : Node := ⟨[24481,73327,74167,249727,1048573,2096893,4194271,4636663],[],365375453195142279622534091157583871348460288407,159,10828381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v314 : WindowCase := ⟨s314,1859258554512,[12534271,33554167,127860223,200548351,593492863,607576063,802193407,1073733343,2045763583,2147477503,2147483647,4860608503,16366108543,43507548871,58101834463,102680748031,137437872127,155539472383,195634133983,613702976701,679985175601,687774769441,929629351423,1642891968511],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h314 : PLift (header v314=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b314_0 : PLift (piece v314 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b314_1 : PLift (piece v314 1 1=true) := ⟨by decide +kernel⟩
lemma x314 : Dead s314 := close_halves v314 emptyKnown h314.down b314_0.down b314_1.down
def s315 : Node := ⟨[24481,73327,74167,131071,524221,579583,1048573,3995647],[],5708990977255239210523638477499417941820394879,153,10828381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x315 : PLift (Dead s315) := ⟨endWheel 1186985982 [67108351,200548351,536866807,607576063,802193407] emptyKnown (by decide +kernel)⟩
def s316 : Node := ⟨[1951,24481,73327,74167,524221,579583,1048573,4194271],[],89202985076838058845962331821319224911204607,147,10828381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x316 : PLift (Dead s316) := ⟨endWheel 2147477502 [33554167,200548351,255721471,511442941,607576063,802193407,1073733343,1186985983] emptyKnown (by decide +kernel)⟩
def s317 : Node := ⟨[73,127,283,1951,8191,24481,73327],[],19343426445753733051741667,85,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x317 : PLift (Dead s317) := ⟨endWheel 10828380 [74167,131071,149503,249727,262111,524221,524287,579583,1048447,1048573,2096893,3995647,4194271,4600447,4636663,7928863,10577407] (addKnown x314 (addKnown x315.down (addKnown x316.down emptyKnown))) (by decide +kernel)⟩
def s318 : Node := ⟨[73,127,283,1951,4583,8191,24481],[],1208980640158323108488443,81,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x318 : PLift (Dead s318) := ⟨endWheel 579582 [74167,131071,149503,249727,262111,293311,524221,524287] emptyKnown (by decide +kernel)⟩
def s319 : Node := ⟨[73,1951,8191,12241,71881,73327],[],19343947475408313039011567,85,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x319 : PLift (Dead s319) := ⟨endWheel 391710 [97927,131071,149503,249727,262111] emptyKnown (by decide +kernel)⟩
def s320 : Node := ⟨[73,1951,4583,8191,12241,71881],[],1209013204955832076285543,81,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x320 : PLift (Dead s320) := ⟨endWheel 293310 [97927,131071,149503,249727,262111] emptyKnown (by decide +kernel)⟩
def s321 : Node := ⟨[73,127,283,1951,8191,12241,73327],[],9672108293062842460943987,84,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x321 : PLift (Dead s321) := ⟨endWheel 262110 [74167,97927,131071,149503,249727] emptyKnown (by decide +kernel)⟩
def s322 : Node := ⟨[73,127,283,1951,4583,8191,12241],[],604515012302521676851723,80,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x322 : PLift (Dead s322) := ⟨endWheel 262110 [74167,97927,131071,149503,249727] emptyKnown (by decide +kernel)⟩
def s323 : Node := ⟨[73,127,283,1951,4583,8191,12241],[],604515012302521676851723,80,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x323 : PLift (Dead s323) := ⟨endWheel 74166 [16381,18541,24481,71881,73327] (addKnown x179.down (addKnown x230.down (addKnown x296.down (addKnown x301 (addKnown x310 (addKnown x312 (addKnown x313.down (addKnown x317.down (addKnown x318.down (addKnown x319.down (addKnown x320.down (addKnown x321.down (addKnown x322.down emptyKnown))))))))))))) (by decide +kernel)⟩
def s324 : Node := ⟨[73,127,283,4583,6121,8191,15607],[],2418102649939881772858891,82,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v324 : WindowCase := ⟨s324,9492990,[16381,18541,71881,73327,74167,131071,149503,262111,293311,499423,524221,524287,579583,783487,1048447,1048573,1554733,2096893,2373247,4194271,4600447,4636663,4746493,9114487],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h324 : PLift (header v324=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b324_0 : PLift (piece v324 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b324_1 : PLift (piece v324 1 1=true) := ⟨by decide +kernel⟩
lemma x324 : Dead s324 := close_halves v324 emptyKnown h324.down b324_0.down b324_1.down
def s325 : Node := ⟨[73,127,283,1951,4583,6121,8191],[],302282198374620961033363,79,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x325 : PLift (Dead s325) := ⟨endWheel 131070 [16381,18541,71881,73327,74167] emptyKnown (by decide +kernel)⟩
def s326 : Node := ⟨[9343,71881,97927,131071,499423,150175231,2147483647],[],356811923439925405167158977319207253172129697,149,4710858751⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x326 : PLift (Dead s326) := ⟨endRun 2 (by decide +kernel)⟩
def s327 : Node := ⟨[15607,293311,16777183,36803071,67108351,1829863921,2147483647],[],191561942633375161269422383894499054850161345347090649,178,4710858751⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x327 : PLift (Dead s327) := ⟨endRun 2 (by decide +kernel)⟩
def s328 : Node := ⟨[127,283,4583,9343,12241,15607],[],75560672442330635607211,77,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v328 : WindowCase := ⟨s328,4710858750,[71881,73327,97927,131071,293311,391711,499423,524287,579583,783421,1048573,1566847,3109213,4194271,4600447,4636663,6267367,16777183,18771967,20751823,33292033,33554167,36803071,50138623,63926143,67108351,100278271,147214303,150175231,200555743,224402011,294428671,306151423,536866807,593492863,600702943,664056103,802224127,1073733343,1121862373,1166529607,1177714687,1186985983,1312175911,1604445943,1604452351,1759814557,1829863921,2147477503,2147483647,2261391871,2402793571,2603853001,3208880221,4261412863],[s326,s327]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h328 : PLift (header v328=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b328_0 : PLift (piece v328 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b328_1 : PLift (piece v328 1 1=true) := ⟨by decide +kernel⟩
lemma x328 : Dead s328 := close_halves v328 (addKnown x326.down (addKnown x327.down emptyKnown)) h328.down b328_0.down b328_1.down
def s329 : Node := ⟨[127,283,1951,4583,9343,12241],[],9445689237841165507123,74,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x329 : PLift (Dead s329) := ⟨endWheel 249726 [24481,71881,73327,97927,131071] emptyKnown (by decide +kernel)⟩
def s330 : Node := ⟨[73,127,283,4583,12241,15607],[],590380936347012351421,70,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x330 : PLift (Dead s330) := ⟨endWheel 97926 [18541,24481,71881,73327,74167] emptyKnown (by decide +kernel)⟩
def s331 : Node := ⟨[73,127,283,1951,4583,12241],[],73802345538093233653,67,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x331 : PLift (Dead s331) := ⟨endWheel 97926 [18541,24481,71881,73327,74167] emptyKnown (by decide +kernel)⟩
def s332 : Node := ⟨[73,127,283,4583,6121,15607],[],295214583071649587701,69,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x332 : PLift (Dead s332) := ⟨endRun 2 (by decide +kernel)⟩
def s333 : Node := ⟨[73,127,283,1951,4583,6121],[],36904187324456227693,66,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x333 : PLift (Dead s333) := ⟨endRun 2 (by decide +kernel)⟩
def s334 : Node := ⟨[127,283,3061,4583,8191,9343,15607],[],154767287760139992908077321,88,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x334 : PLift (Dead s334) := ⟨endWheel 293310 [16381,71881,73327,131071,262111] emptyKnown (by decide +kernel)⟩
def s335 : Node := ⟨[127,283,1951,3061,4583,8191,9343],[],19347150536299937602592353,85,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x335 : PLift (Dead s335) := ⟨endWheel 262110 [16381,71881,73327,131071,249727] emptyKnown (by decide +kernel)⟩
def s336 : Node := ⟨[73,127,283,3061,4583,8191,15607],[],1209248850100633574043631,81,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x336 : PLift (Dead s336) := ⟨endWheel 131070 [16381,18541,71881,73327,74167] emptyKnown (by decide +kernel)⟩
def s337 : Node := ⟨[73,127,283,1951,3061,4583,8191],[],151165791410670603124183,78,16381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x337 : PLift (Dead s337) := ⟨endRun 3 (by decide +kernel)⟩
def s338 : Node := ⟨[73,127,283,1951,3061,4583],[],18455108217637724713,65,4584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x338 : PLift (Dead s338) := ⟨endWheel 16380 [6121,8191,9343,12241,15607] (addKnown x6.down (addKnown x170.down (addKnown x323.down (addKnown x324 (addKnown x325.down (addKnown x328 (addKnown x329.down (addKnown x330.down (addKnown x331.down (addKnown x332.down (addKnown x333.down (addKnown x334.down (addKnown x335.down (addKnown x336.down (addKnown x337.down emptyKnown))))))))))))))) (by decide +kernel)⟩
def s1208 : Node := ⟨[73,127,191,283,1951,6121,6143],[],9447995361601507720523,74,6144⟩
def s1209 : Node := ⟨[127,191,1951,6791,9343,131071,2096893,12534271],[],2658456284807538093005171694402342731,122,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1209 : PLift (Dead s1209) := ⟨endWheel 306151422 [33292033,67108351,99356671,189301627,255721471] emptyKnown (by decide +kernel)⟩
def s1210 : Node := ⟨[127,9343,24481,131071,1048447,2594161,3995647],[],10633824298348384895631147124942579823,124,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1210 : PLift (Dead s1210) := ⟨endWheel 4260888606 [33292033,67108351,200548351,306151423,536866807,802193407,2147483647,4059577351] emptyKnown (by decide +kernel)⟩
def s1211 : Node := ⟨[127,1951,9343,24481,1048447,2594161,4194271],[],166153506630928421934186003832677359,118,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1211 : PLift (Dead s1211) := ⟨endWheel 32732348412 [33554167,200548351,255721471,306151423,511442941,802193407,1073733343,2147483647,4091543551,4260888607,4261412863,8522758417,8588877823,9720307711,10122416221,16366174207,29276925823] emptyKnown (by decide +kernel)⟩
def s1212 : Node := ⟨[127,191,6791,9343,1048447,3995647,4194271,12534271],[],87112294512925992179706201828042582564953,137,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1212 : PLift (Dead s1212) := ⟨endRun 3 (by decide +kernel)⟩
def s1213 : Node := ⟨[6121,6791,9343,16381,388111,499423,524287],[],166153530083916026404797190678002451,118,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1213 : PLift (Dead s1213) := ⟨endWheel 2147483646 [12535807,16777183,33548287,63926143,198712831,306151423,397425661,794851327] emptyKnown (by decide +kernel)⟩
def s1214 : Node := ⟨[15607,16381,74167,97927,2594161,4194271],[],5192297167237933479904341489992501,113,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1214 : PLift (Dead s1214) := ⟨endWheel 2147483646 [33548287,33554167,50138623,607576063,1073733343] emptyKnown (by decide +kernel)⟩
def s1215 : Node := ⟨[6791,16381,97927,131071,149503,388111,499423,1048573],[],11150373018838139499807834447922736362782793,144,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1215 : WindowCase := ⟨s1215,274825478460,[33548287,50138623,63926143,67108351,198712831,397425661,536866807,794851327,2147477503,2147483647,4294148101,8182546303,12715292581,12717621247,25430585161,25435242493,28483518463,54265305487,64977591871,68718952447,137412739231,168682355263,203444681311,205367803903],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1215 : PLift (header v1215=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1215_0 : PLift (piece v1215 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1215_1 : PLift (piece v1215 1 1=true) := ⟨by decide +kernel⟩
lemma x1215 : Dead s1215 := close_halves v1215 emptyKnown h1215.down b1215_0.down b1215_1.down
def s1216 : Node := ⟨[6791,16381,97927,149503,499423,524287,4194271,6209773],[],2854496155484730022798110575629767881526122281,152,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1216 : PLift (Dead s1216) := ⟨endWheel 1073733342 [16777183,33548287,33554167,50138623,63926143] emptyKnown (by decide +kernel)⟩
def s1217 : Node := ⟨[16381,24481,2594161,3995647,4746493],[],5070602558771548294861737808487,103,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1217 : PLift (Dead s1217) := ⟨endWheel 77766541182 [33548287,200548351,607551103,802193407,2147483647] emptyKnown (by decide +kernel)⟩
def s1218 : Node := ⟨[73,127,191,1951,6121,6791],[],36906805068503285897,66,6792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1218 : WindowCase := ⟨s1218,12535806,[8191,9343,12241,15607,16381,18541,24481,74167,97927,131071,149503,223087,249727,262111,388111,391711,499423,524221,524287,776221,783421,783487,892351,1048447,1048573,1554733,1566847,2096893,2373247,2594161,3104887,3109213,3995647,4194271,4746493,6209773,6267367,7928863,9114487,9492991,10828381,12534271],[s1209,s1210,s1211,s1212,s1213,s1214,s1215,s1216,s1217]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1218 : PLift (header v1218=true) := ⟨by decide +kernel⟩
private def trees1218 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1218 : PLift (trees1218.Evidence v1218 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩
lemma x1218 : Dead s1218 := OMA.SixtyOneDivision.end_tree v1218 (addKnown x1209.down (addKnown x1210.down (addKnown x1211.down (addKnown x1212.down (addKnown x1213.down (addKnown x1214.down (addKnown x1215 (addKnown x1216.down (addKnown x1217.down emptyKnown))))))))) h1218.down trees1218 pass1218.down
def s1219 : Node := ⟨[127,283,9343,15607,16381,24481,36671],[],19807121990295699273331055047,95,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1219 : WindowCase := ⟨s1219,9720307710,[499423,524287,579583,1048573,4600447,4636663,12534271,16777183,18628867,33548287,41511571,63926143,66572383,147214303,200548351,294428671,306151423,593492863,600817663,802193407,886799743,1121862373,1166529607,1177499041,1177714687,1186985983,1312175911,2147477503,2147483647,2261391871,2289297187,2354998081,2603853001,4261412863,4578594373,4709996167,4710858751,4731732217,4806541303,7094397943,8182546303,9421717471],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1219 : PLift (header v1219=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1219_0 : PLift (piece v1219 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1219_1 : PLift (piece v1219 1 1=true) := ⟨by decide +kernel⟩
lemma x1219 : Dead s1219 := close_halves v1219 emptyKnown h1219.down b1219_0.down b1219_1.down
def s1220 : Node := ⟨[191,283,9343,15607,16381,24481,48767],[],39614511919295003860533939527,96,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1220 : WindowCase := ⟨s1220,10497405030,[131071,216211,499423,524287,579583,1048573,1729687,3121087,3459373,4194271,4636663,12534271,16777183,18628993,27675007,33548287,33554167,47694991,55204243,55350013,55350271,63926143,67108351,200548351,306151423,441633943,442802167,489501703,536866807,593492863,802193407,886799743,979002841,1073733343,1166529607,1186985983,1312175911,1526239711,2147477503,2147483647,2261391871,2642963263,3052479487,3204439087,3541768771,3916011367,3916013623,4294148101,6104946751,6417498301,7094397943,7832022733,7832027263,8080274863,8182546303],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1220 : PLift (header v1220=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1220_0 : PLift (piece v1220 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1220_1 : PLift (piece v1220 1 1=true) := ⟨by decide +kernel⟩
lemma x1220 : Dead s1220 := close_halves v1220 emptyKnown h1220.down b1220_0.down b1220_1.down
def s1221 : Node := ⟨[191,9343,15607,24481,71881,131071,393143],[],649041840133715026754605742236871,110,393144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1221 : PLift (Dead s1221) := ⟨endWheel 16777182 [499423,524287,1048573,4194271,12534271] emptyKnown (by decide +kernel)⟩
def s1222 : Node := ⟨[191,9343,16381,24481,71881,131071,499423,524287],[1],1361137533725167370696496802059021502353,131,524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1222 : PLift (Dead s1222) := ⟨endRun 3 (by decide +kernel)⟩
def s1223 : Node := ⟨[191,9343,16381,24481,71881,131071,499423,786431],[],680569199557377988585270202859679487963,130,786432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1223 : PLift (Dead s1223) := ⟨endRun 1 (by decide +kernel)⟩
def s1224 : Node := ⟨[191,9343,16381,24481,131071,499423,862571],[],10384663024079727915099301636801343,114,862572⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1224 : PLift (Dead s1224) := ⟨endRun 1 (by decide +kernel)⟩
def s1225 : Node := ⟨[191,16381,24481,71881,131071,499423,896927],[],83077307881840837472685460292107397,117,896928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1225 : PLift (Dead s1225) := ⟨endRun 1 (by decide +kernel)⟩
def s1226 : Node := ⟨[191,9343,16381,24481,71881,131071,499423],[1],2596168765819422130810981012420719,112,499424⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1226 : PLift (Dead s1226) := ⟨endNode [524287,786431,862571,896927] (addKnown x1222.down (addKnown x1223.down (addKnown x1224.down (addKnown x1225.down emptyKnown)))) (by decide +kernel) (by decide +kernel)⟩
def s1227 : Node := ⟨[191,9343,15607,16381,24481,71881,131071,524287],[1],42535633098292804204972990009941769977,126,524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1227 : PLift (Dead s1227) := ⟨endRun 3 (by decide +kernel)⟩
def s1228 : Node := ⟨[191,9343,15607,16381,24481,71881,131071,786431],[],21267830070885798747455187398319696467,125,786432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1228 : PLift (Dead s1228) := ⟨endRun 1 (by decide +kernel)⟩
def s1229 : Node := ⟨[191,9343,15607,16381,24481,131071,862571],[],324521369293789660410022767564887,109,862572⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1229 : PLift (Dead s1229) := ⟨endRun 1 (by decide +kernel)⟩
def s1230 : Node := ⟨[191,15607,16381,24481,71881,131071,896927],[],2596171069638142317106344679317773,112,896928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1230 : PLift (Dead s1230) := ⟨endRun 1 (by decide +kernel)⟩
def s1231 : Node := ⟨[191,9343,15607,16381,24481,71881,131071],[1],81130436379869812154360092868871,107,131072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1231 : PLift (Dead s1231) := ⟨endNode [393143,499423,524287,786431,862571,896927] (addKnown x1221.down (addKnown x1226.down (addKnown x1227.down (addKnown x1228.down (addKnown x1229.down (addKnown x1230.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s1232 : Node := ⟨[191,9343,15607,24481,71881,393143],[],4951834045164186027073919801,93,393144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1232 : PLift (Dead s1232) := ⟨endWide (by decide +kernel)⟩
def s1233 : Node := ⟨[191,9343,16381,24481,71881,499423],[1],19807346902208895414019737489,95,499424⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1233 : PLift (Dead s1233) := ⟨endRun 3 (by decide +kernel)⟩
def s1234 : Node := ⟨[191,9343,15607,16381,24481,71881,524287],[1],324523602461969499011779798810887,109,524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1234 : PLift (Dead s1234) := ⟨endRun 1 (by decide +kernel)⟩
def s1235 : Node := ⟨[191,9343,15607,16381,24481,71881,786431],[],162261904394456430083353200924077,108,786432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1235 : PLift (Dead s1235) := ⟨endRun 1 (by decide +kernel)⟩
def s1236 : Node := ⟨[191,9343,15607,16381,24481,862571],[],2475920449937741074761181097,92,862572⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1236 : PLift (Dead s1236) := ⟨endRun 1 (by decide +kernel)⟩
def s1237 : Node := ⟨[191,15607,16381,24481,71881,896927],[],19807364479084941116695109363,95,896928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1237 : PLift (Dead s1237) := ⟨endRun 1 (by decide +kernel)⟩
def s1238 : Node := ⟨[191,9343,15607,16381,24481,71881],[1],618980830083464779809111801,90,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1238 : PLift (Dead s1238) := ⟨endNode [131071,393143,499423,524287,786431,862571,896927] (addKnown x1231.down (addKnown x1232.down (addKnown x1233.down (addKnown x1234.down (addKnown x1235.down (addKnown x1236.down (addKnown x1237.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s1239 : Node := ⟨[191,283,9343,15607,16381,24481,131071,195071],[],20769574182706122192113721671070521,115,195072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1239 : PLift (Dead s1239) := ⟨endWheel 1729686 [216211,499423,524287,579583,1048573] emptyKnown (by decide +kernel)⟩
def s1240 : Node := ⟨[127,9343,15607,24481,131071,216211,393143],[],1298095735216977928070928739851997,111,393144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1240 : PLift (Dead s1240) := ⟨endWide (by decide +kernel)⟩
def s1241 : Node := ⟨[127,9343,16381,24481,131071,216211,499423],[1],5192385751463136749740475877482133,113,499424⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1241 : PLift (Dead s1241) := ⟨endRun 3 (by decide +kernel)⟩
def s1242 : Node := ⟨[127,9343,15607,16381,24481,131071,216211,524287],[1],85072056230261836715518232771865239139,127,524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1242 : PLift (Dead s1242) := ⟨endRun 1 (by decide +kernel)⟩
def s1243 : Node := ⟨[9343,15607,16381,24481,131071,216211,780287],[],332312927601369892366517269394541919,119,780288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1243 : PLift (Dead s1243) := ⟨endRun 1 (by decide +kernel)⟩
def s1244 : Node := ⟨[127,9343,15607,16381,24481,131071,216211,786431],[],42536055158860857068756691988046465569,126,786432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1244 : PLift (Dead s1244) := ⟨endRun 1 (by decide +kernel)⟩
def s1245 : Node := ⟨[127,15607,16381,24481,131071,216211,896927],[],5192390359143366996145151913850111,113,896928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1245 : PLift (Dead s1245) := ⟨endRun 1 (by decide +kernel)⟩
def s1246 : Node := ⟨[127,9343,15607,16381,24481,131071,216211],[1],162262379632265985453612683075997,108,216212⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1246 : PLift (Dead s1246) := ⟨endNode [393143,499423,524287,780287,786431,896927] (addKnown x1240.down (addKnown x1241.down (addKnown x1242.down (addKnown x1243.down (addKnown x1244.down (addKnown x1245.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s1247 : Node := ⟨[283,9343,15607,24481,131071,388111,393143],[],5192393577588101013367583125918213,113,393144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1247 : PLift (Dead s1247) := ⟨endWide (by decide +kernel)⟩
def s1248 : Node := ⟨[283,9343,16381,24481,131071,388111,499423,524287],[1],10889223700697960339960790628091752073859,134,524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1248 : PLift (Dead s1248) := ⟨endRun 4 (by decide +kernel)⟩
def s1249 : Node := ⟨[9343,16381,24481,131071,388111,499423,579583],[1],42536037821283302515320435852783043257,126,579584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1249 : PLift (Dead s1249) := ⟨endRun 1 (by decide +kernel)⟩
def s1250 : Node := ⟨[283,9343,16381,24481,131071,499423,776221],[1],41539117590962571823475931778253127,116,776222⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1250 : PLift (Dead s1250) := ⟨endRun 1 (by decide +kernel)⟩
def s1251 : Node := ⟨[283,9343,16381,24481,131071,388111,499423,786431],[],5444615311946572296036143393752419746689,133,786432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1251 : PLift (Dead s1251) := ⟨endRun 1 (by decide +kernel)⟩
def s1252 : Node := ⟨[283,16381,24481,131071,388111,499423,896927],[],664625996684757958676632120545855391,120,896928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1252 : PLift (Dead s1252) := ⟨endRun 1 (by decide +kernel)⟩
def s1253 : Node := ⟨[283,9343,16381,24481,131071,388111,499423],[1],20769585552756334488478239262258557,115,499424⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1253 : PLift (Dead s1253) := ⟨endNode [524287,579583,776221,786431,896927] (addKnown x1248.down (addKnown x1249.down (addKnown x1250.down (addKnown x1251.down (addKnown x1252.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s1254 : Node := ⟨[283,9343,15607,16381,24481,131071,388111,524287],[1],340288922009585195366989624692150691131,129,524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1254 : PLift (Dead s1254) := ⟨endRun 2 (by decide +kernel)⟩
def s1255 : Node := ⟨[9343,15607,16381,24481,131071,388111,579583],[1],1329253843488923222111528788931196513,121,579584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1255 : PLift (Dead s1255) := ⟨endRun 1 (by decide +kernel)⟩
def s1256 : Node := ⟨[283,9343,15607,16381,24481,131071,776221],[1],1298100023911900049555164394237343,111,776222⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1256 : PLift (Dead s1256) := ⟨endRun 1 (by decide +kernel)⟩
def s1257 : Node := ⟨[283,9343,15607,16381,24481,131071,388111,786431],[],170144569179933951428420577238721514601,128,786432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1257 : PLift (Dead s1257) := ⟨endRun 1 (by decide +kernel)⟩
def s1258 : Node := ⟨[283,15607,16381,24481,131071,388111,896927],[],20769603983515011245109251086472119,115,896928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1258 : PLift (Dead s1258) := ⟨endRun 1 (by decide +kernel)⟩
def s1259 : Node := ⟨[283,9343,15607,16381,24481,131071,388111],[1],649050848122469554589355877014213,110,388112⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1259 : PLift (Dead s1259) := ⟨endNode [393143,499423,524287,579583,776221,786431,896927] (addKnown x1247.down (addKnown x1253.down (addKnown x1254.down (addKnown x1255.down (addKnown x1256.down (addKnown x1257.down (addKnown x1258.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s1260 : Node := ⟨[127,191,283,9343,15607,24481,131071,393143],[],324525434763648972281789137348331,109,393144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1260 : PLift (Dead s1260) := ⟨endWide (by decide +kernel)⟩
def s1261 : Node := ⟨[127,191,283,9343,16381,24481,131071,499423,524287],[1],680578234855055445391727877503141189133,130,524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1261 : PLift (Dead s1261) := ⟨endRun 3 (by decide +kernel)⟩
def s1262 : Node := ⟨[127,191,9343,16381,24481,131071,499423,579583],[1],2658509213680800258467623469783021559,122,579584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1262 : PLift (Dead s1262) := ⟨endRun 2 (by decide +kernel)⟩
def s1263 : Node := ⟨[283,9343,16381,24481,131071,499423,582167],[],10384801695469850103152544088839943,114,582168⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1263 : PLift (Dead s1263) := ⟨endRun 1 (by decide +kernel)⟩
def s1264 : Node := ⟨[191,283,9343,16381,24481,131071,499423,780287],[],2658510393522200398065796466245411793,122,780288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1264 : PLift (Dead s1264) := ⟨endRun 1 (by decide +kernel)⟩
def s1265 : Node := ⟨[127,191,283,9343,16381,24481,131071,499423,786431],[],340289333777934673804526875822258183343,129,786432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1265 : PLift (Dead s1265) := ⟨endRun 1 (by decide +kernel)⟩
def s1266 : Node := ⟨[191,9343,16381,24481,131071,499423,862583],[],10384807494455255212834770591379739,114,862584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1266 : PLift (Dead s1266) := ⟨endRun 1 (by decide +kernel)⟩
def s1267 : Node := ⟨[127,191,283,16381,24481,131071,499423,896927],[],41539231821778238193761746892205617,116,896928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1267 : PLift (Dead s1267) := ⟨endRun 1 (by decide +kernel)⟩
def s1268 : Node := ⟨[127,191,283,9343,16381,24481,131071,499423],[1],1298102441706651977622424125532659,111,499424⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1268 : PLift (Dead s1268) := ⟨endNode [524287,579583,582167,780287,786431,862583,896927] (addKnown x1261.down (addKnown x1262.down (addKnown x1263.down (addKnown x1264.down (addKnown x1265.down (addKnown x1266.down (addKnown x1267.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s1269 : Node := ⟨[127,191,283,9343,15607,16381,24481,131071,524287],[1],21268112424503577801240024957183638997,125,524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1269 : PLift (Dead s1269) := ⟨endRun 3 (by decide +kernel)⟩
def s1270 : Node := ⟨[127,191,9343,15607,16381,24481,131071,579583],[1],83078579276317369512225507221140431,117,579584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1270 : PLift (Dead s1270) := ⟨endRun 1 (by decide +kernel)⟩
def s1271 : Node := ⟨[283,9343,15607,16381,24481,131071,582167],[],324525702783407953898602498472287,109,582168⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1271 : PLift (Dead s1271) := ⟨endRun 1 (by decide +kernel)⟩
def s1272 : Node := ⟨[191,283,9343,15607,16381,24481,131071,780287],[],83078616146434949156552432404378937,117,780288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1272 : PLift (Dead s1272) := ⟨endRun 1 (by decide +kernel)⟩
def s1273 : Node := ⟨[127,191,283,9343,15607,16381,24481,131071,786431],[],10634062973215543645501410529667202887,124,786432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1273 : PLift (Dead s1273) := ⟨endRun 1 (by decide +kernel)⟩
def s1274 : Node := ⟨[191,9343,15607,16381,24481,131071,862583],[],324525884002064718899034014492051,109,862584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1274 : PLift (Dead s1274) := ⟨endRun 1 (by decide +kernel)⟩
def s1275 : Node := ⟨[127,191,283,15607,16381,24481,131071,896927],[],1298103593632037298021996551513753,111,896928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1275 : PLift (Dead s1275) := ⟨endRun 1 (by decide +kernel)⟩
def s1276 : Node := ⟨[127,191,283,9343,15607,16381,24481,131071],[1],40565782528469288388306452300331,106,131072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1276 : PLift (Dead s1276) := ⟨endNode [195071,216211,388111,393143,499423,524287,579583,582167,780287,786431,862583,896927] (addKnown x1239.down (addKnown x1246.down (addKnown x1259.down (addKnown x1260.down (addKnown x1268.down (addKnown x1269.down (addKnown x1270.down (addKnown x1271.down (addKnown x1272.down (addKnown x1273.down (addKnown x1274.down (addKnown x1275.down emptyKnown)))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s1277 : Node := ⟨[191,283,9343,15607,16381,24481,195071],[],158460484643484235201636682951,98,195072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1277 : PLift (Dead s1277) := ⟨endWheel 1729686 [216211,499423,524287,579583,1048573] emptyKnown (by decide +kernel)⟩
def s1278 : Node := ⟨[127,9343,15607,16381,24481,216211],[1],1237973156779653664453713507,91,216212⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1278 : PLift (Dead s1278) := ⟨endRun 2 (by decide +kernel)⟩
def s1279 : Node := ⟨[283,9343,15607,16381,24481,388111],[1],4951902771188665338552051003,93,388112⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1279 : PLift (Dead s1279) := ⟨endRun 1 (by decide +kernel)⟩
def s1280 : Node := ⟨[127,191,283,9343,15607,24481,393143],[],2475951467247895966932343061,92,393144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1280 : PLift (Dead s1280) := ⟨endRun 1 (by decide +kernel)⟩
def s1281 : Node := ⟨[127,191,283,9343,16381,24481,499423],[1],9903811229842238005526959629,94,499424⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1281 : PLift (Dead s1281) := ⟨endRun 1 (by decide +kernel)⟩
def s1282 : Node := ⟨[127,191,283,9343,15607,16381,24481,524287],[1],162264058598039061281595661566507,108,524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1282 : PLift (Dead s1282) := ⟨endRun 1 (by decide +kernel)⟩
def s1283 : Node := ⟨[127,191,9343,15607,16381,24481,579583],[1],633844094241421592207471578161,100,579584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1283 : PLift (Dead s1283) := ⟨endRun 1 (by decide +kernel)⟩
def s1284 : Node := ⟨[283,9343,15607,16381,24481,582167],[],2475953512091980330497230497,92,582168⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1284 : PLift (Dead s1284) := ⟨endRun 1 (by decide +kernel)⟩
def s1285 : Node := ⟨[127,191,283,9343,15607,16381,24481],[1],309494720635909456617455061,89,24482⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1285 : PLift (Dead s1285) := ⟨endNode [36671,48767,71881,131071,195071,216211,388111,393143,499423,524287,579583,582167] (addKnown x1219 (addKnown x1220 (addKnown x1238.down (addKnown x1276.down (addKnown x1277.down (addKnown x1278.down (addKnown x1279.down (addKnown x1280.down (addKnown x1281.down (addKnown x1282.down (addKnown x1283.down (addKnown x1284.down emptyKnown)))))))))))) (by decide +kernel) (by decide +kernel)⟩
def s1286 : Node := ⟨[127,283,9343,12241,15607,16381,36671],[],9903965535852687994969382167,94,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1286 : PLift (Dead s1286) := ⟨endWheel 16777182 [71881,97927,131071,146683,391711,499423,524287,579583,783421,1048573,1173463,1566847,3109213,4194271,4600447,4636663,6267367] emptyKnown (by decide +kernel)⟩
def s1287 : Node := ⟨[191,283,9343,12241,15607,16381,48767],[],19808065046529559342216247447,95,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1287 : PLift (Dead s1287) := ⟨endWheel 524286 [97927,131071,216211,391711,499423] emptyKnown (by decide +kernel)⟩
def s1288 : Node := ⟨[191,9343,12241,15607,16381,71881],[1],309503057107621925968846761,89,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1288 : PLift (Dead s1288) := ⟨endRun 3 (by decide +kernel)⟩
def s1289 : Node := ⟨[127,191,283,9343,15607,16381,97927],[1],1238016809268931226591132787,91,97928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1289 : PLift (Dead s1289) := ⟨endRun 4 (by decide +kernel)⟩
def s1290 : Node := ⟨[127,191,283,9343,12241,15607,16381,131071],[1],20283719779869799402036652204091,105,131072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1290 : PLift (Dead s1290) := ⟨endRun 2 (by decide +kernel)⟩
def s1291 : Node := ⟨[127,191,283,9343,15607,16381,146891],[],619010511674759691080083757,90,146892⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1291 : PLift (Dead s1291) := ⟨endRun 1 (by decide +kernel)⟩
def s1292 : Node := ⟨[191,283,9343,12241,15607,16381,195071],[],79233478719042952620531621911,97,195072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1292 : PLift (Dead s1292) := ⟨endRun 1 (by decide +kernel)⟩
def s1293 : Node := ⟨[127,9343,12241,15607,16381,216211],[1],619011862756412748930922227,90,216212⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1293 : PLift (Dead s1293) := ⟨endRun 1 (by decide +kernel)⟩
def s1294 : Node := ⟨[127,191,283,9343,12241,15607,16381],[1],154753681438836961662279621,88,16382⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1294 : PLift (Dead s1294) := ⟨endNode [24481,36671,48767,71881,97927,131071,146891,195071,216211] (addKnown x1285.down (addKnown x1286.down (addKnown x1287.down (addKnown x1288.down (addKnown x1289.down (addKnown x1290.down (addKnown x1291.down (addKnown x1292.down (addKnown x1293.down emptyKnown))))))))) (by decide +kernel) (by decide +kernel)⟩
def s1295 : Node := ⟨[127,283,8191,9343,15607,24481,36671],[],9904165571241808970627841517,94,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1295 : PLift (Dead s1295) := ⟨endWheel 524220 [71881,131071,146683,262111,499423] emptyKnown (by decide +kernel)⟩
def s1296 : Node := ⟨[191,283,8191,9343,15607,24481,48767],[],19808465120013758416557810797,95,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1296 : PLift (Dead s1296) := ⟨endWide (by decide +kernel)⟩
def s1297 : Node := ⟨[191,8191,9343,15607,24481,71881],[1],309509308297030707003017811,89,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1297 : PLift (Dead s1297) := ⟨endRun 2 (by decide +kernel)⟩
def s1298 : Node := ⟨[127,191,283,8191,9343,15607,24481,131071],[1],20284129460392646431146947731641,105,131072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1298 : PLift (Dead s1298) := ⟨endRun 1 (by decide +kernel)⟩
def s1299 : Node := ⟨[191,283,8191,9343,15607,24481,195071],[],79235079037591073227312500461,97,195072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1299 : PLift (Dead s1299) := ⟨endRun 1 (by decide +kernel)⟩
def s1300 : Node := ⟨[127,191,283,9343,15607,24481,196583],[],1238048158776814372550091941,91,196584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1300 : PLift (Dead s1300) := ⟨endRun 1 (by decide +kernel)⟩
def s1301 : Node := ⟨[127,8191,9343,15607,24481,216211],[1],619024365251336497499564577,90,216212⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1301 : PLift (Dead s1301) := ⟨endRun 1 (by decide +kernel)⟩
def s1302 : Node := ⟨[127,191,283,8191,9343,15607,24481],[1],154756807077024257319673671,88,24482⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1302 : PLift (Dead s1302) := ⟨endNode [36671,48767,71881,131071,195071,196583,216211] (addKnown x1295.down (addKnown x1296.down (addKnown x1297.down (addKnown x1298.down (addKnown x1299.down (addKnown x1300.down (addKnown x1301.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s1303 : Node := ⟨[127,283,8191,9343,12241,15607,36671],[],4952285068321187190451999837,93,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1303 : PLift (Dead s1303) := ⟨endWheel 391710 [71881,97927,131071,146683,262111] emptyKnown (by decide +kernel)⟩
def s1304 : Node := ⟨[191,283,8191,9343,12241,15607,48767],[],9904637128143802000616157917,94,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1304 : PLift (Dead s1304) := ⟨endWide (by decide +kernel)⟩
def s1305 : Node := ⟨[191,8191,9343,12241,15607,71881],[1],154760975567336010964582371,88,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1305 : PLift (Dead s1305) := ⟨endRun 1 (by decide +kernel)⟩
def s1306 : Node := ⟨[127,191,283,8191,9343,15607,97927],[1],619046192828387502411816657,90,97928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1306 : PLift (Dead s1306) := ⟨endRun 1 (by decide +kernel)⟩
def s1307 : Node := ⟨[127,191,283,8191,9343,12241,15607,131071],[1],10142479013302821982912045553001,104,131072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1307 : PLift (Dead s1307) := ⟨endRun 1 (by decide +kernel)⟩
def s1308 : Node := ⟨[127,191,283,8191,9343,15607,146891],[],309524149998654333046637327,89,146892⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1308 : PLift (Dead s1308) := ⟨endRun 1 (by decide +kernel)⟩
def s1309 : Node := ⟨[127,191,283,8191,9343,12241,15607],[1],77381564291893874182023831,87,15608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1309 : PLift (Dead s1309) := ⟨endNode [16381,24481,36671,48767,71881,97927,131071,146891] (addKnown x1294.down (addKnown x1302.down (addKnown x1303.down (addKnown x1304.down (addKnown x1305.down (addKnown x1306.down (addKnown x1307.down (addKnown x1308.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s1310 : Node := ⟨[127,283,1951,9343,16381,24481,36671],[],2476048888515852456094629871,92,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1310 : PLift (Dead s1310) := ⟨endWheel 579582 [71881,131071,146683,249727,524287] emptyKnown (by decide +kernel)⟩
def s1311 : Node := ⟨[191,283,1951,9343,16381,24481,48767],[],4952131271515637376299206511,93,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1311 : PLift (Dead s1311) := ⟨endWide (by decide +kernel)⟩
def s1312 : Node := ⟨[191,1951,9343,16381,24481,71881],[1],77377561318180289960118993,87,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1312 : PLift (Dead s1312) := ⟨endRun 2 (by decide +kernel)⟩
def s1313 : Node := ⟨[127,191,283,1951,9343,16381,24481,131071],[1],5071047716604317398961100047283,103,131072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1313 : PLift (Dead s1313) := ⟨endRun 1 (by decide +kernel)⟩
def s1314 : Node := ⟨[191,283,1951,9343,16381,24481,195071],[],19808829726368792393053960943,95,195072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1314 : PLift (Dead s1314) := ⟨endRun 1 (by decide +kernel)⟩
def s1315 : Node := ⟨[127,191,283,1951,9343,16381,24481],[1],38689318892846757856132173,86,24482⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1315 : PLift (Dead s1315) := ⟨endNode [36671,48767,71881,131071,195071] (addKnown x1310.down (addKnown x1311.down (addKnown x1312.down (addKnown x1313.down (addKnown x1314.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s1316 : Node := ⟨[127,283,1951,9343,12241,16381,36671],[],1238075015086089208572132031,91,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1316 : PLift (Dead s1316) := ⟨endWheel 391710 [71881,97927,131071,146683,249727] emptyKnown (by decide +kernel)⟩
def s1317 : Node := ⟨[191,283,1951,9343,12241,16381,48767],[],2476166778098236065654123071,92,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1317 : PLift (Dead s1317) := ⟨endWide (by decide +kernel)⟩
def s1318 : Node := ⟨[191,1951,9343,12241,16381,71881],[1],38690361018579507757110273,86,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1318 : PLift (Dead s1318) := ⟨endRun 1 (by decide +kernel)⟩
def s1319 : Node := ⟨[127,191,283,1951,9343,16381,97927],[1],154762016715812444613269691,88,97928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1319 : PLift (Dead s1319) := ⟨endRun 1 (by decide +kernel)⟩
def s1320 : Node := ⟨[127,191,283,1951,9343,12241,16381,131071],[1],2535627429392322588157461936963,102,131072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1320 : PLift (Dead s1320) := ⟨endRun 1 (by decide +kernel)⟩
def s1321 : Node := ⟨[127,191,283,1951,9343,12241,16381],[1],19345449637160947792856253,85,16382⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1321 : PLift (Dead s1321) := ⟨endNode [24481,36671,48767,71881,97927,131071] (addKnown x1315.down (addKnown x1316.down (addKnown x1317.down (addKnown x1318.down (addKnown x1319.down (addKnown x1320.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s1322 : Node := ⟨[127,191,283,1951,8191,9343,24481],[1],19345840366968304352577903,85,24482⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1322 : PLift (Dead s1322) := ⟨endRun 3 (by decide +kernel)⟩
def s1323 : Node := ⟨[127,283,1951,8191,9343,12241,36671],[],619075297513592375765480341,90,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1323 : PLift (Dead s1323) := ⟨endWide (by decide +kernel)⟩
def s1324 : Node := ⟨[191,283,1951,8191,9343,12241,48767],[],1238158969501413321150901781,91,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1324 : PLift (Dead s1324) := ⟨endRun 1 (by decide +kernel)⟩
def s1325 : Node := ⟨[191,1951,8191,9343,12241,71881],[1],19346361461643657166137003,85,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1325 : PLift (Dead s1325) := ⟨endRun 1 (by decide +kernel)⟩
def s1326 : Node := ⟨[127,191,283,1951,8191,9343,97927],[1],77385732184800667470074601,87,97928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1326 : PLift (Dead s1326) := ⟨endRun 1 (by decide +kernel)⟩
def s1327 : Node := ⟨[127,191,283,1951,8191,9343,12241],[1],9673315302972060519582783,84,12242⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1327 : PLift (Dead s1327) := ⟨endNode [15607,16381,24481,36671,48767,71881,97927] (addKnown x1309.down (addKnown x1321.down (addKnown x1322.down (addKnown x1323.down (addKnown x1324.down (addKnown x1325.down (addKnown x1326.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s1328 : Node := ⟨[127,191,283,6121,8191,9343,15607],[1],38693942899328682613198911,86,15608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1328 : PLift (Dead s1328) := ⟨endRun 4 (by decide +kernel)⟩
def s1329 : Node := ⟨[127,191,283,1951,6121,9343,16381],[1],9673515009318042761218293,84,16382⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1329 : PLift (Dead s1329) := ⟨endRun 2 (by decide +kernel)⟩
def s1330 : Node := ⟨[127,283,1951,6121,8191,9343,36671],[],309562935714459515730782221,89,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1330 : PLift (Dead s1330) := ⟨endRun 1 (by decide +kernel)⟩
def s1331 : Node := ⟨[191,283,1951,6121,8191,9343,48767],[],619130059008099905135582861,90,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1331 : PLift (Dead s1331) := ⟨endRun 1 (by decide +kernel)⟩
def s1332 : Node := ⟨[127,191,283,1951,6121,8191,9343],[1],4837052770973938603085223,83,9344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1332 : PLift (Dead s1332) := ⟨endNode [12241,15607,16381,36671,48767] (addKnown x1327.down (addKnown x1328.down (addKnown x1329.down (addKnown x1330.down (addKnown x1331.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s1333 : Node := ⟨[191,283,12241,15607,16381,18541],[1],2418154656656906898322401,82,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1333 : PLift (Dead s1333) := ⟨endRun 5 (by decide +kernel)⟩
def s1334 : Node := ⟨[73,127,191,283,15607,16381,24481],[1],2418186300590965464312771,82,24482⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1334 : PLift (Dead s1334) := ⟨endRun 3 (by decide +kernel)⟩
def s1335 : Node := ⟨[127,191,283,12241,15607,16381,28031],[],154764723836456486936935319,88,28032⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1335 : PLift (Dead s1335) := ⟨endWide (by decide +kernel)⟩
def s1336 : Node := ⟨[73,127,283,12241,15607,16381,36671],[],77383012321229393517367537,87,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1336 : PLift (Dead s1336) := ⟨endWide (by decide +kernel)⟩
def s1337 : Node := ⟨[73,191,283,12241,15607,16381,48767],[],154767071432800795459893617,88,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1337 : PLift (Dead s1337) := ⟨endRun 1 (by decide +kernel)⟩
def s1338 : Node := ⟨[73,191,12241,15607,16381,71881],[1],2418251436247072738491471,82,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1338 : PLift (Dead s1338) := ⟨endRun 1 (by decide +kernel)⟩
def s1339 : Node := ⟨[191,283,12241,15607,16381,74167],[1],9673009892685012347115987,84,74168⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1339 : PLift (Dead s1339) := ⟨endRun 1 (by decide +kernel)⟩
def s1340 : Node := ⟨[73,127,191,283,15607,16381,97927],[1],9673041536619070913106357,84,97928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1340 : PLift (Dead s1340) := ⟨endRun 1 (by decide +kernel)⟩
def s1341 : Node := ⟨[73,127,191,283,12241,15607,16381],[1],1209142539338017574798931,81,16382⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1341 : PLift (Dead s1341) := ⟨endNode [18541,24481,28031,36671,48767,71881,74167,97927] (addKnown x1333.down (addKnown x1334.down (addKnown x1335.down (addKnown x1336.down (addKnown x1337.down (addKnown x1338.down (addKnown x1339.down (addKnown x1340.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s1342 : Node := ⟨[191,283,8191,12241,15607,18541],[1],1209151138067073097134411,81,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1342 : PLift (Dead s1342) := ⟨endRun 3 (by decide +kernel)⟩
def s1343 : Node := ⟨[73,127,191,283,8191,15607,24481],[1],1209166960999975466588481,81,24482⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1343 : PLift (Dead s1343) := ⟨endRun 3 (by decide +kernel)⟩
def s1344 : Node := ⟨[127,191,283,8191,12241,15607,28031],[],77387085827752584366060509,87,28032⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1344 : PLift (Dead s1344) := ⟨endRun 1 (by decide +kernel)⟩
def s1345 : Node := ⟨[73,127,283,8191,12241,15607,36671],[],38693868135229226683398907,86,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1345 : PLift (Dead s1345) := ⟨endRun 1 (by decide +kernel)⟩
def s1346 : Node := ⟨[73,191,283,8191,12241,15607,48767],[],77388259697580814090225787,87,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1346 : PLift (Dead s1346) := ⟨endRun 1 (by decide +kernel)⟩
def s1347 : Node := ⟨[73,191,8191,12241,15607,71881],[1],1209199530816175618154181,81,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1347 : PLift (Dead s1347) := ⟨endRun 1 (by decide +kernel)⟩
def s1348 : Node := ⟨[191,283,8191,12241,15607,74167],[1],4836800197239664009231857,83,74168⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1348 : PLift (Dead s1348) := ⟨endRun 1 (by decide +kernel)⟩
def s1349 : Node := ⟨[73,127,191,283,8191,12241,15607],[1],604608176528765152016241,80,15608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1349 : PLift (Dead s1349) := ⟨endNode [16381,18541,24481,28031,36671,48767,71881,74167] (addKnown x1341.down (addKnown x1342.down (addKnown x1343.down (addKnown x1344.down (addKnown x1345.down (addKnown x1346.down (addKnown x1347.down (addKnown x1348.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s1350 : Node := ⟨[191,283,1951,12241,16381,18541],[1],302288699630782684604793,79,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1350 : PLift (Dead s1350) := ⟨endRun 3 (by decide +kernel)⟩
def s1351 : Node := ⟨[73,127,191,283,1951,16381,24481],[1],302292655375983444664203,79,24482⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1351 : PLift (Dead s1351) := ⟨endRun 3 (by decide +kernel)⟩
def s1352 : Node := ⟨[127,191,283,1951,12241,16381,28031],[],19346830025304453515343167,85,28032⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1352 : PLift (Dead s1352) := ⟨endRun 1 (by decide +kernel)⟩
def s1353 : Node := ⟨[73,127,283,1951,12241,16381,36671],[],9673496318236595550226441,84,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1353 : PLift (Dead s1353) := ⟨endRun 1 (by decide +kernel)⟩
def s1354 : Node := ⟨[73,191,283,1951,12241,16381,48767],[],19347123493649923235871881,85,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1354 : PLift (Dead s1354) := ⟨endRun 1 (by decide +kernel)⟩
def s1355 : Node := ⟨[73,191,1951,12241,16381,71881],[1],302300797854683085333303,79,71882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1355 : PLift (Dead s1355) := ⟨endRun 1 (by decide +kernel)⟩
def s1356 : Node := ⟨[191,283,1951,12241,16381,74167],[1],1209203709914042358507291,81,74168⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1356 : PLift (Dead s1356) := ⟨endRun 1 (by decide +kernel)⟩
def s1357 : Node := ⟨[73,127,191,283,1951,12241,16381],[1],151152501713876612317083,78,16382⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1357 : PLift (Dead s1357) := ⟨endNode [18541,24481,28031,36671,48767,71881,74167] (addKnown x1350.down (addKnown x1351.down (addKnown x1352.down (addKnown x1353.down (addKnown x1354.down (addKnown x1355.down (addKnown x1356.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s1358 : Node := ⟨[191,283,1951,8191,12241,18541],[1],151153576623877722336723,78,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1358 : PLift (Dead s1358) := ⟨endRun 3 (by decide +kernel)⟩
def s1359 : Node := ⟨[73,127,191,283,1951,8191,24481],[1],151155554617219974070233,78,24482⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1359 : PLift (Dead s1359) := ⟨endRun 2 (by decide +kernel)⟩
def s1360 : Node := ⟨[127,191,283,1951,8191,12241,28031],[],9674005539177631325570837,84,28032⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1360 : PLift (Dead s1360) := ⟨endRun 1 (by decide +kernel)⟩
def s1361 : Node := ⟨[73,127,283,1951,8191,12241,36671],[],4837043424862703995598851,83,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1361 : PLift (Dead s1361) := ⟨endRun 1 (by decide +kernel)⟩
def s1362 : Node := ⟨[73,191,283,1951,8191,12241,48767],[],9674152282307949528418691,84,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1362 : PLift (Dead s1362) := ⟨endRun 1 (by decide +kernel)⟩
def s1363 : Node := ⟨[73,127,191,283,1951,8191,12241],[1],75580864510003255691913,77,12242⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1363 : PLift (Dead s1363) := ⟨endNode [15607,16381,18541,24481,28031,36671,48767] (addKnown x1349.down (addKnown x1357.down (addKnown x1358.down (addKnown x1359.down (addKnown x1360.down (addKnown x1361.down (addKnown x1362.down emptyKnown))))))) (by decide +kernel) (by decide +kernel)⟩
def s1364 : Node := ⟨[73,127,191,283,6121,8191,15607],[1],302328784293159994730121,79,15608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1364 : PLift (Dead s1364) := ⟨endRun 4 (by decide +kernel)⟩
def s1365 : Node := ⟨[73,127,191,283,1951,6121,16381],[1],75582424882823196143523,77,16382⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1365 : PLift (Dead s1365) := ⟨endRun 2 (by decide +kernel)⟩
def s1366 : Node := ⟨[191,283,1951,6121,8191,18541],[1],75582962381729886318363,77,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1366 : PLift (Dead s1366) := ⟨endRun 1 (by decide +kernel)⟩
def s1367 : Node := ⟨[127,191,283,1951,6121,8191,28031],[],4837397917270344035929997,83,28032⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1367 : PLift (Dead s1367) := ⟨endRun 1 (by decide +kernel)⟩
def s1368 : Node := ⟨[73,127,283,1951,6121,8191,36671],[],2418719287932735165187531,82,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1368 : PLift (Dead s1368) := ⟨endRun 1 (by decide +kernel)⟩
def s1369 : Node := ⟨[73,191,283,1951,6121,8191,48767],[],4837471294829422356298571,83,48768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1369 : PLift (Dead s1369) := ⟨endRun 1 (by decide +kernel)⟩
def s1370 : Node := ⟨[73,127,191,283,1951,6121,8191],[1],37793519456394896502753,76,8192⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1370 : PLift (Dead s1370) := ⟨endNode [9343,12241,15607,16381,18541,28031,36671,48767] (addKnown x1332.down (addKnown x1363.down (addKnown x1364.down (addKnown x1365.down (addKnown x1366.down (addKnown x1367.down (addKnown x1368.down (addKnown x1369.down emptyKnown)))))))) (by decide +kernel) (by decide +kernel)⟩
def s1371 : Node := ⟨[127,191,283,1951,6121,9343],[1],590532629834444952153,70,9344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1371 : PLift (Dead s1371) := ⟨endRun 5 (by decide +kernel)⟩
def s1372 : Node := ⟨[73,127,191,283,12241,15607],[1],73813719512729233551,67,15608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1372 : PLift (Dead s1372) := ⟨endRun 3 (by decide +kernel)⟩
def s1373 : Node := ⟨[191,283,1951,12241,18541],[1],18453616972760068653,65,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1373 : PLift (Dead s1373) := ⟨endRun 1 (by decide +kernel)⟩
def s1374 : Node := ⟨[73,127,191,283,1951,24481],[1],18453858456503476263,65,24482⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1374 : PLift (Dead s1374) := ⟨endRun 1 (by decide +kernel)⟩
def s1375 : Node := ⟨[127,191,283,1951,12241,28031],[],1181053050809135798507,71,28032⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1375 : PLift (Dead s1375) := ⟨endRun 1 (by decide +kernel)⟩
def s1376 : Node := ⟨[73,127,283,1951,12241,36671],[],590531488812440971261,70,36672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1376 : PLift (Dead s1376) := ⟨endRun 1 (by decide +kernel)⟩
def s1377 : Node := ⟨[73,127,191,283,1951,12241],[1],9227306129899066743,64,12242⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1377 : PLift (Dead s1377) := ⟨endNode [15607,18541,24481,28031,36671] (addKnown x1372.down (addKnown x1373.down (addKnown x1374.down (addKnown x1375.down (addKnown x1376.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s1378 : Node := ⟨[73,127,191,283,6121,15607],[1],36909874776359418231,66,15608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1378 : PLift (Dead s1378) := ⟨endRun 2 (by decide +kernel)⟩
def s1379 : Node := ⟨[191,283,1951,6121,18541],[1],9227562249020862693,64,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1379 : PLift (Dead s1379) := ⟨endRun 1 (by decide +kernel)⟩
def s1380 : Node := ⟨[127,191,283,1951,6121,28031],[],590574767094413873267,70,28032⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1380 : PLift (Dead s1380) := ⟨endRun 1 (by decide +kernel)⟩
def s1381 : Node := ⟨[73,127,191,283,1951,6121],[1],4614029966596861983,63,6122⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def c1381 : PLift (choices true s1381 (floor s1381) (ceiling s1381) = [6143,6791,8191,9343,12241,15607,18541,28031]) := ⟨by decide +kernel⟩
def s1382 : Node := ⟨[73,127,191,283,1951,3061,6143],[],4724769449740600413743,73,6144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1382 : PLift (Dead s1382) := ⟨endWheel 74166 [8191,9343,15607,16381,18541,24571,49141,71881] emptyKnown (by decide +kernel)⟩
def s1383 : Node := ⟨[73,127,191,1951,3061,6791],[],18456417303494291477,65,6792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1383 : PLift (Dead s1383) := ⟨endWheel 74166 [8191,9343,15607,16381,18541] emptyKnown (by decide +kernel)⟩
def s1384 : Node := ⟨[127,191,283,1951,3061,8191,9343],[1],2418921504974877644836443,82,9344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1384 : PLift (Dead s1384) := ⟨endRun 3 (by decide +kernel)⟩
def s1385 : Node := ⟨[73,127,191,283,3061,8191,15607],[1],151189088175357416087061,78,15608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1385 : PLift (Dead s1385) := ⟨endRun 3 (by decide +kernel)⟩
def s1386 : Node := ⟨[73,127,191,283,1951,3061,16381],[1],37797386467296488056743,76,16382⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1386 : PLift (Dead s1386) := ⟨endRun 2 (by decide +kernel)⟩
def s1387 : Node := ⟨[191,283,1951,3061,8191,18541],[1],37797655260655968309183,76,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1387 : PLift (Dead s1387) := ⟨endRun 1 (by decide +kernel)⟩
def s1388 : Node := ⟨[127,191,283,1951,3061,8191,28031],[],2419094106316700391109577,82,28032⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1388 : PLift (Dead s1388) := ⟨endRun 1 (by decide +kernel)⟩
def s1389 : Node := ⟨[73,127,191,283,1951,3061,8191],[1],18899846929590716908173,75,8192⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1389 : PLift (Dead s1389) := ⟨endNode [9343,15607,16381,18541,28031] (addKnown x1384.down (addKnown x1385.down (addKnown x1386.down (addKnown x1387.down (addKnown x1388.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s1390 : Node := ⟨[127,191,283,1951,3061,9343],[1],295314553165044273573,69,9344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1390 : PLift (Dead s1390) := ⟨endRun 1 (by decide +kernel)⟩
def s1391 : Node := ⟨[73,127,191,283,3061,15607],[1],18457952408174510571,65,15608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1391 : PLift (Dead s1391) := ⟨endRun 1 (by decide +kernel)⟩
def s1392 : Node := ⟨[191,283,1951,3061,18541],[1],4614534887151259713,63,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1392 : PLift (Dead s1392) := ⟨endRun 1 (by decide +kernel)⟩
def s1393 : Node := ⟨[73,127,191,283,1951,3061],[1],2307391884945759603,62,3062⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def c1393 : PLift (choices true s1393 (floor s1393) (ceiling s1393) = [4583,6121,6143,6791,8191,9343,15607,18541]) := ⟨by decide +kernel⟩
def s1394 : Node := ⟨[73,127,283,1531,1951,4583],[],9230568664228473223,64,4584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1394 : PLift (Dead s1394) := ⟨endWheel 48990 [8191,9343,15607,16381,18541] emptyKnown (by decide +kernel)⟩
def s1395 : Node := ⟨[73,127,191,283,1531,1951,6143],[],2363156493810146760353,72,6144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1395 : PLift (Dead s1395) := ⟨endWheel 24570 [8191,9343,15607,16381,18541] emptyKnown (by decide +kernel)⟩
def s1396 : Node := ⟨[73,127,191,1531,1951,6791],[],9231223420989794267,64,6792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1396 : PLift (Dead s1396) := ⟨endWide (by decide +kernel)⟩
def s1397 : Node := ⟨[73,127,191,283,1531,1951,8191],[1],9453010666188627110883,74,8192⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1397 : PLift (Dead s1397) := ⟨endRun 2 (by decide +kernel)⟩
def s1398 : Node := ⟨[127,191,283,1531,1951,9343],[1],147705514830343934283,68,9344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1398 : PLift (Dead s1398) := ⟨endRun 1 (by decide +kernel)⟩
def s1399 : Node := ⟨[73,127,191,283,1531,15607],[1],9231991224082056741,64,15608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1399 : PLift (Dead s1399) := ⟨endRun 1 (by decide +kernel)⟩
def s1400 : Node := ⟨[73,127,191,283,1531,1951],[1],1154072844120208413,61,1952⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def c1400 : PLift (choices true s1400 (floor s1400) (ceiling s1400) = [3061,4583,6143,6791,8191,9343,15607]) := ⟨by decide +kernel⟩
def s1401 : Node := ⟨[73,127,191,283,1531,2927],[],577135010206705967,60,2928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1401 : PLift (Dead s1401) := ⟨endWheel 46830 [3061,6121,8191,9343,12241,16381,18541,24481] emptyKnown (by decide +kernel)⟩
def s1402 : Node := ⟨[61,73,127,283,3061,4583],[],577017735149103643,60,4584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1402 : PLift (Dead s1402) := ⟨endWheel 16380 [6121,8191,9343,12241,15493] emptyKnown (by decide +kernel)⟩
def s1403 : Node := ⟨[61,73,127,191,283,6121,6143],[],295401187625675023553,69,6144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1403 : PLift (Dead s1403) := ⟨endWheel 18540 [8191,9343,12241,15493,16381] emptyKnown (by decide +kernel)⟩
def s1404 : Node := ⟨[61,73,127,191,6121,6791],[],1153928810445259067,61,6792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1404 : PLift (Dead s1404) := ⟨endWheel 18540 [8191,9343,12241,15493,16381] emptyKnown (by decide +kernel)⟩
def s1405 : Node := ⟨[61,127,191,283,6121,8191,9343],[1],151235376232398900455253,78,9344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1405 : PLift (Dead s1405) := ⟨endRun 3 (by decide +kernel)⟩
def s1406 : Node := ⟨[61,73,127,191,283,8191,12241],[1],2363112626914504662843,72,12242⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1406 : PLift (Dead s1406) := ⟨endRun 2 (by decide +kernel)⟩
def s1407 : Node := ⟨[73,191,283,6121,8191,15493],[1],2363153145521683334277,72,15494⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1407 : PLift (Dead s1407) := ⟨endRun 1 (by decide +kernel)⟩
def s1408 : Node := ⟨[61,73,127,191,283,6121,16381],[1],2363161413558285476553,72,16382⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1408 : PLift (Dead s1408) := ⟨endRun 1 (by decide +kernel)⟩
def s1409 : Node := ⟨[61,191,283,6121,8191,18541],[1],2363178219008469023793,72,18542⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1409 : PLift (Dead s1409) := ⟨endRun 1 (by decide +kernel)⟩
def s1410 : Node := ⟨[61,73,127,191,283,6121,8191],[1],1181652837949814806083,71,8192⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1410 : PLift (Dead s1410) := ⟨endNode [9343,12241,15493,16381,18541] (addKnown x1405.down (addKnown x1406.down (addKnown x1407.down (addKnown x1408.down (addKnown x1409.down emptyKnown))))) (by decide +kernel) (by decide +kernel)⟩
def s1411 : Node := ⟨[61,127,191,283,6121,9343],[1],18463603495592589483,65,9344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1411 : PLift (Dead s1411) := ⟨endRun 1 (by decide +kernel)⟩
def s1412 : Node := ⟨[61,73,127,191,283,12241],[1],288501114261323973,59,12242⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1412 : PLift (Dead s1412) := ⟨endRun 1 (by decide +kernel)⟩
def s1413 : Node := ⟨[73,191,283,6121,15493],[1],288506060984212347,59,15494⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1413 : PLift (Dead s1413) := ⟨endRun 1 (by decide +kernel)⟩
def s1414 : Node := ⟨[61,73,127,191,283,6121],[1],144262341344135613,58,6122⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1414 : PLift (Dead s1414) := ⟨endNode [6143,6791,8191,9343,12241,15493] (addKnown x1403.down (addKnown x1404.down (addKnown x1410.down (addKnown x1411.down (addKnown x1412.down (addKnown x1413.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s1415 : Node := ⟨[61,73,127,191,283,3061,6143],[],147724723953960340973,68,6144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1415 : PLift (Dead s1415) := ⟨endWide (by decide +kernel)⟩
def s1416 : Node := ⟨[61,73,127,191,3061,6791],[],577058665050308447,60,6792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1416 : PLift (Dead s1416) := ⟨endWide (by decide +kernel)⟩
def s1417 : Node := ⟨[61,73,127,191,283,3061,8191],[1],590922943467469877703,70,8192⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1417 : PLift (Dead s1417) := ⟨endRun 1 (by decide +kernel)⟩
def s1418 : Node := ⟨[61,127,191,283,3061,9343],[1],9233309965693337103,64,9344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1418 : PLift (Dead s1418) := ⟨endRun 1 (by decide +kernel)⟩
def s1419 : Node := ⟨[61,73,127,191,283,3061],[1],72142954885541433,57,3062⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1419 : PLift (Dead s1419) := ⟨endNode [4583,6121,6143,6791,8191,9343] (addKnown x1402.down (addKnown x1414.down (addKnown x1415.down (addKnown x1416.down (addKnown x1417.down (addKnown x1418.down emptyKnown)))))) (by decide +kernel) (by decide +kernel)⟩
def s1420 : Node := ⟨[61,73,127,283,1531,4583],[],288603120716523253,59,4584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1420 : PLift (Dead s1420) := ⟨endRun 1 (by decide +kernel)⟩
def s1421 : Node := ⟨[61,73,127,191,283,1531,6143],[],73886492118102999683,67,6144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1421 : PLift (Dead s1421) := ⟨endWide (by decide +kernel)⟩
def s1422 : Node := ⟨[61,73,127,191,1531,6791],[],288623592352833137,59,6792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1422 : PLift (Dead s1422) := ⟨endRun 1 (by decide +kernel)⟩
def s1423 : Node := ⟨[61,73,127,191,283,1531,8191],[1],295557996226297413513,69,8192⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1423 : PLift (Dead s1423) := ⟨endRun 1 (by decide +kernel)⟩
def s1424 : Node := ⟨[61,127,191,283,1531,9343],[1],4618163200743710913,63,9344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1424 : PLift (Dead s1424) := ⟨endRun 1 (by decide +kernel)⟩
def s1425 : Node := ⟨[61,73,127,191,283,1531],[1],36083261656244343,56,1532⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def c1425 : PLift (choices true s1425 (floor s1425) (ceiling s1425) = [1697,1951,2927,3061,4583,6143,6791,8191,9343]) := ⟨by decide +kernel⟩
end OMA.QA1531

namespace OMA.SixtyOneDivision
open Finset ElevenPartitionStart ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow
open OMA.QA1531

private theorem forced_next {s : Node} {R : Finset ℕ} {a x : ℕ} {ps : List ℕ} (ha : 262 ≤ a)
    (r : Realizes true a s R) (valid : hasWindow s = true)
    (table : choices true s (floor s) (ceiling s) = ps)
    (closed : ∀ p ∈ ps, p ≠ x → ∀ U, ¬ Realizes true a (after s p) U) :
    x ∈ R ∧ (∀ p ∈ R, x ≤ p) ∧ Realizes true a (after s x) (R.erase x) := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos < 2*s.denominator ∧
      2^s.twos < threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1 < 2^128 := of_decide_eq_true valid
  obtain ⟨p,choice,hp,least,short⟩ := next_live r ha up gap limit
  have child := after_realizes r hp least short
  have same : p=x := by
    by_contra ne
    exact closed p (table ▸ choice) ne _ child
  subst p
  exact ⟨hp,least,child⟩

private theorem undo_erase_filter {R F : Finset ℕ} {p v : ℕ}
    (hp : p∈R) (low : p≤v) (tail : (R.erase p).filter (· ≤ v) = F) :
    R.filter (· ≤ v) = insert p F := by
  conv_lhs => rw [← insert_erase hp, filter_insert, if_pos low, tail]

set_option maxRecDepth 100000 in
private theorem next_1425 {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a) (r : Realizes true a s1425 R) :
    1951 ∈ R ∧ (∀ p ∈ R, 1951 ≤ p) ∧ Realizes true a s1400 (R.erase 1951) := by
  apply forced_next (x := 1951) ha r (by decide +kernel) c1425.down
  intro p hp ne U live
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x5 ha U live
  · exact ne rfl
  · exact x1401.down ha U live
  · exact x1419.down ha U live
  · exact x1420.down ha U live
  · exact x1421.down ha U live
  · exact x1422.down ha U live
  · exact x1423.down ha U live
  · exact x1424.down ha U live
set_option maxRecDepth 100000 in
private theorem next_1400 {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a) (r : Realizes true a s1400 R) :
    3061 ∈ R ∧ (∀ p ∈ R, 3061 ≤ p) ∧ Realizes true a s1393 (R.erase 3061) := by
  apply forced_next (x := 3061) ha r (by decide +kernel) c1400.down
  intro p hp ne U live
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ne rfl
  · exact x1394.down ha U live
  · exact x1395.down ha U live
  · exact x1396.down ha U live
  · exact x1397.down ha U live
  · exact x1398.down ha U live
  · exact x1399.down ha U live
set_option maxRecDepth 100000 in
private theorem next_1393 {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a) (r : Realizes true a s1393 R) :
    6121 ∈ R ∧ (∀ p ∈ R, 6121 ≤ p) ∧ Realizes true a s1381 (R.erase 6121) := by
  apply forced_next (x := 6121) ha r (by decide +kernel) c1393.down
  intro p hp ne U live
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x338.down ha U live
  · exact ne rfl
  · exact x1382.down ha U live
  · exact x1383.down ha U live
  · exact x1389.down ha U live
  · exact x1390.down ha U live
  · exact x1391.down ha U live
  · exact x1392.down ha U live
set_option maxRecDepth 100000 in
private theorem next_1381 {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a) (r : Realizes true a s1381 R) :
    6143 ∈ R ∧ (∀ p ∈ R, 6143 ≤ p) ∧ Realizes true a s1208 (R.erase 6143) := by
  apply forced_next (x := 6143) ha r (by decide +kernel) c1381.down
  intro p hp ne U live
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ne rfl
  · exact x1218 ha U live
  · exact x1370.down ha U live
  · exact x1371.down ha U live
  · exact x1377.down ha U live
  · exact x1378.down ha U live
  · exact x1379.down ha U live
  · exact x1380.down ha U live

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem second_slice : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1.H2 := by
  intro a R ha pr bal no total
  have r0 : Realizes true a s1425 R := normalized_realizes (Or.inr rfl) (by decide +kernel)
    (by decide) (by
      intro z hz
      change z ∈ ([61, 73, 127, 191, 283, 1531] : List ℕ) at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [s1425]) (by decide) (by decide)
    (fun p hp => ⟨(pr p hp).1,(pr p hp).2⟩) bal (fun p hp => (no p hp).2.2) total
  let R1 := R.erase 1951
  obtain ⟨h1,_,r1⟩ := next_1425 ha r0
  change Realizes true a s1400 R1 at r1
  let R2 := R1.erase 3061
  obtain ⟨h2,_,r2⟩ := next_1400 ha r1
  change Realizes true a s1393 R2 at r2
  let R3 := R2.erase 6121
  obtain ⟨h3,_,r3⟩ := next_1393 ha r2
  change Realizes true a s1381 R3 at r3
  let R4 := R3.erase 6143
  obtain ⟨h4.down,_,r4⟩ := next_1381 ha r3
  change Realizes true a s1208 R4 at r4
  constructor
  · have endp : R4.filter (· ≤ 6143) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hr,near⟩ := mem_filter.mp hp
      have high : 6144 ≤ p := r4.lower p hr
      omega
    exact undo_erase_filter h1 (by decide) (undo_erase_filter h2 (by decide)
      (undo_erase_filter h3 (by decide) (undo_erase_filter h4.down (by decide) endp)))
  · intro p hp low high
    have remp : p ∈ R4 := by
      simp only [R4,R3,R2,R1,mem_erase]
      exact ⟨by omega,by omega,by omega,by omega,hp⟩
    have win : hasWindow s1208 = true := by decide +kernel
    have cat := wheel_complete r4 [8191,9343,12241,15607,16381] (W := 18540)
      (window_data r4 ha win).1 (by decide) (by decide) (by decide) (by decide +kernel) p remp high
    simpa only [List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using cat
end OMA.SixtyOneDivision

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1.H2 := OMA.SixtyOneDivision.second_slice
