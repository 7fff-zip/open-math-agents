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

theorem endWheel {s : Node} (W : ℕ) (K : List ℕ) {ss : List Node}
    (known : Known ss) (cert : wheelWindow true s W K ss = true) : Dead s :=
  fun {_} ha _ real => wheelWindow_sound real ha W K ss (fun n hn => known n hn ha) cert

theorem endComposite {s : Node} (hit : 49141 ∈ s.openPrimes) : Dead s := by
  intro a ha U r
  have prime := (r.state.old 49141 (List.mem_toFinset.mpr hit)).1
  exact Nat.not_prime_mul (a:=157) (b:=313) (by decide) (by decide) prime

end OMA.SixtyOneDirect

namespace OMA.SixtyOneDivision
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow

def chosenScan (W : ℕ) (F : Finset ℕ) (finish : Node → Bool) : List ℕ → Node → Bool
  | [],s => integerCut W s [] || finish (raised s W)
  | p::ps,s => integerCut W s (p::ps) ||
      if p ∈ F then !may_take s p || chosenScan W F finish ps (after s p)
      else chosenScan W F finish ps s

theorem chosenScan_sound {a W : ℕ} {F : Finset ℕ} {finish : Node → Bool}
    (ha : 262 ≤ a) (hw : 4 ≤ W) (limit : W+1 < 2^128)
    (closed : ∀ s S, Realizes true a s S → finish s = true → False)
    (K : List ℕ) (s : Node) (S : Finset ℕ) (r : Realizes true a s S)
    (order : K.Pairwise (· < ·)) (below : ∀ p ∈ K,p ≤ W)
    (allS : ∀ p ∈ S,p ≤ W → p ∈ K)
    (selected : ∀ p ∈ K,p ∈ S ↔ p ∈ F)
    (yes : chosenScan W F finish K s = true) : False := by
  induction K generalizing s S with
  | nil =>
    simp only [chosenScan,Bool.or_eq_true] at yes
    rcases yes with cut|endp
    · exact integerCut_sound r ha hw allS cut
    · have future (p : ℕ) (hp : p∈S) : W+1 ≤ p := by
        by_contra! h
        exact List.not_mem_nil (allS p hp (by omega))
      exact closed _ _ (raise_floor r future) endp
  | cons p ps ih =>
    simp only [chosenScan,Bool.or_eq_true] at yes
    rcases yes with cut|rest
    · exact integerCut_sound r ha hw allS cut
    obtain ⟨first,ord⟩ := List.pairwise_cons.mp order
    have below' (q : ℕ) (hq : q ∈ ps) := below q (List.mem_cons_of_mem _ hq)
    by_cases hit : p ∈ F
    · have hp := (selected p List.mem_cons_self).2 hit
      have least (q : ℕ) (hq : q ∈ S) : p ≤ q := by
        by_cases low : q ≤ W
        · rcases List.mem_cons.mp (allS q hq low) with e|tail
          · omega
          · exact (first q tail).le
        · exact (below p List.mem_cons_self).trans (by omega)
      have short : p+1 < 2^128 := (Nat.succ_le_succ (below p List.mem_cons_self)).trans_lt limit
      have alive := may_take_true r hp least short
      simp only [if_pos hit,alive,Bool.not_true,Bool.false_or] at rest
      apply ih (after s p) (S.erase p) (after_realizes r hp least short) ord below' _ _ rest
      · intro q hq small
        exact (List.mem_cons.mp (allS q (mem_of_mem_erase hq) small)).resolve_left (mem_erase.mp hq).1
      · intro q hq
        rw [mem_erase, and_iff_right (ne_of_gt (first q hq))]
        exact selected q (List.mem_cons_of_mem _ hq)
    · have hp : p ∉ S := fun h => hit ((selected p List.mem_cons_self).1 h)
      rw [if_neg hit] at rest
      apply ih s S r ord below' _ (fun q hq => selected q (List.mem_cons_of_mem _ hq)) rest
      intro q hq small
      exact (List.mem_cons.mp (allS q hq small)).resolve_left (fun e => hp (e ▸ hq))

def nodeMatches (s t : Node) : Bool :=
  s.first == t.first && s.twos == t.twos && s.denominator == t.denominator &&
  s.parts == t.parts && s.openPrimes == t.openPrimes

private theorem nodeMatches_eq {s t : Node} (ok : nodeMatches s t = true) : s=t := by
  cases s; cases t
  simp only [nodeMatches,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
  rfl

def coveredFinish (children : List Node) (s : Node) : Bool :=
  run true 1 s || wideReject true s (ceiling s*64) || children.any (nodeMatches s)

theorem support_slice {a : ℕ} {s : Node} {R : Finset ℕ} (ha : 262≤a)
    (r : Realizes true a s R) (W : ℕ) (K : List ℕ) (F : Finset ℕ) (children : List Node)
    (hw : 4 ≤ W) (bound : W+1 < 2^128) (order : K.Pairwise (· < ·))
    (below : ∀ p ∈ K, p ≤ W) (allR : ∀ p ∈ R,p ≤ W → p ∈ K)
    (closed : ∀ n ∈ children, ∀ U, ¬Realizes true a n U)
    (check : ∀ A ∈ K.toFinset.powerset, A ≠ F → chosenScan W A (coveredFinish children) K s = true) :
    R.filter (· ≤ W) = F := by
  let A := R.filter (· ≤ W)
  by_contra ne
  have sub : A ∈ K.toFinset.powerset := by
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨hr,low⟩ := mem_filter.mp hp
    exact List.mem_toFinset.mpr (allR p hr low)
  apply chosenScan_sound ha hw bound _ K s R r order below allR _ (check A sub ne)
  · intro st U real yes
    simp only [coveredFinish,Bool.or_eq_true,List.any_eq_true] at yes
    rcases yes with (short|wide)|⟨n,hn,eq⟩
    · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ short real
    · exact wide_sound real ha _ wide
    · exact closed n hn _ ((nodeMatches_eq eq) ▸ real)
  · intro p hp
    exact ⟨fun hr => mem_filter.mpr ⟨hr,below p hp⟩,fun h => (mem_filter.mp h).1⟩
end OMA.SixtyOneDivision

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
def s339 : Node := ⟨[191,8191,9343,71881,97927,131071,524287,1572607,3995647],[],11417981772581016958038262011730848394928760001,154,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v339 : WindowCase := ⟨s339,1099503239166,[50138623,67108351,306151423,536866807,612228103,878673343,1829863921,2147205121,2147483647,4710218167,5372673463,12882796543,14638911367,29277822751,38305907971,68718952447,112470187903,150726981343,205367803903,226081127533,274842255487,410168594431,467799375871,1047307026463],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h339 : PLift (header v339=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b339_0 : PLift (piece v339 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b339_1 : PLift (piece v339 1 1=true) := ⟨by decide +kernel⟩
lemma x339 : Dead s339 := close_halves v339 emptyKnown h339.down b339_0.down b339_1.down
def s340 : Node := ⟨[191,1951,8191,9343,71881,97927,524287,1572607,4194271],[],178405967311028248641627742379010379588698433,148,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v340 : WindowCase := ⟨s340,6562658198526,[33554167,36803071,50138623,255721471,306151423,381584383,511442941,612228103,878673343,1073733343,1829863921,2147483647,4091543551,4710218167,5372673463,6136312513,8182088191,12882796543,14638911367,16366174207,29277822751,32732348413,38305907971,48842801023,97820455423,112470187903,130913411071,130929393631,137437872127,150726981343,195371203843,205367803903,226081127533,261858787261,261858787327,313496591623,410168594431,467799375871,523653644287,597301428223,782563643383,820332299263,1047435149311,1870969082767,2335463373247,2411631701503,2411907150007,2411926126591,3281329096207,3285483687943,3741938165533,4778411410183,5015945465983,5720745490177,6561908916223],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h340 : PLift (header v340=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b340_0 : PLift (piece v340 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b340_1 : PLift (piece v340 1 1=true) := ⟨by decide +kernel⟩
lemma x340 : Dead s340 := close_halves v340 emptyKnown h340.down b340_0.down b340_1.down
def s341 : Node := ⟨[191,1951,6143,8191,9343,71881,97927,131071],[],41538491746412473354444483573504991,116,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x341 : PLift (Dead s341) := ⟨endWheel 25161726 [524287,1048447,1048573,1572607,2096893,3995647,4194271,16777183] (addKnown x339 (addKnown x340 emptyKnown)) (by decide +kernel)⟩
def s342 : Node := ⟨[191,6143,8191,9343,71881,97927,249727],[],40565080396644211348203477783617,106,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v342 : WindowCase := ⟨s342,137404352640,[262111,524221,524287,1048447,1048573,1572607,2096893,16777183,25161727,36803071,50138623,100646911,127860223,150184063,306151423,400504843,612228103,878673343,1829863921,2045763583,2147477503,2147483647,3204439087,4710218167,5372673463,6408105007,8588877823,12882796543,12882804607,14638911367,16366108543,19223560063,25632420031,29277822751,38305907971,39182374423,74662379551,102529240063,102670779733,112470187903],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h342 : PLift (header v342=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b342_0 : PLift (piece v342 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b342_1 : PLift (piece v342 1 1=true) := ⟨by decide +kernel⟩
lemma x342 : Dead s342 := close_halves v342 emptyKnown h342.down b342_0.down b342_1.down
def s343 : Node := ⟨[191,1951,6143,8191,9343,71881,97927],[],316915959643341954775995327521,99,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x343 : PLift (Dead s343) := ⟨endWheel 16777182 [262111,524221,524287,1048447,1048573,1572607,2096893,3995647] emptyKnown (by decide +kernel)⟩
def s344 : Node := ⟨[191,6143,8191,9343,12241,71881,131071,249727],[],664619993406473827269486939717672281,120,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v344 : WindowCase := ⟨s344,74662379550,[262111,391711,524221,524287,783421,1048447,1048573,1566847,1572607,2096893,4194271,6267367,16777183,25161727,33554167,36803071,67108351,100278271,100646911,127860223,150184063,200555743,306151423,400504843,536866807,612228103,802224127,878673343,1073733343,1604445943,1604452351,2045763583,2147205121,2147477503,2147483647,3204439087,3208880221,3220676611,4710218167,5372673463,6408105007,6417760441,6417809407,6441353221,8588877823,12882796543,12882804607,16366108543,19223560063,25632420031,39182374423,51342344191,51342474751,51530825767,68718952447],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h344 : PLift (header v344=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b344_0 : PLift (piece v344 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b344_1 : PLift (piece v344 1 1=true) := ⟨by decide +kernel⟩
lemma x344 : Dead s344 := close_halves v344 emptyKnown h344.down b344_0.down b344_1.down
def s345 : Node := ⟨[191,1951,6143,8191,9343,12241,71881,131071],[],5192364490567821809426970329156153,113,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x345 : PLift (Dead s345) := ⟨endWheel 67108350 [262111,391711,524221,524287,783421,1048447,1048573,1566847,1572607,2096893,3995647,4194271,6267367,16777183,25161727,33554167,36803071] emptyKnown (by decide +kernel)⟩
def s346 : Node := ⟨[191,6143,8191,9343,12241,71881,249727],[],5070686829325127810648327545511,103,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x346 : PLift (Dead s346) := ⟨endWheel 1048446 [262111,391711,524221,524287,783421] emptyKnown (by decide +kernel)⟩
def s347 : Node := ⟨[127,6143,8191,9343,97927,131071,216211,249727],[],10633910058646108507710610386349842949,124,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v347 : WindowCase := ⟨s347,9720307710,[262111,524221,524287,1048447,1048573,1572607,1729687,2096893,3120643,3459373,4194271,16777183,25161727,27675007,33292033,33554167,49930303,50138623,55350013,67108351,100646911,127860223,306151423,532610821,536866807,612228103,792643321,1073733343,1829863921,2045763583,2130434143,2147205121,2147477503,2147483647,3220676611,4260888607,4261412863,6391074847,6441353221,8522758417,8522760703,8588877823],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h347 : PLift (header v347=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b347_0 : PLift (piece v347 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b347_1 : PLift (piece v347 1 1=true) := ⟨by decide +kernel⟩
lemma x347 : Dead s347 := close_halves v347 emptyKnown h347.down b347_0.down b347_1.down
def s348 : Node := ⟨[127,1951,6143,8191,9343,97927,131071,216211],[],83077755006140936697046778537236837,117,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x348 : PLift (Dead s348) := ⟨endWheel 3120642 [262111,524221,524287,1048447,1048573,1572607,1729687,2096893] emptyKnown (by decide +kernel)⟩
def s349 : Node := ⟨[6143,9343,97927,131071,249727,388111,524221,524287,579583],[],2923005581169495217180316857262758710713639320837,162,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v349 : WindowCase := ⟨s349,274842779646,[1572607,3104887,4194271,4636663,6209773,16777183,25161727,33554167,50138623,67108351,100646911,127860223,198712831,306151423,397425661,536866807,593492863,794851327,1073733343,1186985983,1829863921,2045763583,2147483647,3220676611,6441353221,12717621247,12882796543,12882804607,14638911367,16366108543,25435242493,29277822751,39182374423,51530825767,68718952447,74662379551,102670779733,113513648881,137437872127,151934205823,203481841663,205367803903],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h349 : PLift (header v349=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b349_0 : PLift (piece v349 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b349_1 : PLift (piece v349 1 1=true) := ⟨by decide +kernel⟩
lemma x349 : Dead s349 := close_halves v349 emptyKnown h349.down b349_0.down b349_1.down
def s350 : Node := ⟨[283,6143,9343,97927,249727,524221,776221,1048573,4194271],[],182687710891599520810331254338268450052659233553,158,27815503⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v350 : WindowCase := ⟨s350,9765530834910,[33554167,50138623,99356287,100646911,127860223,141345481,306151423,397425151,1073733343,1829863921,2045763583,2147477503,2147483647,3179401207,9046110847,12717604831,12882804607,14638911367,16366108543,29277822751,39182374423,74662379551,76293209647,102670779733,137437872127,205367803903,227864606503,274842779647,298649518207,305172838591,313496591623,313498161247,346563411967,412249747423,616003134463,813926709247,824394138367,899770535071,899770541863,1039521015487,1642732475743,1816221479551,2723888860207,3255290790727,3761376395263,4104763766497,4631608721407,4861864581631,4882765417471,5015945465983,5720745490177,7495122624511,8209527532993,8796067856383,9723778138111],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h350 : PLift (header v350=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b350_0 : PLift (piece v350 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b350_1 : PLift (piece v350 1 1=true) := ⟨by decide +kernel⟩
lemma x350 : Dead s350 := close_halves v350 emptyKnown h350.down b350_0.down b350_1.down
def s351 : Node := ⟨[283,6143,9343,97927,131071,249727,388111,524221,524287],[],1427251281474727772315664314870106119627318137,151,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x351 : PLift (Dead s351) := ⟨endWheel 27815502 [776221,1048573,1572607,3104887,4194271,6209773,16777183,25161727] (addKnown x350 emptyKnown) (by decide +kernel)⟩
def s352 : Node := ⟨[6143,9343,97927,131071,249727,388111,524221,579583],[],5575201332799583467032974033807358776230651,143,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x352 : PLift (Dead s352) := ⟨endWheel 6209772 [776221,1572607,3104887,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s353 : Node := ⟨[283,6143,9343,97927,131071,249727,388111,524221],[],2722270972720528588951593907287623228551,132,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x353 : PLift (Dead s353) := ⟨endWheel 25161726 [776221,1572607,3104887,4194271,6209773] emptyKnown (by decide +kernel)⟩
def s354 : Node := ⟨[6143,9343,97927,249727,262111,776221,1048573,4194271,4636663],[],1496577677550488808015475466343698173039835931078103,171,99356287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v354 : WindowCase := ⟨s354,14852572780542,[1829863921,2045763583,2147477503,2147483647,14638911367,29277822751,74662379551,76293209647,137437872127,205367803903,298649518207,305172838591,313496591623,313498161247,549686607871,616003134463,3761376395263,4882765417471,5015945465983,6510594000991,7495122624511,8796067856383,9263199528007,9765530834911],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h354 : PLift (header v354=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b354_0 : PLift (piece v354 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b354_1 : PLift (piece v354 1 1=true) := ⟨by decide +kernel⟩
lemma x354 : Dead s354 := close_halves v354 emptyKnown h354.down b354_0.down b354_1.down
def s355 : Node := ⟨[6143,9343,97927,131071,249727,262111,388111,524287,579583],[],1461505578536375995754367016533101398883033522167,161,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x355 : PLift (Dead s355) := ⟨endWheel 99356286 [776221,1048573,1572607,3104887,4194271,4636663,6209773,16777183,25161727,33554167,50138623,67108351] (addKnown x354 emptyKnown) (by decide +kernel)⟩
def s356 : Node := ⟨[283,6143,9343,97927,131071,249727,262111,388111,524287],[],713627002044218699993764250640318463246676467,150,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x356 : PLift (Dead s356) := ⟨endWheel 6209772 [776221,1048573,1572607,3104887,4194271] emptyKnown (by decide +kernel)⟩
def s357 : Node := ⟨[6143,9343,97927,131071,249727,262111,388111,579583],[],2787605984005661013441811482133071006687241,142,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x357 : PLift (Dead s357) := ⟨endWheel 6209772 [776221,1572607,3104887,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s358 : Node := ⟨[127,191,6143,9343,97927,131071,249727,524221,524287,579583],[],182688319533402674706831153991056007291163479019,158,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x358 : PLift (Dead s358) := ⟨endWheel 16777182 [1048573,1572607,3120643,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s359 : Node := ⟨[6143,8191,9343,97927,131071,249727,388111,524287,579583],[],45672223576238524065087006010517046435483163927,156,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x359 : PLift (Dead s359) := ⟨endWheel 3104886 [776221,1048447,1048573,1572607,2096893] emptyKnown (by decide +kernel)⟩
def s360 : Node := ⟨[283,6143,8191,9343,97927,131071,249727,388111,524287],[],22300928895560260239550888657839039691022227,145,776221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x360 : PLift (Dead s360) := ⟨endWheel 3104886 [776221,1048447,1048573,1572607,2096893] emptyKnown (by decide +kernel)⟩
def s361 : Node := ⟨[127,191,283,6143,8191,9343,97927,131071,249727],[],2658489810416667529252820731661978627,122,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x361 : PLift (Dead s361) := ⟨endWheel 776220 [262111,388111,524221,524287,579583] (addKnown x349 (addKnown x351.down (addKnown x352.down (addKnown x353.down (addKnown x355.down (addKnown x356.down (addKnown x357.down (addKnown x358.down (addKnown x359.down (addKnown x360.down emptyKnown)))))))))) (by decide +kernel)⟩
def s362 : Node := ⟨[127,191,283,1951,6143,8191,9343,97927,131071],[],20769534812506930966904873111327651,115,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x362 : PLift (Dead s362) := ⟨endWheel 3995646 [262111,388111,524221,524287,579583,776221,1048447,1048573,1572607,2096893,3104887,3120643] emptyKnown (by decide +kernel)⟩
def s363 : Node := ⟨[127,191,283,6143,8191,9343,97927,249727],[],20282822366630814819851994199037,105,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x363 : PLift (Dead s363) := ⟨endWheel 776220 [262111,388111,524221,524287,579583] emptyKnown (by decide +kernel)⟩
def s364 : Node := ⟨[127,191,283,1951,6143,8191,9343,97927],[],158460184270410166756222757981,98,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x364 : PLift (Dead s364) := ⟨endWheel 776220 [262111,388111,524221,524287,579583] emptyKnown (by decide +kernel)⟩
def s365 : Node := ⟨[127,6143,8191,9343,12241,131071,216211,249727],[],1329252331102627612843093138146868867,121,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x365 : PLift (Dead s365) := ⟨endWheel 1048446 [262111,391711,524221,524287,783421] emptyKnown (by decide +kernel)⟩
def s366 : Node := ⟨[127,191,283,6143,8191,9343,12241,131071,249727],[],332314619760744505862364604003740341,119,262111⟩
def v366 : OMA.SixtyOneDivision.WindowCase := ⟨s366,1048446,[262111,388111,391711,524221,524287,579583,776221,783421],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h366 : PLift (OMA.SixtyOneDivision.header v366=true) := ⟨by decide +kernel⟩
private def trees366 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass366 : PLift (trees366.Evidence v366 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩
def x366 : PLift (Dead s366) := ⟨OMA.SixtyOneDivision.end_tree v366 emptyKnown h366.down trees366 pass366.down⟩
def s367 : Node := ⟨[127,191,283,1951,6143,8191,9343,12241,131071],[],2596218363065317450405736433830933,112,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x367 : PLift (Dead s367) := ⟨endWheel 579582 [262111,388111,391711,524221,524287] emptyKnown (by decide +kernel)⟩
def s368 : Node := ⟨[127,191,283,6143,8191,9343,12241,249727],[],2535378686061329400571938903371,102,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x368 : PLift (Dead s368) := ⟨endWheel 579582 [262111,388111,391711,524221,524287] emptyKnown (by decide +kernel)⟩
def s369 : Node := ⟨[127,191,283,1951,6143,8191,9343,12241],[],19807725302052455923932345323,95,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x369 : PLift (Dead s369) := ⟨endWheel 262110 [71881,97927,131071,216211,249727] (addKnown x341.down (addKnown x342 (addKnown x343.down (addKnown x344 (addKnown x345.down (addKnown x346.down (addKnown x347 (addKnown x348.down (addKnown x361.down (addKnown x362.down (addKnown x363.down (addKnown x364.down (addKnown x365.down (addKnown x366.down (addKnown x367.down (addKnown x368.down emptyKnown)))))))))))))))) (by decide +kernel)⟩
def s370 : Node := ⟨[24571,262111,306151423,536866807,2147483647,3209166847,4710858751,97679341567],[],862718293356056579726154128891121368198250465377061414859975949626061,230,196341553663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x370 : PLift (Dead s370) := ⟨endWheel 70368206127102 [206116487167,549686607871,3125738930143,26382708629593,52759178289151] emptyKnown (by decide +kernel)⟩
def s371 : Node := ⟨[24571,262111,47694991,306151423,536866807,2147483647,4710858751,102693339103],[],13479973333695122013908725889061758203754121345234363075482224896797,224,196341553663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x371 : PLift (Dead s371) := ⟨endRun 3 (by decide +kernel)⟩
def s372 : Node := ⟨[127,191,283,6121,9343,15607,24571,131071,262111],[],1329228051619169946555628123079179657,121,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v372 : WindowCase := ⟨s372,196341553662,[33292033,47694991,55350271,67108351,99356671,191060893,294428671,306151423,398011903,442802167,536866807,593908387,1121862373,1166529607,1177714687,1197169663,1526239711,2147483647,2261391871,3052479487,3209166847,4261412863,4710858751,6418333693,7064850487,7320128383,8080274863,8522760703,9421645621,9421717471,9720307711,12717556987,12717653887,18843434941,25435307773,37037315053,37686869881,38010136831,38201369113,56762138623,58309980661,68718952447,74657894911,77004334591,97679341567,102693339103,103057457311,125313013543,130904524063,143598383743,150852730297,152040547327,155524923391,175389075691,195358687231],[s370,s371]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h372 : PLift (header v372=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b372_0 : PLift (piece v372 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b372_1 : PLift (piece v372 1 1=true) := ⟨by decide +kernel⟩
lemma x372 : Dead s372 := close_halves v372 (addKnown x370.down (addKnown x371.down emptyKnown)) h372.down b372_0.down b372_1.down
def s373 : Node := ⟨[283,8191,9343,15607,24571,131071,388111,783487],[],85070592091919249088343566937383248177,127,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v373 : WindowCase := ⟨s373,406963879422,[306151423,443453641,612228103,794851327,878683303,1166529607,2147205121,2147483647,2261391871,12717621247,12835084033,25435242493,58560952327,68718952447,72355706341,74657894911,97823052871,101728550431,103057457311,195646105741,196341553663,206116487167,274842255487,346563411967],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h373 : PLift (header v373=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b373_0 : PLift (piece v373 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b373_1 : PLift (piece v373 1 1=true) := ⟨by decide +kernel⟩
lemma x373 : Dead s373 := close_halves v373 emptyKnown h373.down b373_0.down b373_1.down
def s374 : Node := ⟨[283,6121,15607,198712831,306151423,2147483647,206091064351,1099503239167],[],205688069665283655282561658746183659908686845009255355029158859,208,7198173590143⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x374 : PLift (Dead s374) := ⟨endRun 2 (by decide +kernel)⟩
def s375 : Node := ⟨[283,6121,8191,9343,15607,131071,388111,786271],[],21267648119093245335612907145804080091,125,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v375 : WindowCase := ⟨s375,7198173590142,[191060893,198712831,306151423,397425661,401096887,612228103,794851327,878683303,1166529607,1610283007,2147205121,2147483647,2261391871,3209166847,6418333693,7320128383,12717621247,25435242493,56762138623,68718952447,72355706341,74657894911,101728550431,102680803327,102693339103,103058112511,113510419303,206091064351,206114652481,227020838041,274842255487,346563411967,406963879423,410723213311,410770222591,464143497343,497334749497,597263158783,821546712703,824464900087,908083352167,1099503239167,1194526318591,1642892853247,2052384527317,2772168854911,3101311169023,3255711014911,3632776870237,3645680727847,5720745490177,6510627227647,6511422029821,6572323561471,7197294943063],[s374]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h375 : PLift (header v375=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b375_0 : PLift (piece v375 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b375_1 : PLift (piece v375 1 1=true) := ⟨by decide +kernel⟩
lemma x375 : Dead s375 := close_halves v375 (addKnown x374.down emptyKnown) h375.down b375_0.down b375_1.down
def s376 : Node := ⟨[9343,24571,1048447,4194271,397425661,2147483647,2261391871,6418333183],[],3213876088520441429905030542444867221787558953891656951554287,202,102693339103⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x376 : PLift (Dead s376) := ⟨endWheel 119932973857536 [3255711014911,5015945465983,6511422029821,26045688119287,78121167331447] emptyKnown (by decide +kernel)⟩
def s377 : Node := ⟨[283,6121,9343,15607,24571,131071,388111,1048447],[],85070619531728005119250222530096223847,127,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v377 : WindowCase := ⟨s377,102693339102,[3104887,4194271,6209773,12535807,33554167,67108351,191060893,198712831,306151423,397425661,536866807,593421001,794851327,878683303,1073733343,1166529607,2147483647,2261391871,3209166847,6418333183,6418333693,7320128383,8588877823,12717621247,25435242493,28117856671,28381067047,38010026653,56762138623,68718952447,74657894911,77004334591],[s376]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h377 : PLift (header v377=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b377_0 : PLift (piece v377 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b377_1 : PLift (piece v377 1 1=true) := ⟨by decide +kernel⟩
lemma x377 : Dead s377 := close_halves v377 (addKnown x376.down emptyKnown) h377.down b377_0.down b377_1.down
def s378 : Node := ⟨[283,6121,8191,9343,15607,24571,131071,388111],[],664614848995117626290865034421404391,120,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x378 : PLift (Dead s378) := ⟨endWheel 67108350 [3104887,4194271,6209773,12535807,33554167] emptyKnown (by decide +kernel)⟩
def s379 : Node := ⟨[127,191,6121,8191,9343,24571,131071,499423,579583],[],2722259287872003643122627780467756181613,132,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v379 : WindowCase := ⟨s379,175389075690,[12535807,33292033,63926143,67108351,99356671,306151423,398011903,401096887,536866807,593908387,612228103,1186985983,1197169663,2147205121,2147483647,3209166847,4261412863,6104946751,6418333183,6418333693,7320128383,8182546303,8522760703,9720307711,12717556987,12717653887,12734826193,25435307773,38010136831,38201369113,58309980661,68718952447,77004334591,102680803327,102693339103,103057457311,113357161471,136348565503,150852730297,151934205823,152040547327,155524923391],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h379 : PLift (header v379=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b379_0 : PLift (piece v379 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b379_1 : PLift (piece v379 1 1=true) := ⟨by decide +kernel⟩
lemma x379 : Dead s379 := close_halves v379 emptyKnown h379.down b379_0.down b379_1.down
def s380 : Node := ⟨[127,191,283,8191,9343,24571,131071,499423,783487],[],170141281890927979721686012101581395111,128,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x380 : PLift (Dead s380) := ⟨endWheel 55350270 [4194271,4600447,6241033,33292033,33554167] emptyKnown (by decide +kernel)⟩
def s381 : Node := ⟨[127,191,283,6121,8191,9343,131071,499423,786271],[],42535320664958971447724076723516194413,126,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v381 : WindowCase := ⟨s381,12734826192,[4194271,4600447,12535807,33292033,33554167,55350271,63926143,67108351,99356671,147214303,294428671,306151423,398011903,401096887,442802167,536866807,593908387,612228103,1073733343,1177714687,1197169663,1610283007,1770992491,2147205121,2147483647,2603853001,3209166847,4261412863,4710858751,6104946751,6418333183,6418333693,7320128383,8080274863,8182546303,8522758417,8522760703,9421645621,9421717471,9720307711,12717556987,12717653887],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h381 : PLift (header v381=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b381_0 : PLift (piece v381 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b381_1 : PLift (piece v381 1 1=true) := ⟨by decide +kernel⟩
lemma x381 : Dead s381 := close_halves v381 emptyKnown h381.down b381_0.down b381_1.down
def s382 : Node := ⟨[191,283,9343,24571,131071,499423,1048447,1554733],[],340282454672412776281646353925873628379,129,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v382 : WindowCase := ⟨s382,175389075690,[4194271,33554167,55350271,63926143,67108351,199005823,306151423,442802167,536866807,593421001,1073733343,1187816011,2147483647,6104946751,8080274863,8182546303,8588877823,68718952447,76020224767,103057457311,112637295817,125313013543,137422045183,137437872127],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h382 : PLift (header v382=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b382_0 : PLift (piece v382 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b382_1 : PLift (piece v382 1 1=true) := ⟨by decide +kernel⟩
lemma x382 : Dead s382 := close_halves v382 emptyKnown h382.down b382_0.down b382_1.down
def s383 : Node := ⟨[127,191,283,6121,9343,24571,131071,499423,1048447],[],170141336770577007537457930855198033921,128,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x383 : PLift (Dead s383) := ⟨endWheel 536866806 [2096893,4194271,4600447,6241033,12535807,33292033,33554167,55350271,63926143,67108351,99356671,147214303,294428671,306151423,398011903,442802167,532610821] emptyKnown (by decide +kernel)⟩
def s384 : Node := ⟨[127,191,283,6121,8191,9343,24571,131071,499423],[],1329230461327846108329098096169789313,121,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x384 : PLift (Dead s384) := ⟨endWheel 33554166 [4194271,4600447,6241033,12535807,33292033] emptyKnown (by decide +kernel)⟩
def s385 : Node := ⟨[127,191,6121,8191,9343,15607,24571,131071,524287,4636663],[],356811926307720577219890462053717225174538019,149,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v385 : WindowCase := ⟨s385,150852730296,[191060893,306151423,398011903,401096887,593492863,593908387,612228103,1166529607,1197169663,2147205121,2147483647,3052479487,3209166847,4261412863,6418333693,7320128383,8522760703,9720307711,12717556987,12734826193,37037315053,38010136831,38201369113,58309980661,68718952447,74657894911,75373593727,77004334591,102680803327,102693339103,103057457311,136348565503],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h385 : PLift (header v385=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b385_0 : PLift (piece v385 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b385_1 : PLift (piece v385 1 1=true) := ⟨by decide +kernel⟩
lemma x385 : Dead s385 := close_halves v385 emptyKnown h385.down b385_0.down b385_1.down
def s386 : Node := ⟨[191,6121,8191,9343,15607,131071,579583,6241033,16777183],[],2854495398580478877461339456273102101798849639,152,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v386 : WindowCase := ⟨s386,821546712702,[306151423,401096887,612228103,1166529607,1186985983,1197169663,2147205121,2147483647,3052479487,3209166847,6418333693,7320128383,19072596847,68718952447,74657894911,76290387391,102680803327,102693339103,113357161471,151934205823,195358687231,274842255487,306438021667,390669679471,410723213311,410770222591,467799375871,597263158783,607732187143,693125628031,781339358941,821545097143],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h386 : PLift (header v386=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b386_0 : PLift (piece v386 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b386_1 : PLift (piece v386 1 1=true) := ⟨by decide +kernel⟩
lemma x386 : Dead s386 := close_halves v386 emptyKnown h386.down b386_0.down b386_1.down
def s387 : Node := ⟨[127,191,6121,8191,9343,15607,24571,131071,524287,579583],[],44601500407773352367173498196543417220171979,146,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x387 : PLift (Dead s387) := ⟨endWheel 191060892 [4636663,6241033,12535807,16777183,33292033,47694991,67108351,99356671] (addKnown x385 (addKnown x386 emptyKnown)) (by decide +kernel)⟩
def s388 : Node := ⟨[127,191,283,8191,9343,15607,24571,131071,524287,783487],[],2787595027205985673250311810021034411814913,142,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x388 : PLift (Dead s388) := ⟨endWheel 67108350 [4194271,4600447,6241033,16777183,33292033,33554167,47694991,55350271] emptyKnown (by decide +kernel)⟩
def s389 : Node := ⟨[191,283,8191,9343,15607,131071,524287,786271,1554733],[],1393796623415722871664573837555342118033321,141,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x389 : PLift (Dead s389) := ⟨endWheel 8080274862 [47694991,55350271,67108351,199005823,306151423,442802167,536866807,612228103,1166529607,1187816011,1526239711,1610283007,1770992491,2147205121,2147483647,2261391871,3052479487] emptyKnown (by decide +kernel)⟩
def s390 : Node := ⟨[127,191,283,6121,8191,9343,15607,131071,524287,786271],[],696898759950943500637906811252403876594379,140,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x390 : PLift (Dead s390) := ⟨endWheel 67108350 [4194271,4600447,12535807,16777183,33292033,33554167,47694991,55350271] emptyKnown (by decide +kernel)⟩
def s391 : Node := ⟨[191,283,6121,9343,15607,24571,1048447,1048573,33292033],[],11150372736635963547261664502345764376915653,144,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x391 : PLift (Dead s391) := ⟨endWheel 3052479486 [191060893,306151423,593421001,1166529607,1197169663,2147477503,2147483647,2261391871] emptyKnown (by decide +kernel)⟩
def s392 : Node := ⟨[9343,24571,1048447,1048573,536866807,1526239711,9421717471,821546712703],[],411376139330369856368434068341801274788634477093426635033527751,209,5720745490177⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x392 : PLift (Dead s392) := ⟨endWheel 4800158200189566 [8796067856383,26382708629593,40127572622407,50011822850047,70368206127103,120359146225663,320983542038527,844253131440127] emptyKnown (by decide +kernel)⟩
def s393 : Node := ⟨[283,24571,47694991,536866807,2147477503,2147483647,3209166847,8588877823,1244199383071],[],7237005577332431815349523670689434932937711074718914062767985378378913523567,253,5720745490177⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x393 : PLift (Dead s393) := ⟨endWheel 27016100206084062 [70368206127103,70368542818303,77780877565087,116248859865727,311159411468287,844253131440127,1244637645873151,1600378332250111,2548120336529407,3719963515703263,7466306542175101,19911904656662527] emptyKnown (by decide +kernel)⟩
def s394 : Node := ⟨[127,283,6121,9343,24571,1048447,1048573,47694991,67108351],[],45671926462965207425761597847377317364306208051,156,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v394 : WindowCase := ⟨s394,5720745490176,[294428671,306151423,398011903,536866807,593421001,1177714687,1526239711,2147477503,2147483647,3209166847,4260888607,4261412863,4710858751,6418333693,7064850487,7320128383,8588877823,9421717471,9720307711,18843434941,37686869881,38201369113,56762138623,58309980661,77004334591,97679341567,102693339103,137422045183,155524923391,205361410783,206116487167,272696870911,272729643007,301494960127,308017338367,313498161247,346563411967,583882079821,616034676727,821546712703,932959690591,1099376361463,1244199383071,2198746432261,2199006445567,2488092641533,2666346051367,3125738930143,3285782572543,3286161731767,3297838584841,3428411343061,3632776870237,4823919344767,4928277413887],[s392,s393]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h394 : PLift (header v394=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b394_0 : PLift (piece v394 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b394_1 : PLift (piece v394 1 1=true) := ⟨by decide +kernel⟩
lemma x394 : Dead s394 := close_halves v394 (addKnown x392.down (addKnown x393.down emptyKnown)) h394.down b394_0.down b394_1.down
def s395 : Node := ⟨[127,283,6121,9343,24571,131071,1048447,1048573,47694991],[],89202982702217086253572202831412030438014771,147,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x395 : PLift (Dead s395) := ⟨endWheel 1526239710 [294428671,306151423,398011903,593421001,1177714687] emptyKnown (by decide +kernel)⟩
def s396 : Node := ⟨[127,6121,9343,15607,24571,1048447,1048573,55350271,67108351],[],2923003302105908062691414707026905301119866197599,162,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v396 : WindowCase := ⟨s396,616034676726,[191060893,306151423,398011903,442802167,536866807,1166529607,2147477503,2147483647,3209166847,4260888607,4261412863,6418333693,7320128383,8588877823,9720307711,37037315053,38201369113,58309980661,74657894911,77004334591,102693339103,137422045183,155524923391,196341553663,205361410783,206116487167,272696870911,272729643007,308017338367,313498161247,523619594527,597263158783],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h396 : PLift (header v396=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b396_0 : PLift (piece v396 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b396_1 : PLift (piece v396 1 1=true) := ⟨by decide +kernel⟩
lemma x396 : Dead s396 := close_halves v396 emptyKnown h396.down b396_0.down b396_1.down
def s397 : Node := ⟨[127,6121,9343,15607,24571,131071,1048447,1048573,55350271],[],5708990909496844523642466152457292606147958879,153,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x397 : PLift (Dead s397) := ⟨endWheel 2147477502 [191060893,306151423,398011903,442802167,1166529607] emptyKnown (by decide +kernel)⟩
def s398 : Node := ⟨[283,6121,9343,15607,24571,1048447,1048573,67108351,99356671],[],11692013301983231214142849298600175549244817550971,164,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x398 : PLift (Dead s398) := ⟨endWheel 2147477502 [191060893,306151423,536866807,593421001,1166529607] emptyKnown (by decide +kernel)⟩
def s399 : Node := ⟨[127,191,283,6121,9343,15607,24571,1048447,1048573,67108351],[],2854495463784281173847532547020868465873132357,152,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x399 : PLift (Dead s399) := ⟨endWheel 593421000 [191060893,294428671,306151423,398011903,536866807] emptyKnown (by decide +kernel)⟩
def s400 : Node := ⟨[283,6121,9343,15607,24571,131071,1048447,1048573,99356671],[],22835963820720972542879460715952081871525460091,155,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x400 : PLift (Dead s400) := ⟨endWheel 2147483646 [191060893,306151423,593421001,1166529607,2147477503] emptyKnown (by decide +kernel)⟩
def s401 : Node := ⟨[127,191,283,6121,9343,15607,24571,131071,1048447,1048573],[],5575186535781061253276361066755644922499397,143,191060893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x401 : PLift (Dead s401) := ⟨endWheel 593908386 [191060893,294428671,306151423,398011903,593421001] emptyKnown (by decide +kernel)⟩
def s402 : Node := ⟨[127,191,283,6121,9343,15607,24571,131071,1048447,1048573],[],5575186535781061253276361066755644922499397,143,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x402 : PLift (Dead s402) := ⟨endWheel 191060892 [33292033,47694991,55350271,67108351,99356671] (addKnown x391.down (addKnown x394 (addKnown x395.down (addKnown x396 (addKnown x397.down (addKnown x398.down (addKnown x399.down (addKnown x400.down (addKnown x401.down emptyKnown))))))))) (by decide +kernel)⟩
def s403 : Node := ⟨[191,283,9343,15607,24571,131071,524287,1048447,1554733],[],5575188266762684481610431980988427546947757,143,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v403 : WindowCase := ⟨s403,824459658486,[4194271,16777183,33554167,47694991,55350271,67108351,199005823,306151423,442802167,536866807,593421001,1073733343,1166529607,1187816011,1526239711,2147483647,2261391871,3052479487,8080274863,8588877823,68718952447,74657894911,76020224767,97679341567,103057457311,112637295817,125313013543,137422045183,137437872127,175389075691,195358687231,196341553663,206116487167,226714714111,313496591623,338300855587,346563411967,410168594431,467799375871,523619594527,597263158783,820332299263],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h403 : PLift (header v403=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b403_0 : PLift (piece v403 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b403_1 : PLift (piece v403 1 1=true) := ⟨by decide +kernel⟩
lemma x403 : Dead s403 := close_halves v403 emptyKnown h403.down b403_0.down b403_1.down
def s404 : Node := ⟨[191,6121,15607,24571,2096893,4194271,4600447,16777183,306151423,2147483647],[],51422017416818727717918263748947530886702041407048026872413217,206,3052479487⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v404 : WindowCase := ⟨s404,52578575955966,[102680656423,137437872127,195358687231,196341553663,205385062327,206116487167,261809672407,308017338367,820332299263,821545097143,1171913648431,1230257782783,1640474882047,1642890502783,3281348559871,3599095304191,4694557226473,4928277413887,13144643988991,19293290222341,26289494806573,29415655814143,37501236749791,38591042878273],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h404 : PLift (header v404=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b404_0 : PLift (piece v404 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b404_1 : PLift (piece v404 1 1=true) := ⟨by decide +kernel⟩
lemma x404 : Dead s404 := close_halves v404 emptyKnown h404.down b404_0.down b404_1.down
def s405 : Node := ⟨[191,6121,15607,24571,2096893,4194271,4600447,16777183,306151423],[],23945242837427170274474394518612849249185477689017311,175,3052479487⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v405 : WindowCase := ⟨s405,313830844298766,[3052479487,3209166847,6408105007,6418333693,25632420031,56235864127,77004334591,102680656423,102693339103,137437872127,195358687231,196341553663,205385062327,206116487167,261809672407,308017338367,616034676727,820332299263,821545097143,821546712703,1171913648431,1230257782783,1640474882047,1642890502783,3281348559871,3599095304191,4694557226473,4895792225347,4928277413887,9328377312271,9807213884431,13144643988991,19293290222341,19614427768861,28792762433023,29415655814143,37313509249087,37501236749791,38591042878273,39228855537727,52578575955967,52578989637631,58831311627523,70359915184837,78457711075453,78457711099903,105531641429503,134046552272383,157453548151567,200047295725567,209980784893951,210006307831807,210315958482943,210315958550527,313330702422271],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h405 : PLift (header v405=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b405_0 : PLift (piece v405 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b405_1 : PLift (piece v405 1 1=true) := ⟨by decide +kernel⟩
lemma x405 : Dead s405 := close_halves v405 emptyKnown h405.down b405_0.down b405_1.down
def s406 : Node := ⟨[6121,24571,524287,2096893,147214303,306151423,1073733343,1526239711,2147483647],[],6739986669932636947541504405938316741383249176940297152813771105863,223,3052479487⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x406 : PLift (Dead s406) := ⟨endRun 2 (by decide +kernel)⟩
def s407 : Node := ⟨[127,191,283,6121,9343,15607,24571,131071,524287,1048447],[],2787595926354240726488764744663573074533143,142,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v407 : WindowCase := ⟨s407,3052479486,[2096893,4194271,4600447,6241033,12535807,16777183,33292033,33554167,47694991,55350271,67108351,99356671,147214303,191060893,294428671,306151423,398011903,442802167,532610821,536866807,593421001,593908387,1073733343,1121862373,1166529607,1177714687,1197169663,1526239711,1585222381,2147483647,2261391871,2603853001],[s404,s405,s406]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h407 : PLift (header v407=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b407_0 : PLift (piece v407 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b407_1 : PLift (piece v407 1 1=true) := ⟨by decide +kernel⟩
lemma x407 : Dead s407 := close_halves v407 (addKnown x404 (addKnown x405 (addKnown x406.down emptyKnown))) h407.down b407_0.down b407_1.down
def s408 : Node := ⟨[191,283,8191,9343,15607,24571,131071,1048573,1554733],[],87112316678150944336264103913761052634759,137,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x408 : PLift (Dead s408) := ⟨endWheel 199005822 [4194271,33554167,47694991,55350271,67108351] emptyKnown (by decide +kernel)⟩
def s409 : Node := ⟨[127,191,283,6121,8191,9343,15607,24571,131071,1048573],[],43556186354277014217777983529730627833541,136,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x409 : PLift (Dead s409) := ⟨endWheel 33554166 [4194271,4600447,6241033,12535807,33292033] emptyKnown (by decide +kernel)⟩
def s410 : Node := ⟨[127,191,283,6121,8191,9343,15607,24571,131071,524287],[],21778113946406051799155772321862075101079,135,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x410 : PLift (Dead s410) := ⟨endWheel 33292032 [4194271,4600447,6241033,12535807,16777183] emptyKnown (by decide +kernel)⟩
def s411 : Node := ⟨[127,191,8191,9343,15607,24571,131071,579583,783487],[],10889045056541077547001796704187079604499,134,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x411 : PLift (Dead s411) := ⟨endWheel 47694990 [4194271,4636663,6241033,33292033,33554167] emptyKnown (by decide +kernel)⟩
def s412 : Node := ⟨[191,8191,9343,15607,131071,786271,1554733,4636663],[],43556143013951391250722244031898891316963,136,536866807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v412 : WindowCase := ⟨s412,211063014422526,[1166529607,1187816011,1610283007,2147205121,2147483647,3052479487,68718952447,74657894911,76020224767,101878544023,103058112511,195358687231,206091064351,206114652481,274842255487,390669679471,467799375871,597263158783,781339358941,824464900087,891228619747,906857096191,1099503239167,1194526318591,1630056704383,1782457241023,3742366454767,4920424161403,6561908916223,6562659958783,9262643128447,9328377312271,9375297263707,9555044019127,9556210540543,13189828118527,14969465819071,26382876803071,29939160055807,37050572513791,37313509249087,38224842194911,40122981023743,52501279669507,52759312474111,57038631712003,59878320111487,59878320111613,76449684389887,77835207633571,120358993075207,155670415267141,160511517711367,200047295725567,201053495121991],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h412 : PLift (header v412=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b412_0 : PLift (piece v412 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b412_1 : PLift (piece v412 1 1=true) := ⟨by decide +kernel⟩
lemma x412 : Dead s412 := close_halves v412 emptyKnown h412.down b412_0.down b412_1.down
def s413 : Node := ⟨[191,8191,9343,15607,131071,579583,786271,1554733],[],5444519050975882697376831217351801311883,133,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x413 : PLift (Dead s413) := ⟨endWheel 536866806 [4636663,47694991,67108351,199005823,306151423] (addKnown x412 emptyKnown) (by decide +kernel)⟩
def s414 : Node := ⟨[127,191,6121,8191,9343,15607,131071,579583,786271],[],2722261276437799290818253136029863475217,132,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x414 : PLift (Dead s414) := ⟨endWheel 47694990 [4194271,4636663,12535807,33292033,33554167] emptyKnown (by decide +kernel)⟩
def s415 : Node := ⟨[191,9343,15607,24571,131071,579583,1048447,1554733],[],21778083130075857555894260722675932221911,135,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x415 : PLift (Dead s415) := ⟨endWheel 536866806 [2096893,4194271,4636663,33554167,47694991,67108351,199005823,306151423] emptyKnown (by decide +kernel)⟩
def s416 : Node := ⟨[127,191,6121,9343,15607,24571,131071,579583,1048447],[],10889048568839587993985368404224018788789,134,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v416 : WindowCase := ⟨s416,8522758416,[2096893,4194271,4636663,6241033,12535807,33292033,33554167,47694991,67108351,99356671,191060893,306151423,398011903,532610821,536866807,593492863,593908387,1073733343,1166529607,1186985983,1197169663,1526239711,1585222381,2147483647,3052479487,3209166847,4260888607,4261412863,6408105007,6418333183,6418333693,7320128383],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h416 : PLift (header v416=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b416_0 : PLift (piece v416 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b416_1 : PLift (piece v416 1 1=true) := ⟨by decide +kernel⟩
lemma x416 : Dead s416 := close_halves v416 emptyKnown h416.down b416_0.down b416_1.down
def s417 : Node := ⟨[127,191,283,9343,15607,131071,783487,786271,1048447],[],21778079218822054852647306784297899560083,135,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x417 : PLift (Dead s417) := ⟨endWheel 147214302 [4194271,4600447,33292033,33554167,47694991,55350271,67108351,99356671] emptyKnown (by decide +kernel)⟩
def s418 : Node := ⟨[127,191,283,8191,9343,15607,131071,783487,786271],[],170141406176346015867310498165557338899,128,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x418 : PLift (Dead s418) := ⟨endRun 3 (by decide +kernel)⟩
def s419 : Node := ⟨[127,191,283,9343,15607,24571,131071,783487,1048447],[],680565841148505680337182695275526745983,130,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x419 : PLift (Dead s419) := ⟨endWheel 33554166 [2096893,4194271,4600447,6241033,33292033] emptyKnown (by decide +kernel)⟩
def s420 : Node := ⟨[191,283,9343,15607,131071,786271,1048447,1554733],[],340282703243169145912806026475400983511,129,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x420 : PLift (Dead s420) := ⟨endWheel 67108350 [2096893,4194271,33554167,47694991,55350271] emptyKnown (by decide +kernel)⟩
def s421 : Node := ⟨[127,191,283,6121,9343,15607,131071,786271,1048447],[],170141461056035132367294115699031947189,128,2096893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x421 : PLift (Dead s421) := ⟨endWheel 33554166 [2096893,4194271,4600447,12535807,33292033] emptyKnown (by decide +kernel)⟩
def s422 : Node := ⟨[127,191,283,6121,8191,9343,15607,24571,131071],[],41538535089380533561113993522368617,116,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x422 : PLift (Dead s422) := ⟨endWheel 2096892 [262111,388111,499423,524221,524287,579583,776221,783487,786271,1048447,1048573,1554733] (addKnown x372 (addKnown x373 (addKnown x375 (addKnown x377 (addKnown x378.down (addKnown x379 (addKnown x380.down (addKnown x381 (addKnown x382 (addKnown x383.down (addKnown x384.down (addKnown x387.down (addKnown x388.down (addKnown x389.down (addKnown x390.down (addKnown x402.down (addKnown x403 (addKnown x407 (addKnown x408.down (addKnown x409.down (addKnown x410.down (addKnown x411.down (addKnown x413.down (addKnown x414.down (addKnown x415.down (addKnown x416 (addKnown x417.down (addKnown x418.down (addKnown x419.down (addKnown x420.down (addKnown x421.down emptyKnown))))))))))))))))))))))))))))))) (by decide +kernel)⟩
def s423 : Node := ⟨[9343,262111,3459373,6241033,63926143,2147483647,6418333693],[],11972621413066447954053235806089945302981457199308897,174,9720307711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x423 : PLift (Dead s423) := ⟨endRun 3 (by decide +kernel)⟩
def s424 : Node := ⟨[127,6121,8191,9343,15607,24571,216211],[],1267659298240172593154668045649,101,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v424 : WindowCase := ⟨s424,9720307710,[262111,499423,524221,524287,783487,786271,1048447,1048573,1554733,1729687,2096893,3459373,6241033,12535807,16777183,27675007,55350013,63926143,191060893,199005823,306151423,394902181,398011903,401096887,532610821,612228103,1166529607,1579608727,1585222381,1610283007,2130434143,2147477503,2147483647,3184091167,3209166847,4260888607,4261412863,6418333183,6418333693,7320128383,8182546303,8588877823],[s423]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h424 : PLift (header v424=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b424_0 : PLift (piece v424 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b424_1 : PLift (piece v424 1 1=true) := ⟨by decide +kernel⟩
lemma x424 : Dead s424 := close_halves v424 (addKnown x423.down emptyKnown) h424.down b424_0.down b424_1.down
def s425 : Node := ⟨[9343,15607,24571,524221,524287,443453641,794851327],[],89202980798653217197699061876292299127758783,147,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x425 : PLift (Dead s425) := ⟨endWheel 406963879422 [39182374423,74657894911,196341553663,206116487167,274842779647] emptyKnown (by decide +kernel)⟩
def s426 : Node := ⟨[283,9343,15607,24571,524221,524287,783487,794851327],[],44601490499904180357532212717839849131781123,146,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x426 : PLift (Dead s426) := ⟨endRun 3 (by decide +kernel)⟩
def s427 : Node := ⟨[283,9343,524221,524287,786271,191060893,794851327],[],22300745234013712597344506109435184144157171,145,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x427 : PLift (Dead s427) := ⟨endRun 3 (by decide +kernel)⟩
def s428 : Node := ⟨[9343,524221,524287,786271,191060893,878683303],[],87112286080822191507479393057575984770593,137,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x428 : PLift (Dead s428) := ⟨endRun 3 (by decide +kernel)⟩
def s429 : Node := ⟨[283,6121,9343,15607,524221,524287,786271,397425661],[],5575186302612958716273538992049686889373987,143,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x429 : PLift (Dead s429) := ⟨endWheel 102693339102 [2147483647,2261391871,3209166847,6418333693,7320128383,39182374423,56762138623,74657894911] emptyKnown (by decide +kernel)⟩
def s430 : Node := ⟨[283,6121,524221,524287,786271,198712831,1166529607],[],22300745247447662209805727700911555418541039,145,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x430 : PLift (Dead s430) := ⟨endWheel 102693339102 [1610283007,2147483647,3209166847,6418333693,56762138623] emptyKnown (by decide +kernel)⟩
def s431 : Node := ⟨[283,6121,9343,15607,524221,524287,786271,198712831],[],2787593158320604073416489086493787763873377,142,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x431 : PLift (Dead s431) := ⟨endWheel 7320128382 [1610283007,2147483647,2261391871,3209166847,6418333693] emptyKnown (by decide +kernel)⟩
def s432 : Node := ⟨[283,6121,15607,524221,524287,786271,306151423,794851327],[],365375410632984532299941602906394098473654554849,159,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x432 : PLift (Dead s432) := ⟨endWheel 56762138622 [1610283007,2147483647,2261391871,3209166847,6418333693] emptyKnown (by decide +kernel)⟩
def s433 : Node := ⟨[283,6121,15607,24571,524221,1048573,3104887,306151423],[],89202980873750056322722560209640618512292551,147,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x433 : PLift (Dead s433) := ⟨endWheel 77004334590 [2147477503,2147483647,2261391871,3209166847,6418333693,28117856671,38010026653,56762138623] emptyKnown (by decide +kernel)⟩
def s434 : Node := ⟨[283,6121,9343,15607,24571,524221,1048573,3104887],[],2722258946689419033741342041838793931591,132,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x434 : PLift (Dead s434) := ⟨endWheel 7320128382 [2147477503,2147483647,2261391871,3209166847,6418333693] emptyKnown (by decide +kernel)⟩
def s435 : Node := ⟨[191,9343,15607,524221,524287,786271,1554733,4636663],[],11150372603903810824360557754338089198331241,144,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x435 : PLift (Dead s435) := ⟨endWheel 103058112510 [3052479487,39182374423,74657894911,76020224767,102529240063] emptyKnown (by decide +kernel)⟩
def s436 : Node := ⟨[9343,388111,579583,786271,1048447,1048573,12535807,63926143],[],374144419260003413173653234819949943999573746061363,169,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x436 : PLift (Dead s436) := ⟨endWheel 9723761360940 [6418333183,8182546303,8588877823,12717621247,25435242493,103058112511,137422045183,313498161247,464143497343,693125628031,824464900087,1099376361463,2198746432261,3645674439943,4861880680471,8795010891703,8796067856383] emptyKnown (by decide +kernel)⟩
def s437 : Node := ⟨[9343,15607,524287,579583,783487,786271,2096893,99356287],[],1461501637445662351120143784233171073255271488379,161,1585222381⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x437 : PLift (Dead s437) := ⟨endWheel 261809672406 [58560952327,74657894911,97823052871,103058112511,195646105741] emptyKnown (by decide +kernel)⟩
def s438 : Node := ⟨[127,191,283,6121,8191,9343,15607,24571],[],316916290326468353496303480727,99,262111⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v438 : WindowCase := ⟨s438,1585222380,[262111,388111,499423,524221,524287,579583,776221,783487,786271,1048447,1048573,1554733,2096893,3104887,4600447,4636663,6209773,6241033,12535807,16777183,47694991,55350271,63926143,99356287,99356671,147214303,191060893,198712831,199005823,294428671,306151423,394902181,397425151,397425661,398011903,400504843,401096887,442802167,443453641,532610821,593421001,593492863,593908387,612228103,794851327,878683303,1121862373,1166529607,1177714687,1186985983,1187816011,1197169663,1312175911,1526239711,1579608727],[s425,s426,s427,s428,s429,s430,s431,s432,s433,s434,s435,s436,s437]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h438 : PLift (header v438=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b438_0 : PLift (piece v438 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b438_1 : PLift (piece v438 1 1=true) := ⟨by decide +kernel⟩
lemma x438 : Dead s438 := close_halves v438 (addKnown x425.down (addKnown x426.down (addKnown x427.down (addKnown x428.down (addKnown x429.down (addKnown x430.down (addKnown x431.down (addKnown x432.down (addKnown x433.down (addKnown x434.down (addKnown x435.down (addKnown x436.down (addKnown x437.down emptyKnown))))))))))))) h438.down b438_0.down b438_1.down
def s439 : Node := ⟨[127,191,283,6121,6143,8191,9343,15607],[],79232297076858699097626970091,97,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x439 : PLift (Dead s439) := ⟨endWheel 262110 [24571,49141,71881,131071,216211] (addKnown x422.down (addKnown x424 (addKnown x438 emptyKnown))) (by decide +kernel)⟩
def s440 : Node := ⟨[191,1951,6121,9343,16381,24571,71881],[],158456420435590558448297629441,98,249727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x440 : PLift (Dead s440) := ⟨endWheel 95876040 [3995647,12535807,33548287,36803071,63918661] emptyKnown (by decide +kernel)⟩
def s441 : Node := ⟨[127,6121,9343,16381,24571,131071,216211,524287,3995647],[],44601494934866078937203049123266356189554203,146,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v441 : WindowCase := ⟨s441,616034676726,[12535807,16777183,27675007,33292033,33548287,55350013,66572383,67108351,306151423,398011903,536866807,2147483647,3209166847,4059577351,4261412863,4294148101,6418333183,6418333693,7320128383,8522760703,9720307711,12834316927,12879921631,17042530303,25468097653,38201369113,38874111481,48914710573,58309980661,68718952447,77004334591,102693339103,103057457311,113356826623,130905387013,137412739231,155524923391,206116487167,226713657343,274825478461,308017338367,410770222591],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h441 : PLift (header v441=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b441_0 : PLift (piece v441 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b441_1 : PLift (piece v441 1 1=true) := ⟨by decide +kernel⟩
lemma x441 : Dead s441 := close_halves v441 emptyKnown h441.down b441_0.down b441_1.down
def s442 : Node := ⟨[24571,216211,524287,4194271,12535807,33548287,255721471,9720307711],[],3138550867694437402716170862952252797239978684657579767361,192,102693339103⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x442 : PLift (Dead s442) := ⟨endRun 2 (by decide +kernel)⟩
def s443 : Node := ⟨[127,24571,216211,524287,4194271,12535807,33548287,306151423,2147483647,4091543551],[],431359146690502623229801103318758374023407461156935479483945099343297,229,102693339103⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x443 : PLift (Dead s443) := ⟨endWheel 1244199383070 [130929393631,137437872127,206116487167,261858787261,815128314367] emptyKnown (by decide +kernel)⟩
def s444 : Node := ⟨[1951,24571,216211,524287,4194271,12535807,33548287,306151423,2147483647,4261412863],[],6901746347115282811817632792141643314700532516396652822349216864773793,233,102693339103⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x444 : PLift (Dead s444) := ⟨endWheel 3455612198910 [130905415873,137437872127,206116487167,261858787327,1047435149311] emptyKnown (by decide +kernel)⟩
def s445 : Node := ⟨[16381,24571,216211,524287,12535807,33554167,255721471,9720307711],[],12259964326995435866219660876192151758020577231671436411,184,102693339103⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x445 : PLift (Dead s445) := ⟨endRun 2 (by decide +kernel)⟩
def s446 : Node := ⟨[1951,16381,24571,216211,524287,306151423,2147483647,6418333183,8522758417],[],822752278671956728953498692410561198701045534460211537871559859,210,102693339103⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x446 : PLift (Dead s446) := ⟨endWheel 1047435149310 [206116487167,261810839551,261858787327,824314984447,1047243358207] emptyKnown (by decide +kernel)⟩
def s447 : Node := ⟨[216211,524287,12535807,306151423,2147483647,8522758417,12879921631,32732348413],[],862718293349088504718203120724002493253655811003953676056020090505833,230,102693339103⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x447 : PLift (Dead s447) := ⟨endRun 2 (by decide +kernel)⟩
def s448 : Node := ⟨[9343,131071,6241033,16777183,27675007,63918661,2147483647,6418333183],[],803469022135339020741386395670682862481104909851933640460813,200,102693339103⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x448 : PLift (Dead s448) := ⟨endWheel 464309570238462 [226713657343,523621670911,1099503239167,119932973857537,160511517711367] emptyKnown (by decide +kernel)⟩
def s449 : Node := ⟨[127,1951,6121,9343,16381,24571,131071,216211,524287],[],21778079149114954350692928789628478423099,135,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v449 : WindowCase := ⟨s449,102693339102,[4194271,6241033,7928863,12535807,16777183,27675007,33292033,33548287,33554167,55350013,63918661,66572383,67108351,95876041,255721471,306151423,398011903,511442941,536866807,1022698591,1073733343,1528585087,1585222381,2147483647,3033286033,3209166847,4091543551,4261412863,4294148101,6418333183,6418333693,7320128383,8522758417,8522760703,9720307711,12176257333,12834316927,12879921631,16366174207,17042530303,24457361407,25468097653,32726354431,32732348413,38201369113,38874111481,48914722783,49088532991,53993940607,58309980661,65452708861,65452709887,68718952447,77004334591,97410058663],[s442,s443,s444,s445,s446,s447,s448]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h449 : PLift (header v449=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b449_0 : PLift (piece v449 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b449_1 : PLift (piece v449 1 1=true) := ⟨by decide +kernel⟩
lemma x449 : Dead s449 := close_halves v449 (addKnown x442.down (addKnown x443.down (addKnown x444.down (addKnown x445.down (addKnown x446.down (addKnown x447.down (addKnown x448.down emptyKnown))))))) h449.down b449_0.down b449_1.down
def s450 : Node := ⟨[127,1951,9343,16381,24571,131071,783487,3459373],[],85070601582305558162380304558370749117,127,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x450 : PLift (Dead s450) := ⟨endWheel 95876040 [33292033,33548287,63918661,66572383,67108351] emptyKnown (by decide +kernel)⟩
def s451 : Node := ⟨[127,9343,16381,24571,131071,783487,1729687,3995647],[],87112299400007641805598020475635138590631,137,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x451 : PLift (Dead s451) := ⟨endWheel 536866806 [33292033,33548287,66572383,67108351,306151423] emptyKnown (by decide +kernel)⟩
def s452 : Node := ⟨[127,1951,9343,16381,24571,131071,783487,1729687],[],42535313086820459655900968716196439623,126,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x452 : PLift (Dead s452) := ⟨endWheel 2147483646 [4194271,6241033,7928863,33292033,33548287,33554167,63918661,66572383,67108351,95876041,255721471,306151423,511442941,536866807,1022698591,1073733343,1585222381] emptyKnown (by decide +kernel)⟩
def s453 : Node := ⟨[127,9343,16381,24571,131071,216211,783487,3995647],[],10889043720381232120279653836247569039843,134,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x453 : PLift (Dead s453) := ⟨endWheel 33554166 [4194271,6241033,27675007,33292033,33548287] emptyKnown (by decide +kernel)⟩
def s454 : Node := ⟨[127,1951,9343,16381,24571,131071,216211,783487],[],5316917209769477600665325198777321219,123,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x454 : PLift (Dead s454) := ⟨endWheel 33548286 [4194271,6241033,7928863,27675007,33292033] emptyKnown (by decide +kernel)⟩
def s455 : Node := ⟨[9343,16381,131071,216211,786271,1554733,3995647],[],5444518382896386671706557319718339335131,133,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x455 : PLift (Dead s455) := ⟨endWheel 2147483646 [27675007,33548287,55350013,67108351,199005823,306151423,536866807,1610283007] emptyKnown (by decide +kernel)⟩
def s456 : Node := ⟨[1951,9343,16381,131071,216211,786271,1554733],[],2658456906986740919930988230634608123,122,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x456 : PLift (Dead s456) := ⟨endWheel 4294148100 [4194271,27675007,33548287,33554167,55350013,63918661,67108351,199005823,255721471,306151423,511442941,536866807,1022698591,1073733343,1610283007,2147483647,4091543551] emptyKnown (by decide +kernel)⟩
def s457 : Node := ⟨[127,1951,6121,9343,16381,131071,786271,3459373],[],21267650491689833326436193686528966111,125,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v457 : WindowCase := ⟨s457,9720307710,[12535807,33292033,33548287,63918661,66572383,67108351,255721471,306151423,398011903,511442941,536866807,1022698591,1528585087,1610283007,2147483647,3033286033,3209166847,4091543551,4261412863,4294148101,6418333183,6418333693,7320128383,8522760703],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h457 : PLift (header v457=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b457_0 : PLift (piece v457 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b457_1 : PLift (piece v457 1 1=true) := ⟨by decide +kernel⟩
lemma x457 : Dead s457 := close_halves v457 emptyKnown h457.down b457_0.down b457_1.down
def s458 : Node := ⟨[127,6121,9343,16381,131071,786271,1729687,3995647],[],21778074948422080706543032528268723486573,135,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x458 : PLift (Dead s458) := ⟨endWheel 306151422 [12535807,33292033,33548287,66572383,67108351] emptyKnown (by decide +kernel)⟩
def s459 : Node := ⟨[127,1951,6121,9343,16381,131071,786271,1729687],[],10633828319761850698639158179551967309,124,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x459 : PLift (Dead s459) := ⟨endWheel 67108350 [4194271,7928863,12535807,33292033,33548287,33554167,63918661,66572383] emptyKnown (by decide +kernel)⟩
def s460 : Node := ⟨[127,6121,9343,16381,131071,216211,786271,3995647],[],2722260942397836424533673205597029389569,132,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x460 : PLift (Dead s460) := ⟨endWheel 33554166 [4194271,12535807,27675007,33292033,33548287] emptyKnown (by decide +kernel)⟩
def s461 : Node := ⟨[127,1951,6121,9343,16381,131071,216211,786271],[],1329229308449464846185160106515866977,121,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x461 : PLift (Dead s461) := ⟨endWheel 33548286 [4194271,7928863,12535807,27675007,33292033] emptyKnown (by decide +kernel)⟩
def s462 : Node := ⟨[9343,16381,24571,131071,1554733,3459373,3995647],[],2722260292919456503577686555709690319833,132,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x462 : PLift (Dead s462) := ⟨endWheel 306151422 [4194271,33548287,33554167,67108351,199005823] emptyKnown (by decide +kernel)⟩
def s463 : Node := ⟨[127,6121,9343,16381,24571,131071,3459373,3995647],[],1361131021934904027776264776493696882267,131,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x463 : PLift (Dead s463) := ⟨endWheel 33554166 [4194271,6241033,12535807,33292033,33548287] emptyKnown (by decide +kernel)⟩
def s464 : Node := ⟨[127,1951,6121,9343,16381,24571,131071,3459373],[],664614923138855298826821433159436411,120,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x464 : PLift (Dead s464) := ⟨endWheel 33548286 [4194271,6241033,7928863,12535807,33292033] emptyKnown (by decide +kernel)⟩
def s465 : Node := ⟨[127,1951,6121,9343,16381,24571,131071,216211],[],41538468718688341215198791481819077,116,249727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x465 : PLift (Dead s465) := ⟨endWheel 4194270 [524287,783487,786271,1048573,1554733,1729687,3459373,3995647] (addKnown x441 (addKnown x449 (addKnown x450.down (addKnown x451.down (addKnown x452.down (addKnown x453.down (addKnown x454.down (addKnown x455.down (addKnown x456.down (addKnown x457 (addKnown x458.down (addKnown x459.down (addKnown x460.down (addKnown x461.down (addKnown x462.down (addKnown x463.down (addKnown x464.down emptyKnown))))))))))))))))) (by decide +kernel)⟩
def s466 : Node := ⟨[283,6121,9343,16381,24571,249727,388111,4194271],[],680564778146931813171839121778643621741,130,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v466 : WindowCase := ⟨s466,4882572995070,[33548287,33554167,127860223,141345481,198712831,306151423,397425661,794851327,878683303,1073733343,2045763583,2147483647,3057157933,3209166847,6418333693,7320128383,9046110847,12715292581,12717621247,12834316927,12879921631,16366108543,25430585161,25435242493,48914526943,56762138623,74662379551,77004334591,86624988577,102693339103,137437872127,203444681311,205385062327,206116487167,298649518207,308017338367,313496591623,346563411967,406963879423,464143497343,497334749497,616034676727,821546712703,824314984447,1220643248767,1385999817247,1648629968767,1648629968893,2052384527317,3255114900991,3255711014911,3472999838221,3632776870237,4631608721407,4861864581631],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h466 : PLift (header v466=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b466_0 : PLift (piece v466 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b466_1 : PLift (piece v466 1 1=true) := ⟨by decide +kernel⟩
lemma x466 : Dead s466 := close_halves v466 emptyKnown h466.down b466_0.down b466_1.down
def s467 : Node := ⟨[1048573,2045763583,9720307711,68718952447,102693339103,1648629968767,7254870720511],[],452312848583370367992544797195751313510044350261050421623597811968847428381,249,7463677524727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x467 : PLift (Dead s467) := ⟨endRun 2 (by decide +kernel)⟩
def s468 : Node := ⟨[24571,1048573,55350271,2147483647,6418333693,17042530303,74662379551,1099503239167],[],7067388259114610699178578784809630242879507947281426343003868079854273421,243,7463677524727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x468 : PLift (Dead s468) := ⟨endRun 2 (by decide +kernel)⟩
def s469 : Node := ⟨[1048573,55350271,2147483647,17042530303,103057457311,298649518207,821546712703],[],13803492693583695825783454871598804711546581477538667609394698445019101,234,7463677524727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x469 : PLift (Dead s469) := ⟨endRun 2 (by decide +kernel)⟩
def s470 : Node := ⟨[1048573,55350271,2147483647,6418333693,17042530303,298649518207,824459658487],[],862718293348984699332099311123702439845134565811436741105158979860527,230,7463677524727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x470 : PLift (Dead s470) := ⟨endRun 2 (by decide +kernel)⟩
def s471 : Node := ⟨[127,6121,9343,16381,24571,131071,249727,1048573,55350271],[],1427247694142062307618477609172738360100267637,151,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v471 : WindowCase := ⟨s471,7463677524726,[2045763583,2147477503,2147483647,3057157933,3209166847,4261412863,4294148101,6418333693,7320128383,8522760703,9720307711,12834316927,12879921631,17042530303,25468097653,38201369113,38874111481,48914526943,58309980661,68718952447,74662379551,77004334591,102693339103,103057457311,137412739231,155524923391,206116487167,272729643007,274825478461,298649518207,308017338367,313498161247,410770222591,519623950081,616034676727,621985783711,821546712703,824314984447,824459658487,932959690591,1099500093463,1099503239167,1635750047263,1648629968767,1648629968893,1813717680127,4328802696961,4397207655391,4928277413887,6544179744481,6571170266623,6572323561471,6594519875071,7254870720511,7463677524607],[s467,s468,s469,s470]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h471 : PLift (header v471=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b471_0 : PLift (piece v471 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b471_1 : PLift (piece v471 1 1=true) := ⟨by decide +kernel⟩
lemma x471 : Dead s471 := close_halves v471 (addKnown x467.down (addKnown x468.down (addKnown x469.down (addKnown x470.down emptyKnown)))) h471.down b471_0.down b471_1.down
def s472 : Node := ⟨[191,283,6121,24571,131071,249727,1048573,66572383,306151423],[],1461501638478710058626897936507782587442886333059,161,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v472 : WindowCase := ⟨s472,19447611907230,[2045763583,2147477503,2147483647,3057157933,3204439087,3209166847,6418333693,9046110847,48914526943,56762138623,68718952447,77004334591,102693339103,103057457311,203445202447,206116487167,226714714111,308017338367,410770222591,616034676727,821546712703,824459658487,1099500093463,1099503239167,1230257782783,1640672812291,1813717712887,2411518001791,3259916450743,3472999838221,3632776870237,4928277413887,6562659958783,6562691249167,6572323561471,8796067856383,9723778138111,9807213884431,12522118897663,13842811125151,14509741703167,14531107480951],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h472 : PLift (header v472=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b472_0 : PLift (piece v472 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b472_1 : PLift (piece v472 1 1=true) := ⟨by decide +kernel⟩
lemma x472 : Dead s472 := close_halves v472 emptyKnown h472.down b472_0.down b472_1.down
def s473 : Node := ⟨[191,283,6121,9343,24571,131071,249727,1048573,66572383],[],44601490577773953635195441899978406157788419,146,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x473 : PLift (Dead s473) := ⟨endWheel 3204439086 [1197169663,2045763583,2147477503,2147483647,3057157933] emptyKnown (by decide +kernel)⟩
def s474 : Node := ⟨[191,6121,9343,16381,24571,249727,1048573,67108351,294428671],[],5846006553855900293040522415031685832452096251701,163,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v474 : WindowCase := ⟨s474,467799375870,[2045763583,2147477503,2147483647,3057157933,3204439087,3209166847,6418333693,7320128383,9421717471,12834316927,12879921631,18843434941,37686869881,48914526943,74662379551,76604829163,77004334591,102693339103,116928429811,175389075691,206116487167,298649518207,308017338367,313498161247],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h474 : PLift (header v474=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b474_0 : PLift (piece v474 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b474_1 : PLift (piece v474 1 1=true) := ⟨by decide +kernel⟩
lemma x474 : Dead s474 := close_halves v474 emptyKnown h474.down b474_0.down b474_1.down
def s475 : Node := ⟨[306151423,2147477503,9046110847,102693339103,206116487167,406890411007,2199006445567],[],28948022309329448002576059857984639823413532670457766153047395227803532705119,255,2666346051367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x475 : PLift (Dead s475) := ⟨endRun 2 (by decide +kernel)⟩
def s476 : Node := ⟨[1048573,306151423,2147483647,9046110847,102693339103,206116487167,406890411007,2199006445567],[],30354201441027475708784913969782996925618507294163542874078397847183072618675208163,275,2666346051367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x476 : PLift (Dead s476) := ⟨endRun 3 (by decide +kernel)⟩
def s477 : Node := ⟨[127,191,283,6121,16381,24571,249727,1048573,67108351,306151423],[],23384026218464713657189898077716568719574462759831,165,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v477 : WindowCase := ⟨s477,2666346051366,[1177499041,1177714687,1197169663,2045763583,2147477503,2147483647,2354998081,3057157933,3204439087,3209166847,3541768771,4261412863,4709996167,4710858751,6357662671,6418333693,7064850487,9046110847,12834316927,12879921631,17042530303,25468097653,38010136831,38201369113,48914526943,56762138623,76604829163,77004334591,102693339103,152040547327,206116487167,226714714111,272729643007,301439754751,301494960127,308017338367,406890411007,519623950081,610323196927,616034676727,813780822013,821546712703,824314984447,1205759017471,1216324377607,1220646393853,1230257782783,1244199383071,1635750047263,1640672812291,1648629968767,1648629968893,1813717712887,2199006445567,2432648755213],[s475,s476]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h477 : PLift (header v477=true) := ⟨by decide +kernel⟩
private def trees477 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass477 : PLift (trees477.Evidence v477 0 0) := ⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x477 : Dead s477 := OMA.SixtyOneDivision.end_tree v477 (addKnown x475.down (addKnown x476.down emptyKnown)) h477.down trees477 pass477.down
def s478 : Node := ⟨[127,191,283,6121,9343,16381,24571,249727,1048573,67108351],[],713623849329995829217900508468666832056450071,150,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v478 : WindowCase := ⟨s478,519623950080,[398011903,536866807,593908387,1177499041,1177714687,1197169663,2045763583,2147477503,2147483647,2354998081,3057157933,3204439087,3209166847,3541768771,4261412863,4709996167,4710858751,6357662671,6418333693,7064850487,7320128383,8080274863,9046110847,9720307711,12834316927,12879921631,17042530303,25468097653,38010136831,38201369113,38874111481,48914526943,56762138623,58309980661,74662379551,76604829163,77004334591,86624988577,102693339103,116928429811,150852730297,152040547327,155524923391,175389075691,206116487167,226714714111,272729643007,298649518207,301439754751,301494960127,308017338367,313498161247,346563411967,406890411007,467799375871],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h478 : PLift (header v478=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b478_0 : PLift (piece v478 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b478_1 : PLift (piece v478 1 1=true) := ⟨by decide +kernel⟩
lemma x478 : Dead s478 := close_halves v478 emptyKnown h478.down b478_0.down b478_1.down
def s479 : Node := ⟨[283,131071,127860223,2147477503,2147483647,7320128383,25435307773,824314984447],[],862718293348889339546117277135614145833637690605539095415177051157039,230,1648629968893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x479 : PLift (Dead s479) := ⟨endWheel 265164330545790 [14991622928383,19447611907231,66291082636447,67035580596223,70368542818303] emptyKnown (by decide +kernel)⟩
def s480 : Node := ⟨[283,16381,24571,127860223,2147477503,2147483647,7320128383,25435307773,1099503239167],[],3533694129558123659228493123742238919629737780733009005316060326232635199,242,1648629968893⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x480 : PLift (Dead s480) := ⟨endWheel 622323581031390 [3255719394943,14991622928383,19447611907231,66291082636447,67035580596223,70368542818303,265164330545791,622209630470143] emptyKnown (by decide +kernel)⟩
def s481 : Node := ⟨[283,6121,9343,16381,24571,131071,1048573,99356671,127860223],[],2923003278131915729022849822826669943385212420777,162,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v481 : WindowCase := ⟨s481,1648629968892,[2147477503,2147483647,3209166847,4294148101,6418333693,7320128383,12717653887,12834316927,12879921631,16366108543,25435307773,56762138623,68718952447,77004334591,86624988577,102693339103,103057457311,137412739231,206116487167,274825478461,308017338367,313498161247,346563411967,410770222591,616034676727,821546712703,824314984447,824459658487,1099500093463,1099503239167,1385999817247,1648629968767],[s479,s480]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h481 : PLift (header v481=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b481_0 : PLift (piece v481 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b481_1 : PLift (piece v481 1 1=true) := ⟨by decide +kernel⟩
lemma x481 : Dead s481 := close_halves v481 (addKnown x479.down (addKnown x480.down emptyKnown)) h481.down b481_0.down b481_1.down
def s482 : Node := ⟨[6121,9343,16381,24571,131071,1048573,99356671,141345481],[],11417981563722631290039024715233194243603734493,154,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x482 : PLift (Dead s482) := ⟨endWheel 12879921630 [2147477503,2147483647,3209166847,4294148101,6418333693,7320128383,12717653887,12834316927] emptyKnown (by decide +kernel)⟩
def s483 : Node := ⟨[191,6121,16381,24571,131071,1048573,127860223,294428671,306151423],[],191561943487343806778908824894474381352106923947727669,178,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x483 : PLift (Dead s483) := ⟨endWheel 4294148100 [1197169663,2147477503,2147483647,3204439087,3209166847] emptyKnown (by decide +kernel)⟩
def s484 : Node := ⟨[127,191,283,6121,16381,24571,131071,1048573,127860223,306151423],[],23384026384029100750995687086235918037262325426199,165,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x484 : PLift (Dead s484) := ⟨endWheel 2147477502 [398011903,593908387,1177499041,1177714687,1197169663] emptyKnown (by decide +kernel)⟩
def s485 : Node := ⟨[127,191,283,6121,9343,16381,24571,131071,1048573,127860223],[],713623854382619963574537115402211219583787159,150,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x485 : PLift (Dead s485) := ⟨endWheel 2147477502 [398011903,593908387,1177499041,1177714687,1197169663] emptyKnown (by decide +kernel)⟩
def s486 : Node := ⟨[127,191,6121,16381,24571,131071,1048573,141345481,306151423],[],91343853130772359060294488505941768049483768291,157,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x486 : PLift (Dead s486) := ⟨endWheel 3204439086 [398011903,593908387,1197169663,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s487 : Node := ⟨[127,191,6121,9343,16381,24571,131071,1048573,141345481],[],2787593183262147211056181849303421133816931,142,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x487 : PLift (Dead s487) := ⟨endRun 2 (by decide +kernel)⟩
def s488 : Node := ⟨[127,191,283,6121,16381,24571,131071,249727,1048573,306151423],[],45671926888508830797549132610103746680399648151,156,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x488 : PLift (Dead s488) := ⟨endWheel 2045763582 [398011903,593908387,1177499041,1177714687,1197169663] emptyKnown (by decide +kernel)⟩
def s489 : Node := ⟨[127,191,283,6121,9343,16381,24571,131071,249727,1048573],[],1393796601491994391747450887975128912711191,141,398011903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x489 : PLift (Dead s489) := ⟨endWheel 2045763582 [398011903,593908387,1177499041,1177714687,1197169663] emptyKnown (by decide +kernel)⟩
def s490 : Node := ⟨[127,191,283,6121,9343,16381,24571,131071,249727,1048573],[],1393796601491994391747450887975128912711191,141,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x490 : PLift (Dead s490) := ⟨endWheel 398011902 [55350271,66572383,67108351,99356671,127860223,141345481,294428671,306151423] (addKnown x471 (addKnown x472 (addKnown x473.down (addKnown x474 (addKnown x477 (addKnown x478 (addKnown x481 (addKnown x482.down (addKnown x483.down (addKnown x484.down (addKnown x485.down (addKnown x486.down (addKnown x487.down (addKnown x488.down (addKnown x489.down emptyKnown))))))))))))))) (by decide +kernel)⟩
def s491 : Node := ⟨[191,283,9343,16381,24571,249727,524287,1554733,4194271],[],44601494461687882960748974585960088680399471,146,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v491 : WindowCase := ⟨s491,346563411966,[16777183,33548287,33554167,55350271,127860223,141345481,199005823,306151423,442802167,1073733343,1187816011,2045763583,2147483647,3541768771,8080274863,9046110847,12879921631,16366108543,74662379551,76020224767,86624988577,112637295817,116928429811,125313013543,137437872127,175389075691,203744650183,206116487167,226714714111,298649518207,313496591623,338300855587],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h491 : PLift (header v491=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b491_0 : PLift (piece v491 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b491_1 : PLift (piece v491 1 1=true) := ⟨by decide +kernel⟩
lemma x491 : Dead s491 := close_halves v491 emptyKnown h491.down b491_0.down b491_1.down
def s492 : Node := ⟨[191,9343,16381,24571,249727,1554733,4194271,4636663],[],1393796654958465345120702223959008496965413,141,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x492 : PLift (Dead s492) := ⟨endWheel 593492862 [33548287,33554167,127860223,199005823,306151423] emptyKnown (by decide +kernel)⟩
def s493 : Node := ⟨[127,191,283,9343,16381,249727,783487,786271,4194271],[],174224588155210733177150819723430694068049,138,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v493 : WindowCase := ⟨s493,8080274862,[33548287,33554167,55350271,66572383,99356671,127860223,141345481,294428671,306151423,442802167,443453641,1073733343,1177499041,1177714687,1610283007,2045763583,2147483647,2354998081,3184091167,3541768771,4261412863,4709996167,4710858751,6357662671],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h493 : PLift (header v493=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b493_0 : PLift (piece v493 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b493_1 : PLift (piece v493 1 1=true) := ⟨by decide +kernel⟩
lemma x493 : Dead s493 := close_halves v493 emptyKnown h493.down b493_0.down b493_1.down
def s494 : Node := ⟨[191,9343,16381,131071,249727,783487,786271,4600447],[],696898367290740537572580648473843954469283,140,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x494 : PLift (Dead s494) := ⟨endWheel 536866806 [33548287,67108351,127860223,147214303,306151423] emptyKnown (by decide +kernel)⟩
def s495 : Node := ⟨[6121,9343,16381,24571,131071,524287,579583,3104887,3995647],[],2923003575184670059835586607389852195390008486879,162,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x495 : PLift (Dead s495) := ⟨endWheel 3209166846 [12535807,16777183,33548287,67108351,306151423,536866807,1186985983,2147483647] emptyKnown (by decide +kernel)⟩
def s496 : Node := ⟨[1951,6121,9343,16381,24571,524287,579583,3104887,4194271],[],45671931403559678209651959252042235991211040607,156,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v496 : WindowCase := ⟨s496,261810839550,[12535807,16777183,33548287,33554167,63918661,95876041,255721471,306151423,511442941,1022698591,1073733343,1186985983,1528585087,2147483647,3209166847,4091543551,6418333183,6418333693,7320128383,12115269073,12834316927,12879921631,16366174207,24457361407,32726354431,32732348413,38010026653,48914722783,49088532991,65452708861,65452709887,77004334591,102693339103,130905415873,130905419647,130929393631,137437872127,151934205823,193844305183,205385062327,206116487167,249410615221],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h496 : PLift (header v496=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b496_0 : PLift (piece v496 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b496_1 : PLift (piece v496 1 1=true) := ⟨by decide +kernel⟩
lemma x496 : Dead s496 := close_halves v496 emptyKnown h496.down b496_0.down b496_1.down
def s497 : Node := ⟨[1951,6121,9343,16381,24571,131071,524287,3104887,4636663],[],11417983110627348952853584787534056666191729527,154,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v497 : WindowCase := ⟨s497,24457361406,[12535807,16777183,33548287,63918661,67108351,95876041,255721471,306151423,511442941,536866807,593492863,1022698591,1528585087,2147483647,3209166847,4091543551,4294148101,6418333183,6418333693,7320128383,12115269073,12834316927,12879921631,16366174207],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h497 : PLift (header v497=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b497_0 : PLift (piece v497 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b497_1 : PLift (piece v497 1 1=true) := ⟨by decide +kernel⟩
lemma x497 : Dead s497 := close_halves v497 emptyKnown h497.down b497_0.down b497_1.down
def s498 : Node := ⟨[1951,6121,9343,16381,24571,131071,524287,579583,6209773],[],2854495933614662385579765882610064788250586053,152,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v498 : WindowCase := ⟨s498,32726354430,[12535807,16777183,33548287,63918661,67108351,95876041,255721471,306151423,511442941,536866807,1022698591,1186985983,1528585087,2147483647,3209166847,4091543551,4294148101,6418333183,6418333693,7320128383,12834316927,12879921631,16366174207,24457361407],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h498 : PLift (header v498=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b498_0 : PLift (piece v498 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b498_1 : PLift (piece v498 1 1=true) := ⟨by decide +kernel⟩
lemma x498 : Dead s498 := close_halves v498 emptyKnown h498.down b498_0.down b498_1.down
def s499 : Node := ⟨[1951,6121,9343,16381,24571,131071,524287,579583,3104887],[],1427248196646323182888585871328874055492366207,151,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x499 : PLift (Dead s499) := ⟨endWheel 95876040 [12535807,16777183,33548287,63918661,67108351] emptyKnown (by decide +kernel)⟩
def s500 : Node := ⟨[6121,9343,16381,24571,388111,524287,579583,3995647,4194271],[],11692015278804180514394944794126437652497698049687,164,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x500 : PLift (Dead s500) := ⟨endWheel 1073733342 [12535807,16777183,33548287,33554167,198712831,306151423,397425661,794851327] emptyKnown (by decide +kernel)⟩
def s501 : Node := ⟨[6121,9343,16381,24571,131071,388111,524287,3995647,4636663],[],2923003886193831829328906590204183854932695383407,162,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x501 : PLift (Dead s501) := ⟨endWheel 306151422 [12535807,16777183,33548287,67108351,198712831] emptyKnown (by decide +kernel)⟩
def s502 : Node := ⟨[1951,6121,9343,16381,24571,388111,524287,4194271,4636663],[],45671936263077888452513718498662338683331541231,156,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v502 : WindowCase := ⟨s502,12834316926,[12535807,16777183,33548287,33554167,63918661,95876041,198712831,255721471,306151423,397425661,511442941,593492863,794851327,1022698591,1073733343,1528585087,2147483647,3209166847,4091543551,6418333183,6418333693,7320128383,12715292581,12717621247],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h502 : PLift (header v502=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b502_0 : PLift (piece v502 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b502_1 : PLift (piece v502 1 1=true) := ⟨by decide +kernel⟩
lemma x502 : Dead s502 := close_halves v502 emptyKnown h502.down b502_0.down b502_1.down
def s503 : Node := ⟨[1951,6121,9343,16381,24571,388111,524287,579583,4194271],[],5708993264156457310564355983734469000895977271,153,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x503 : PLift (Dead s503) := ⟨endWheel 95876040 [12535807,16777183,33548287,33554167,63918661] emptyKnown (by decide +kernel)⟩
def s504 : Node := ⟨[283,1951,6121,9343,16381,24571,131071,776221,1048573],[],348449198979406896831339467455827124981499,139,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x504 : PLift (Dead s504) := ⟨endWheel 1022698590 [12535807,33548287,63918661,67108351,70673023,95876041,99356287,255721471,306151423,397425151,511442941,536866807] emptyKnown (by decide +kernel)⟩
def s505 : Node := ⟨[283,1951,9343,16381,24571,131071,388111,783487,1048573],[],22300749001120615527876620250856124922605423,145,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x505 : PLift (Dead s505) := ⟨endWheel 198712830 [33548287,63918661,67108351,70673023,95876041] emptyKnown (by decide +kernel)⟩
def s506 : Node := ⟨[283,9343,16381,24571,524287,783487,3995647,4194271,6209773],[],11692014880375974827219120595419609744943933036527,164,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x506 : PLift (Dead s506) := ⟨endWheel 1073733342 [16777183,33548287,33554167,306151423,443453641] emptyKnown (by decide +kernel)⟩
def s507 : Node := ⟨[283,1951,6121,9343,16381,131071,388111,786271,1048573],[],5575187275475717868049866820082895205288709,143,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x507 : PLift (Dead s507) := ⟨endWheel 198712830 [12535807,33548287,63918661,67108351,70673023] emptyKnown (by decide +kernel)⟩
def s508 : Node := ⟨[283,6121,9343,16381,524287,786271,3995647,4194271,6209773],[],2923003733303725318506147766657671955542077483141,162,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x508 : PLift (Dead s508) := ⟨endWheel 1073733342 [12535807,16777183,33548287,33554167,306151423] emptyKnown (by decide +kernel)⟩
def s509 : Node := ⟨[283,6121,9343,16381,524287,786271,3104887,3995647,4194271],[],1461502102006982186466493641679726312866376006079,161,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x509 : PLift (Dead s509) := ⟨endWheel 1073733342 [12535807,16777183,33548287,33554167,306151423] emptyKnown (by decide +kernel)⟩
def s510 : Node := ⟨[283,1951,6121,9343,16381,524287,786271,4194271,6209773],[],1427248273852912456081704488096450458527140453,151,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x510 : PLift (Dead s510) := ⟨endWheel 70673022 [12535807,16777183,33548287,33554167,63918661] emptyKnown (by decide +kernel)⟩
def s511 : Node := ⟨[9343,579583,783487,67108351,3179401207,12879921631,16366174207],[],49039857307773427450877856427393567781300257434793066199,186,824459658487⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x511 : PLift (Dead s511) := ⟨endWheel 77790313447422 [1648629968767,2199006445567,6594519875071,11090010048511,26045654687743] emptyKnown (by decide +kernel)⟩
def s512 : Node := ⟨[1951,9343,16381,24571,131071,579583,776221,783487],[],87112287488636581734618640009013465398061,137,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v512 : WindowCase := ⟨s512,824459658486,[63918661,67108351,95876041,99356287,255721471,306151423,397425151,511442941,536866807,1022698591,1186985983,2147483647,3179401207,4091543551,4294148101,12717604831,12879921631,16366174207,32726354431,32732348413,49088532991,58560952327,65452708861,65452709887,68718952447,103057457311,130905419647,130929393631,137412739231,151934205823,206116487167,249410615221,261810839551,261858787261,261858787327,274825478461,523621670911,597301428223,607732187143,693125628031,813926709247,824314984447],[s511]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h512 : PLift (header v512=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b512_0 : PLift (piece v512 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b512_1 : PLift (piece v512 1 1=true) := ⟨by decide +kernel⟩
lemma x512 : Dead s512 := close_halves v512 (addKnown x511.down emptyKnown) h512.down b512_0.down b512_1.down
def s513 : Node := ⟨[6121,306151423,1186985983,12717604831,32726354431,824464900087,1099503239167],[],215679573337285890857374737336807620288047039646999640115080737401937,228,1648627872127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x513 : PLift (Dead s513) := ⟨endRun 2 (by decide +kernel)⟩
def s514 : Node := ⟨[16381,579583,776221,786271,67108351,255721471,306151423,3209166847],[],25108406941585667681210180219882611007378403705303698326601,195,1648627872127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x514 : PLift (Dead s514) := ⟨endWheel 26378045954046 [1648627872127,2199006445567,3599075966743,3645674439943,19444017403903] emptyKnown (by decide +kernel)⟩
def s515 : Node := ⟨[1951,786271,67108351,306151423,2147483647,3179401207,12834316927,151934205823],[],107839786668636230272864100186578025290920690976860719044261336593929,227,1648627872127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x515 : PLift (Dead s515) := ⟨endWheel 844245603985932 [4778411410183,6571170266623,12566648594431,16758962388991,19447578345343,26045654687743,26382876803071,134071699049503,134071699111927,208365237501943,268141348456447,422122801992967] emptyKnown (by decide +kernel)⟩
def s516 : Node := ⟨[16381,786271,67108351,306151423,2147483647,3209166847,12717604831,151934205823,1047435149311],[],948568795033573797175899098177835586018725439491507314351103318798773867568944957,270,1648627872127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x516 : PLift (Dead s516) := ⟨endWheel 422122801992966 [1648627872127,2199006445567,19447578345343,26378045954047,26382876803071] emptyKnown (by decide +kernel)⟩
def s517 : Node := ⟨[1951,16381,786271,67108351,306151423,2147483647,3209166847,12717604831,151934205823],[],1766847064782826990220394013707491775282694270492743271665556277306500637,241,1648627872127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x517 : PLift (Dead s517) := ⟨endWheel 16755893731326 [1648627872127,2199006445567,3141662148607,4778411410183,12566648594431] emptyKnown (by decide +kernel)⟩
def s518 : Node := ⟨[16381,67108351,306151423,397425151,2147483647,16366174207,102693339103,103058112511,151934205823],[],1942668892226900475355145457865762770302228563145954285210329379394288889336167420701,281,1648627872127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x518 : PLift (Dead s518) := ⟨endRun 3 (by decide +kernel)⟩
def s519 : Node := ⟨[1951,6121,9343,16381,131071,579583,776221,786271],[],21778071970579302231236215350152703129263,135,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v519 : WindowCase := ⟨s519,1648627872126,[63918661,67108351,99356287,255721471,306151423,397425151,511442941,536866807,1022698591,1186985983,1528585087,1610283007,2147483647,3179401207,3209166847,4091543551,4294148101,6418333693,7320128383,12717604831,12834316927,16366174207,24457361407,32726354431,32732348413,48914722783,65452708861,65452709887,68718952447,102693339103,103058112511,130905419647,130929393631,137412739231,151934205823,152039959711,206114652481,249410615221,261810839551,261858787261,261858787327,274825478461,391246130101,410770222591,523621670911,597301428223,607732187143,693125628031,813926709247,821546712703,824464900087,1047243358207,1047435149311,1099503239167,1216319665453],[s513,s514,s515,s516,s517,s518]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h519 : PLift (header v519=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b519_0 : PLift (piece v519 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b519_1 : PLift (piece v519 1 1=true) := ⟨by decide +kernel⟩
lemma x519 : Dead s519 := close_halves v519 (addKnown x513.down (addKnown x514.down (addKnown x515.down (addKnown x516.down (addKnown x517.down (addKnown x518.down emptyKnown)))))) h519.down b519_0.down b519_1.down
def s520 : Node := ⟨[1951,579583,783487,33548287,306151423,794851327,206114652481],[],383123885217133322774256713915026066019837349504390689,179,1873950474463⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x520 : PLift (Dead s520) := ⟨endRun 2 (by decide +kernel)⟩
def s521 : Node := ⟨[131071,579583,783487,786271,33548287,306151423,261858787327,406963879423],[],13164036458573612934689606701076006010742252596607674221599088417,214,1873950474463⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x521 : PLift (Dead s521) := ⟨endRun 2 (by decide +kernel)⟩
def s522 : Node := ⟨[579583,536866807,1610283007,32726354431,58560952327,406963879423],[],100433627766267154045451249662819784198949990508221953867969,197,1873950474463⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x522 : PLift (Dead s522) := ⟨endWheel 2305825378372911102 [1873950474463,4188973367167,70368206127103,77790313447423,1866585312092161] emptyKnown (by decide +kernel)⟩
def s523 : Node := ⟨[1951,9343,16381,131071,388111,579583,783487,786271],[],1393796622769483958320728294967269591063251,141,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v523 : WindowCase := ⟨s523,1873950474462,[33548287,63918661,67108351,198712831,255721471,306151423,397425661,511442941,536866807,794851327,1022698591,1186985983,1610283007,2147483647,4091543551,4294148101,12715292581,12717621247,16366174207,25430585161,25435242493,32726354431,32732348413,58560952327,65452708861,65452709887,68718952447,96922183807,103058112511,130905415873,130905419647,130929393631,137412739231,151934205823,203444681311,206114652481,249410615221,261810839551,261858787261,261858787327,274825478461,406963879423,464143497343,523621670911,597301428223,607732187143,608159846113,693125628031,775377466561,824464900087,1047243358207,1047435149311,1099503239167,1232066213953,1648627872127],[s520,s521,s522]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h523 : PLift (header v523=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b523_0 : PLift (piece v523 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b523_1 : PLift (piece v523 1 1=true) := ⟨by decide +kernel⟩
lemma x523 : Dead s523 := close_halves v523 (addKnown x520.down (addKnown x521.down (addKnown x522.down emptyKnown))) h523.down b523_0.down b523_1.down
def s524 : Node := ⟨[9343,16381,24571,783487,3995647,4194271,4636663,6209773],[],365375452699033261334255791058954459031532188581,159,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x524 : PLift (Dead s524) := ⟨endRun 3 (by decide +kernel)⟩
def s525 : Node := ⟨[6121,9343,16381,786271,3995647,4194271,4636663,6209773],[],91343863587562414288227055623428578276935806423,157,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x525 : PLift (Dead s525) := ⟨endWheel 1073733342 [12535807,33548287,33554167,306151423,593492863] emptyKnown (by decide +kernel)⟩
def s526 : Node := ⟨[6121,9343,16381,786271,3104887,3995647,4194271,4636663],[],45671939148628444519973667000945169512724601237,156,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x526 : PLift (Dead s526) := ⟨endWheel 1073733342 [12535807,33548287,33554167,306151423,593492863] emptyKnown (by decide +kernel)⟩
def s527 : Node := ⟨[127,191,9343,16381,524287,579583,783487,786271,3995647,4194271],[],2993155996407295572503822575634447900770628330803843,172,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x527 : PLift (Dead s527) := ⟨endWheel 306151422 [16777183,33548287,33554167,66572383,99356671] emptyKnown (by decide +kernel)⟩
def s528 : Node := ⟨[127,191,9343,16381,131071,524287,783487,786271,3995647,4636663],[],748289016123977772100120652699968124706210689156923,170,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x528 : PLift (Dead s528) := ⟨endWheel 99356670 [16777183,33292033,33548287,66572383,67108351] emptyKnown (by decide +kernel)⟩
def s529 : Node := ⟨[191,9343,16381,524287,783487,786271,4194271,4636663,7928863],[],374144465308655894610862742331105521179603189265221,169,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x529 : PLift (Dead s529) := ⟨endWheel 58560952326 [16777183,33548287,33554167,306151423,593492863,1073733343,1610283007,2147483647] emptyKnown (by decide +kernel)⟩
def s530 : Node := ⟨[127,191,1951,9343,16381,524287,783487,786271,4194271,4636663],[],11692016015509768752341380814194208264327248361659,164,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x530 : PLift (Dead s530) := ⟨endWheel 99356670 [16777183,33548287,33554167,63918661,66572383] emptyKnown (by decide +kernel)⟩
def s531 : Node := ⟨[191,1951,9343,16381,579583,786271,1048573,1554733,4194271],[],45671932771573666919496207184767511223655068917,156,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x531 : PLift (Dead s531) := ⟨endWheel 306151422 [33548287,33554167,63918661,199005823,255721471] emptyKnown (by decide +kernel)⟩
def s532 : Node := ⟨[127,191,6121,9343,16381,786271,1048573,3995647,4194271,4636663],[],374144539582741829845020586479930733684567253354311,169,12535807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x532 : PLift (Dead s532) := ⟨endWheel 306151422 [12535807,33548287,33554167,66572383,99356671] emptyKnown (by decide +kernel)⟩
def s533 : Node := ⟨[127,191,283,1951,6121,9343,16381,24571,131071],[],10384665209685265355162967082927171,114,249727⟩
def v533 : OMA.SixtyOneDivision.WindowCase := ⟨s533,12535806,[249727,388111,524287,579583,776221,783487,786271,1048573,1554733,3104887,3995647,4194271,4600447,4636663,6209773,6241033,7928863],[s466,s490,s491,s492,s493,s494,s495,s496,s497,s498,s499,s500,s501,s502,s503,s504,s505,s506,s507,s508,s509,s510,s512,s519,s523,s524,s525,s526,s527,s528,s529,s530,s531,s532]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h533 : PLift (OMA.SixtyOneDivision.header v533=true) := ⟨by decide +kernel⟩
private def trees533 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) .leaf))) (.fork (.fork .leaf .leaf) .leaf)) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass533 : PLift (trees533.Evidence v533 0 0) := ⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x533 : PLift (Dead s533) := ⟨OMA.SixtyOneDivision.end_tree v533 (addKnown x466 (addKnown x490.down (addKnown x491 (addKnown x492.down (addKnown x493 (addKnown x494.down (addKnown x495.down (addKnown x496 (addKnown x497 (addKnown x498 (addKnown x499.down (addKnown x500.down (addKnown x501.down (addKnown x502 (addKnown x503.down (addKnown x504.down (addKnown x505.down (addKnown x506.down (addKnown x507.down (addKnown x508.down (addKnown x509.down (addKnown x510.down (addKnown x512 (addKnown x519 (addKnown x523 (addKnown x524.down (addKnown x525.down (addKnown x526.down (addKnown x527.down (addKnown x528.down (addKnown x529.down (addKnown x530.down (addKnown x531.down (addKnown x532.down emptyKnown)))))))))))))))))))))))))))))))))) h533.down trees533 pass533.down⟩
def s534 : Node := ⟨[127,1951,6121,9343,16381,24571,216211],[],316915783954408993714847612987,99,249727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x534 : PLift (Dead s534) := ⟨endWheel 3995646 [249727,524287,783487,786271,1048573,1554733,1729687,3459373] emptyKnown (by decide +kernel)⟩
def s535 : Node := ⟨[127,191,283,1951,6121,9343,16381,24571],[],79229312431317876228631559101,97,249727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x535 : PLift (Dead s535) := ⟨endWheel 16777182 [249727,388111,524287,579583,776221,783487,786271,1048573,1554733,3104887,3995647,4600447,4636663,6209773,6241033,7928863,12535807] emptyKnown (by decide +kernel)⟩
def s536 : Node := ⟨[127,191,283,1951,6121,6143,9343,16381],[],19808134234080245560721324633,95,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x536 : PLift (Dead s536) := ⟨endWheel 249726 [24571,49141,71881,131071,216211] (addKnown x440.down (addKnown x465.down (addKnown x533.down (addKnown x534.down (addKnown x535.down emptyKnown))))) (by decide +kernel)⟩
def s537 : Node := ⟨[127,191,283,1951,6121,6143,8191,9343],[],9904671724030968279584174963,94,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x537 : PLift (Dead s537) := ⟨endWheel 249726 [24571,49141,71881,131071,216211] emptyKnown (by decide +kernel)⟩
def s975 : Node := ⟨[6143,8191,15607,18541,97927,131071,216211],[],10384605367186689066528487511593129,114,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v975 : WindowCase := ⟨s975,2147483646,[1048447,1572607,1729687,2096893,2373247,3459373,4194271,4746493,9492991,25161727,27675007,33554167,50138623,55350013,67108351,100646911,151887871,303775741,536866807,578738773,607551103,607551487,1073733343,2147205121],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h975 : PLift (header v975=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b975_0 : PLift (piece v975 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b975_1 : PLift (piece v975 1 1=true) := ⟨by decide +kernel⟩
lemma x975 : Dead s975 := close_halves v975 emptyKnown h975.down b975_0.down b975_1.down
def s976 : Node := ⟨[283,524221,607551487,1526239711,2147483647,6441353221,205367803903],[],100433627766275097640563225832237470039826063296239479228427,197,824394138367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x976 : PLift (Dead s976) := ⟨endRun 2 (by decide +kernel)⟩
def s977 : Node := ⟨[191,283,6143,15607,18541,97927,131071,524221],[],166153503494838001028815838724562877,118,4746493⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v977 : WindowCase := ⟨s977,824394138366,[47694991,50138623,55350271,67108351,100646911,150184063,151887871,303775741,400504843,442802167,536866807,578738773,607551487,1526239711,2147483647,2261391871,2430205927,2430205951,2656380631,3052479487,3220676611,4629910183,4860411901,6441353221,10625522527,12882804607,19223560063,21251045047,29157724927,38305907971,38883294847,42502090093,51530825767,68718952447,97679341567,102529240063,102670779733,125313013543,155533180927,195358687231,205367803903,226714714111,227864606503,274842779647,338300855587,340016718631,340016720767,340016720863,412249747423,458962496527,466523598847,616003134463,622132717567,655132292167,680033437261],[s976]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h977 : PLift (header v977=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b977_0 : PLift (piece v977 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b977_1 : PLift (piece v977 1 1=true) := ⟨by decide +kernel⟩
lemma x977 : Dead s977 := close_halves v977 (addKnown x976.down emptyKnown) h977.down b977_0.down b977_1.down
def s978 : Node := ⟨[191,283,6143,15607,18541,97927,131071,262111,524287],[],43556144030610267285056242432913967128609,136,4746493⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v978 : WindowCase := ⟨s978,68718952446,[47694991,50138623,55350271,67108351,100646911,150184063,151887871,303775741,442802167,536866807,578738773,607551487,1526239711,2147483647,2261391871,2430205927,2430205951,2656380631,3052479487,3220676611,4629910183,4860411901,6441353221,10625522527,12882804607,19223560063,21251045047,29157724927,38305907971,38883294847,42502090093,51530825767],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h978 : PLift (header v978=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b978_0 : PLift (piece v978 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b978_1 : PLift (piece v978 1 1=true) := ⟨by decide +kernel⟩
lemma x978 : Dead s978 := close_halves v978 emptyKnown h978.down b978_0.down b978_1.down
def s979 : Node := ⟨[191,6143,15607,18541,97927,131071,262111,579583],[],170141218580765261838419967697510427507,128,4746493⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x979 : PLift (Dead s979) := ⟨endWheel 3052479486 [9492991,25161727,47694991,50138623,67108351,100646911,150184063,151887871,303775741,536866807,578738773,607551487,1186985983,1526239711,2147483647,2430205927,2430205951] emptyKnown (by decide +kernel)⟩
def s980 : Node := ⟨[191,283,15607,97927,262111,1572607,2373247,4194271],[],87112341346072031635620489913528985881381,137,4746493⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x980 : PLift (Dead s980) := ⟨endRun 2 (by decide +kernel)⟩
def s981 : Node := ⟨[191,283,6143,15607,18541,97927,131071,262111],[],83076910223999960489304984546467807,117,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x981 : PLift (Dead s981) := ⟨endWheel 4746492 [524221,524287,579583,1048573,1572607,2373247,4194271,4636663] (addKnown x977 (addKnown x978 (addKnown x979.down (addKnown x980.down emptyKnown)))) (by decide +kernel)⟩
def s982 : Node := ⟨[191,8191,579583,16777183,50138623,151887871,8182546303,68718952447,412249747423],[],6901746346796204813726943668980484039717889551201425521075285553365247,233,2430942658567⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x982 : PLift (Dead s982) := ⟨endWheel 77790313447422 [3281348559871,3285483687943,6561908916223,19447540109377,52501279669507] emptyKnown (by decide +kernel)⟩
def s983 : Node := ⟨[8191,16777183,50138623,8182546303,19223560063,607732187143,1244265435103],[],210624583337231850186415112622118395612524501259802415585631418823,218,2430942658567⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x983 : PLift (Dead s983) := ⟨endRun 2 (by decide +kernel)⟩
def s984 : Node := ⟨[8191,579583,16777183,50138623,8182546303,19223560063,1099503239167,1244265435103],[],220855883097583765636149576679799688732879681351933864503029321986502721,238,2430942658567⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x984 : PLift (Dead s984) := ⟨endRun 2 (by decide +kernel)⟩
def s985 : Node := ⟨[191,8191,97927,579583,16777183,63926143,536866807,38883294847,412249747423],[],210624583337268160850399113105981896877782409049635592530981946431,218,2430942658567⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x985 : PLift (Dead s985) := ⟨endWheel 70368206127102 [3281348559871,6561908916223,19447540109377,29706837263107,67023236776063] emptyKnown (by decide +kernel)⟩
def s986 : Node := ⟨[191,6143,8191,18541,97927,131071,499423,524287,579583],[],89202990778583650004828896937698854633281381,147,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v986 : WindowCase := ⟨s986,2430942658566,[9492991,16777183,25161727,50138623,63926143,67108351,100646911,150184063,151887871,303775741,536866807,607551487,1186985983,2147205121,2147483647,2430205927,2430205951,3220676611,4860411901,6104946751,6441353221,8182546303,12882804607,19223560063,29157724927,38305907971,38883294847,51530825767,68718952447,113357161471,113513648881,151934205823,155533180927,205367803903,274842255487,311065768543,311066329087,352019092261,410168594431,412249747423,458962496527,466523598847,523619045503,607732187143,616003134463,622132717567,781433172031,1099503239167,1244265435103,1648986424831,1835849986111,1856677335103,1859240259313,2199006445567,2315656644871],[s982,s983,s984,s985]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h986 : PLift (header v986=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b986_0 : PLift (piece v986 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b986_1 : PLift (piece v986 1 1=true) := ⟨by decide +kernel⟩
lemma x986 : Dead s986 := close_halves v986 (addKnown x982.down (addKnown x983.down (addKnown x984.down (addKnown x985.down emptyKnown)))) h986.down b986_0.down b986_1.down
def s987 : Node := ⟨[191,283,6143,18541,97927,131071,499423,524287,1048447],[],5575191225397806508604719775478752461653977,143,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v987 : WindowCase := ⟨s987,155531957220,[1572607,2096893,2373247,4194271,4746493,9492991,16777183,25161727,27815503,33554167,50138623,55350271,63926143,67108351,100646911,150184063,151887871,222524023,303775741,442802167,536866807,593421001,607551103,607551487,1073733343,2147483647,2430205927,2430205951,2656380631,3220676611,3626320651,4747365751,4860411901,6104946751,6408105007,6441353221,8182546303,8588877823,10625522527,12882796543,12882804607,19223560063,21251045047,21492124831,25632420031,29157724927,38305907971,38883294847,42502090093,51530825767,68718952447,77766541183,125313013543,137422045183,137437872127],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h987 : PLift (header v987=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b987_0 : PLift (piece v987 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b987_1 : PLift (piece v987 1 1=true) := ⟨by decide +kernel⟩
lemma x987 : Dead s987 := close_halves v987 emptyKnown h987.down b987_0.down b987_1.down
def s988 : Node := ⟨[97927,499423,4194271,607551103,1770992491,2147477503,2147483647,12882804607],[],3369993333423864783685937252300267481701644507689848758814679089837,222,29157724927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x988 : PLift (Dead s988) := ⟨endWheel 841186524790782 [137437872127,205367803903,412249747423,14507970486271,70368542818303] emptyKnown (by decide +kernel)⟩
def s989 : Node := ⟨[191,283,6143,8191,18541,97927,131071,499423,1048573],[],87112362906824731306348241129818611429899,137,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v989 : WindowCase := ⟨s989,29157724926,[1572607,2373247,4194271,4746493,9492991,25161727,27815503,33554167,50138623,55350271,63926143,67108351,100646911,150184063,151887871,222524023,303775741,442802167,536866807,607551103,607551487,1073733343,1770992491,2147205121,2147477503,2147483647,2430205927,2430205951,2656380631,3204439087,3220676611,3626320651,4860411901,6104946751,6441353221,8182546303,10625522527,12882796543,12882804607,19223560063,21251045047,21492124831],[s988]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h989 : PLift (header v989=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b989_0 : PLift (piece v989 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b989_1 : PLift (piece v989 1 1=true) := ⟨by decide +kernel⟩
lemma x989 : Dead s989 := close_halves v989 (addKnown x988.down emptyKnown) h989.down b989_0.down b989_1.down
def s990 : Node := ⟨[191,283,6143,8191,18541,97927,131071,499423,524287],[],43556222991942781191592192720229502696281,136,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x990 : PLift (Dead s990) := ⟨endWheel 16777182 [1572607,2373247,4194271,4746493,9492991] emptyKnown (by decide +kernel)⟩
def s991 : Node := ⟨[191,6143,18541,97927,131071,499423,579583,1048447],[],21778094687246406072674322421235984274971,135,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v991 : WindowCase := ⟨s991,2430205950,[1572607,2096893,2373247,4194271,4636663,4746493,9492991,25161727,33554167,50138623,63926143,67108351,100646911,150184063,151887871,303775741,536866807,593492863,607551103,607551487,1073733343,1186985983,2147483647,2430205927],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h991 : PLift (header v991=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b991_0 : PLift (piece v991 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b991_1 : PLift (piece v991 1 1=true) := ⟨by decide +kernel⟩
lemma x991 : Dead s991 := close_halves v991 emptyKnown h991.down b991_0.down b991_1.down
def s992 : Node := ⟨[191,6143,8191,18541,97927,131071,499423,579583],[],170141527023526522696211992549307639963,128,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x992 : PLift (Dead s992) := ⟨endWheel 9492990 [1572607,2373247,4194271,4636663,4746493] emptyKnown (by decide +kernel)⟩
def s993 : Node := ⟨[191,283,6143,18541,97927,131071,499423,1048447],[],10633853643896961985715304357115000871,124,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x993 : PLift (Dead s993) := ⟨endWheel 9492990 [1572607,2096893,2373247,4194271,4746493] emptyKnown (by decide +kernel)⟩
def s994 : Node := ⟨[191,6143,15607,18541,97927,131071,579583,1048447,1048573],[],713623993909387096621149366287798564922034247,150,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x994 : PLift (Dead s994) := ⟨endWheel 2430205950 [9492991,25161727,47694991,50138623,67108351,100646911,150184063,151887871,303775741,536866807,578738773,607551487,1186985983,1526239711,2147477503,2147483647,2430205927] emptyKnown (by decide +kernel)⟩
def s995 : Node := ⟨[97927,524287,579583,1572607,2096893,47694991,303775741,536866807],[],196159429242292300025924295822138459442075910448196073273,188,38883294847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x995 : PLift (Dead s995) := ⟨endWheel 1244265435102 [38883294847,97679341567,113513648881,205367803903,622132717567] emptyKnown (by decide +kernel)⟩
def s996 : Node := ⟨[97927,524287,1572607,2096893,67108351,1186985983,1526239711,2430205927],[],12855504354225043818056110151098884000779008763235813863717843,204,38883294847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x996 : PLift (Dead s996) := ⟨endWheel 9006069680463870 [151934205823,205367803903,2199006445567,19447578345343,50011822850047,281474439839743,841186524790783,1600375278722113] emptyKnown (by decide +kernel)⟩
def s997 : Node := ⟨[191,15607,97927,1048447,4194271,4636663,16777183,2147483647,2430205927,12882796543],[],1725436586753835063309312620700970771654959547064623392501524263175713,231,38883294847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x997 : PLift (Dead s997) := ⟨endWheel 820332299262 [137422045183,137437872127,195358687231,205367803903,523619594527] emptyKnown (by decide +kernel)⟩
def s998 : Node := ⟨[131071,524287,579583,2096893,4746493,50138623,100646911,1526239711],[],784637716926160886537183617505920643675040348364316978729,190,38883294847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x998 : PLift (Dead s998) := ⟨endWheel 50011822850046 [607732187143,1099503239167,2430942658567,5501973304837,35184036545023] emptyKnown (by decide +kernel)⟩
def s999 : Node := ⟨[191,15607,97927,524287,1048447,25161727,593492863,607551103,1073733343,2147483647],[],862718293379573355430052806836322646435679682500177601914525096583201,230,38883294847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x999 : PLift (Dead s999) := ⟨endWheel 523619594526 [77766541183,137422045183,195358687231,205367803903,410168594431] emptyKnown (by decide +kernel)⟩
def s1000 : Node := ⟨[191,6143,15607,18541,97927,131071,524287,579583,1048447],[],356812337238104388274552689991951963484925293,149,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1000 : WindowCase := ⟨s1000,38883294846,[1572607,2096893,2373247,4194271,4636663,4746493,9492991,16777183,25161727,33554167,47694991,50138623,67108351,100646911,150184063,151887871,303775741,536866807,578738773,593492863,607551103,607551487,1073733343,1186985983,1526239711,2147483647,2430205927,2430205951,3052479487,3220676611,3626320651,4629910183,4860411901,6408105007,6441353221,8588877823,12882796543,12882804607,19223560063,25632420031,29157724927,38305907971],[s995,s996,s997,s998,s999]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1000 : PLift (header v1000=true) := ⟨by decide +kernel⟩
private def trees1000 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1000 : PLift (trees1000.Evidence v1000 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x1000 : Dead s1000 := OMA.SixtyOneDivision.end_tree v1000 (addKnown x995.down (addKnown x996.down (addKnown x997.down (addKnown x998.down (addKnown x999.down emptyKnown))))) h1000.down trees1000 pass1000.down
def s1001 : Node := ⟨[191,6143,8191,15607,18541,97927,131071,579583,1048573],[],5575192769984357538744289848951218368955591,143,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1001 : WindowCase := ⟨s1001,4629910182,[1572607,2373247,4194271,4636663,4746493,9492991,25161727,33554167,47694991,50138623,67108351,100646911,150184063,151887871,303775741,536866807,578738773,593492863,607551103,607551487,1073733343,1186985983,1526239711,2147205121,2147477503,2147483647,2430205927,2430205951,3052479487,3204439087,3220676611,3626320651],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1001 : PLift (header v1001=true) := ⟨by decide +kernel⟩
private def trees1001 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf))))) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1001 : PLift (trees1001.Evidence v1001 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x1001 : Dead s1001 := OMA.SixtyOneDivision.end_tree v1001 emptyKnown h1001.down trees1001 pass1001.down
def s1002 : Node := ⟨[191,6143,8191,15607,18541,97927,131071,524287,579583],[],2787599043458861577511177087372159520610029,142,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1002 : PLift (Dead s1002) := ⟨endWheel 9492990 [1572607,2373247,4194271,4636663,4746493] emptyKnown (by decide +kernel)⟩
def s1003 : Node := ⟨[191,283,6143,15607,18541,97927,131071,1048447,1048573],[],348449816982824803943154424231640669020547,139,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1003 : PLift (Dead s1003) := ⟨endWheel 67108350 [1572607,2096893,2373247,4194271,4746493,9492991,25161727,27815503,33554167,47694991,50138623,55350271] emptyKnown (by decide +kernel)⟩
def s1004 : Node := ⟨[191,283,6143,15607,18541,97927,131071,524287,1048447],[],174225074645708279714378115416984980004993,138,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1004 : PLift (Dead s1004) := ⟨endWheel 9492990 [1572607,2096893,2373247,4194271,4746493] emptyKnown (by decide +kernel)⟩
def s1005 : Node := ⟨[191,6143,15607,18541,97927,131071,579583,1048447],[],680566821679927956013696105362047816339,130,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1005 : PLift (Dead s1005) := ⟨endWheel 4746492 [1572607,2096893,2373247,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s1006 : Node := ⟨[191,283,6143,8191,15607,18541,97927,131071],[],2596163349286308763721847341088767,112,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1006 : PLift (Dead s1006) := ⟨endWheel 1572606 [499423,524287,579583,1048447,1048573] (addKnown x986 (addKnown x987 (addKnown x989 (addKnown x990.down (addKnown x991 (addKnown x992.down (addKnown x993.down (addKnown x994.down (addKnown x1000 (addKnown x1001 (addKnown x1002.down (addKnown x1003.down (addKnown x1004.down (addKnown x1005.down emptyKnown)))))))))))))) (by decide +kernel)⟩
def s1007 : Node := ⟨[6143,18541,262111,27675007,50138623,2147477503,2147483647,8182546303],[],401734511067771380671875328743517142997536834312889475106803,199,226713657343⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1007 : PLift (Dead s1007) := ⟨endWheel 9954123579390 [226713657343,466523598847,549686607871,680030272003,2488530894847] emptyKnown (by decide +kernel)⟩
def s1008 : Node := ⟨[6143,15607,18541,97927,216211,262111],[],2535313715033761229931388353079,102,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1008 : WindowCase := ⟨s1008,226713657342,[499423,524221,524287,1048573,1572607,1729687,2373247,3459373,4746493,9492991,16777183,25161727,27675007,50138623,55350013,63926143,100646911,151887871,303775741,578738773,607551103,607551487,2147477503,2147483647,2430205927,2430205951,4629910183,4860411901,8182546303,12882796543,12882804607,14169595903,29157724927,32070145207,38883294847,77766541183,102670779733,113356826623,130904524063,155513601631,155533180927,205367803903],[s1007]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1008 : PLift (header v1008=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1008_0 : PLift (piece v1008 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1008_1 : PLift (piece v1008 1 1=true) := ⟨by decide +kernel⟩
lemma x1008 : Dead s1008 := close_halves v1008 (addKnown x1007.down emptyKnown) h1008.down b1008_0.down b1008_1.down
def s1009 : Node := ⟨[6143,8191,15607,18541,97927,216211],[],79228855865803183515258810199,97,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1009 : PLift (Dead s1009) := ⟨endWheel 25161726 [499423,524287,1048447,1048573,1572607,1729687,2096893,2373247,3459373,4746493,9492991,16777183] emptyKnown (by decide +kernel)⟩
def s1010 : Node := ⟨[191,283,6143,15607,18541,97927,262111],[],633831360285646409116471107617,100,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1010 : WindowCase := ⟨s1010,578738772,[499423,524221,524287,579583,1048573,1572607,2373247,4636663,4746493,9492991,16777183,25161727,27815503,47694991,50138623,55350271,63926143,100646911,150184063,151887871,222524023,303775741,400504843,442802167],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1010 : PLift (header v1010=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1010_0 : PLift (piece v1010 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1010_1 : PLift (piece v1010 1 1=true) := ⟨by decide +kernel⟩
lemma x1010 : Dead s1010 := close_halves v1010 emptyKnown h1010.down b1010_0.down b1010_1.down
def s1011 : Node := ⟨[191,283,6143,8191,15607,18541,97927],[],19807305577025495828381925377,95,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1011 : PLift (Dead s1011) := ⟨endWheel 1572606 [499423,524287,579583,1048447,1048573] emptyKnown (by decide +kernel)⟩
def s1012 : Node := ⟨[216211,262111,1572607,4746493,200555743,8182546303,137437872127],[],24519928653928289346517633800510263212281862030742510201,185,155531957221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1012 : PLift (Dead s1012) := ⟨endRun 2 (by decide +kernel)⟩
def s1013 : Node := ⟨[15607,216211,262111,1572607,200555743,536866807,2147477503,2430205927],[],200867255533621690599458110003781704176032621739220289471093,198,155531957221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1013 : PLift (Dead s1013) := ⟨endWheel 70368206127102 [549686607871,680029864153,824395186753,6260146962001,27643126390783] emptyKnown (by decide +kernel)⟩
def s1014 : Node := ⟨[15607,216211,262111,1048573,1572607,200555743,536866807,2147483647,2430205927],[],210624583338423178451134716225231753042492268769724490878047232161,218,155531957221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1014 : PLift (Dead s1014) := ⟨endWheel 8796067856382 [549686607871,680029864153,824395186753,6260146962001,8378920351231] emptyKnown (by decide +kernel)⟩
def s1015 : Node := ⟨[6143,15607,18541,131071,216211,262111,391711],[],1329234595991819869676774083900649137,121,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1015 : WindowCase := ⟨s1015,155531957220,[499423,524221,524287,783421,1048573,1572607,1729687,2373247,3459373,4194271,4746493,6267367,9492991,16777183,25161727,27675007,33554167,55350013,63926143,67108351,100646911,151887871,200555743,303775741,536866807,578738773,607551103,607551487,802224127,1073733343,1604445943,2147477503,2147483647,2430205927,2430205951,3220676611,4629910183,4860411901,6441353221,8182546303,12882796543,12882804607,14169595903,29157724927,32070145207,38883294847,51342344191,51530825767,58101709207,68718952447,77766541183,113356826623,130904524063,137437872127,155513601631],[s1012,s1013,s1014]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1015 : PLift (header v1015=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1015_0 : PLift (piece v1015 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1015_1 : PLift (piece v1015 1 1=true) := ⟨by decide +kernel⟩
lemma x1015 : Dead s1015 := close_halves v1015 (addKnown x1012.down (addKnown x1013.down (addKnown x1014.down emptyKnown))) h1015.down b1015_0.down b1015_1.down
def s1016 : Node := ⟨[524221,1572607,3459373,9492991,16777183,63926143,536866807,1604452351],[],6427752177098759751685599526936156906098179677929581260266401,203,12882804607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1016 : PLift (Dead s1016) := ⟨endWheel 79632980246526 [274842779647,311066329087,1648787228293,70359751589887,70368206127103] emptyKnown (by decide +kernel)⟩
def s1017 : Node := ⟨[524221,1572607,3459373,9492991,16777183,63926143,536866807,2147483647,6417809407],[],55213970774962665442627953736476478624674765282625843829226894750557279,236,12882804607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1017 : PLift (Dead s1017) := ⟨endWheel 79632980246526 [274842779647,311066329087,1648787228293,70359751589887,70368206127103] emptyKnown (by decide +kernel)⟩
def s1018 : Node := ⟨[6143,12241,15607,18541,131071,216211,262111],[],41538687168692906312851545044759647,116,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1018 : WindowCase := ⟨s1018,12882804606,[499423,524221,524287,1048573,1566847,1572607,1729687,2373247,3459373,4194271,4746493,9492991,16777183,25161727,27675007,33554167,55350013,63926143,67108351,100278271,100646911,151887871,303775741,536866807,578738773,607551103,607551487,1073733343,1604452351,2147477503,2147483647,2430205927,2430205951,3208880221,3220676611,4629910183,4860411901,6417760441,6417809407,6441353221,8182546303,12882796543],[s1016,s1017]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1018 : PLift (header v1018=true) := ⟨by decide +kernel⟩
private def trees1018 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1018 : PLift (trees1018.Evidence v1018 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩⟩
lemma x1018 : Dead s1018 := OMA.SixtyOneDivision.end_tree v1018 (addKnown x1016.down (addKnown x1017.down emptyKnown)) h1018.down trees1018 pass1018.down
def s1019 : Node := ⟨[499423,1048447,3459373,6267367,151887871,536866807,2147477503,2147483647,12882796543],[],14134776518425874271738035368549793476329476459495577173247857562893881517,244,113356826623⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1019 : PLift (Dead s1019) := ⟨endRun 2 (by decide +kernel)⟩
def s1020 : Node := ⟨[1572607,2096893,4194271,6267367,9492991,55350013,2147477503,2147483647,8182546303],[],441711766205723807917063530240175502702276412981759131243895794606692991,239,113356826623⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1020 : PLift (Dead s1020) := ⟨endWheel 79632980246526 [113356826623,137437872127,311066329087,29019347615743,70368542818303] emptyKnown (by decide +kernel)⟩
def s1021 : Node := ⟨[216211,1048447,1572607,4194271,4746493,63926143,200555743,2147477503],[],50216813884040746918156011090468515771175433534632423997703,196,113356826623⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1021 : PLift (Dead s1021) := ⟨endWheel 70368542818302 [137422045183,137437872127,680029864153,1099376361463,8795010891703] emptyKnown (by decide +kernel)⟩
def s1022 : Node := ⟨[216211,1048447,1048573,1572607,4194271,4746493,63926143,200555743,2147483647],[],52656145835271980392731690640215991172186489835771351589743441131,216,113356826623⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1022 : PLift (Dead s1022) := ⟨endWheel 8795010891702 [137422045183,137437872127,680029864153,1099376361463,2198746432261] emptyKnown (by decide +kernel)⟩
def s1023 : Node := ⟨[6143,499423,1048447,2373247,3459373,4194271,6267367,2147477503],[],383123885219416199298090637309689861192784295190915931,179,113356826623⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1023 : PLift (Dead s1023) := ⟨endWheel 19905789579270 [137422045183,137437872127,412199034943,1099376361463,8795010891703] emptyKnown (by decide +kernel)⟩
def s1024 : Node := ⟨[6143,499423,1048447,1048573,2373247,3459373,4194271,6267367,2147483647],[],401734511067835095814610981219144319179532739142378059912687,199,113356826623⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1024 : PLift (Dead s1024) := ⟨endWheel 19908181812246 [137422045183,137437872127,412199034943,1099376361463,2198746432261,8795010891703,8796067856383,19905789579271] emptyKnown (by decide +kernel)⟩
def s1025 : Node := ⟨[6143,8191,15607,18541,131071,216211,391711],[],41538739601806091894359475646692497,116,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1025 : WindowCase := ⟨s1025,113356826622,[499423,524287,783421,1048447,1048573,1572607,1729687,2096893,2373247,3459373,4194271,4746493,6267367,9492991,16777183,25161727,27675007,33554167,55350013,63926143,67108351,100646911,151887871,200555743,303775741,536866807,578738773,607551103,607551487,802224127,1073733343,1604445943,2147205121,2147477503,2147483647,2430205927,2430205951,3220676611,4629910183,4860411901,6441353221,8182546303,8588877823,12882796543,12882804607,14169595903,29157724927,32070145207,38878532353,38883294847,51342344191,51530825767,58101709207,68718952447,77766541183],[s1019,s1020,s1021,s1022,s1023,s1024]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1025 : PLift (header v1025=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1025_0 : PLift (piece v1025 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1025_1 : PLift (piece v1025 1 1=true) := ⟨by decide +kernel⟩
lemma x1025 : Dead s1025 := close_halves v1025 (addKnown x1019.down (addKnown x1020.down (addKnown x1021.down (addKnown x1022.down (addKnown x1023.down (addKnown x1024.down emptyKnown)))))) h1025.down b1025_0.down b1025_1.down
def s1026 : Node := ⟨[6143,8191,12241,15607,18541,131071,216211],[],1298088926442475117826291172295807,111,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1026 : PLift (Dead s1026) := ⟨endWheel 1572606 [499423,524287,1048447,1048573,1566847] emptyKnown (by decide +kernel)⟩
def s1027 : Node := ⟨[191,6143,524221,524287,4636663,9492991,63926143,1073733343,1604445943,2147483647],[],862718293358639805761583601250509565449029964987685934636480497375699,230,102529240063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1027 : PLift (Dead s1027) := ⟨endWheel 6562697510910 [102529240063,274842779647,311066329087,410168594431,781433172031,824394138367,906857096191,3281329096207] emptyKnown (by decide +kernel)⟩
def s1028 : Node := ⟨[191,524221,4636663,16777183,25161727,63926143,151887871,200555743,1073733343,2147483647],[],226156424301597215869199267805757888677738619159583058924192086853264863419,248,102529240063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1028 : PLift (Dead s1028) := ⟨endRun 2 (by decide +kernel)⟩
def s1029 : Node := ⟨[191,524221,6267367,16777183,25161727,63926143,593492863,1073733343,2147483647,38883294847],[],231584178481034003164560680940540753785232148141128572863708721243578698790027,258,102529240063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1029 : PLift (Dead s1029) := ⟨endRun 2 (by decide +kernel)⟩
def s1030 : Node := ⟨[191,6143,18541,131071,499423,524221,524287,579583,783421],[],45671961400378154458810757256055713847668124853,156,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1030 : WindowCase := ⟨s1030,102529240062,[1572607,2373247,4194271,4636663,4746493,6267367,9492991,16777183,25161727,33554167,63926143,67108351,100646911,150184063,151887871,200555743,303775741,400504843,536866807,593492863,607551103,607551487,1073733343,1186985983,1604445943,2147483647,2430205927,2430205951,3220676611,3626320651,4860411901,6104946751,6441353221,8182546303,12882796543,12882804607,19223560063,29157724927,38883294847,51530825767,68718952447,77766541183],[s1027,s1028,s1029]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1030 : PLift (header v1030=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1030_0 : PLift (piece v1030 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1030_1 : PLift (piece v1030 1 1=true) := ⟨by decide +kernel⟩
lemma x1030 : Dead s1030 := close_halves v1030 (addKnown x1027.down (addKnown x1028.down (addKnown x1029.down emptyKnown))) h1030.down b1030_0.down b1030_1.down
def s1031 : Node := ⟨[191,6143,18541,131071,391711,499423,524221,524287,579583],[],22836009849242651475024566019454213924548778823,155,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1031 : WindowCase := ⟨s1031,410168594430,[1048573,1572607,2373247,4194271,4636663,4746493,9492991,16777183,25161727,33554167,63926143,67108351,100646911,150184063,151887871,303775741,400504843,536866807,593492863,607551103,607551487,802224127,1073733343,1186985983,2147477503,2147483647,2430205927,2430205951,3204439087,3220676611,3626320651,4860411901,6104946751,6441353221,8182546303,12882796543,12882804607,19223560063,29157724927,38883294847,51342344191,51530825767,58101709207,68718952447,77766541183,102529240063,113357161471,137437872127,151934205823,155531957221,155533180927,274842779647,311065768543,311066329087,352019092261],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1031 : PLift (header v1031=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1031_0 : PLift (piece v1031 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1031_1 : PLift (piece v1031 1 1=true) := ⟨by decide +kernel⟩
lemma x1031 : Dead s1031 := close_halves v1031 emptyKnown h1031.down b1031_0.down b1031_1.down
def s1032 : Node := ⟨[191,283,6143,18541,131071,499423,524221,524287,783421],[],22300800879782563863749358251473502533528553,145,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1032 : WindowCase := ⟨s1032,19223560062,[1048573,1572607,2373247,4194271,4746493,6267367,9492991,16777183,25161727,27815503,33554167,55350271,63926143,67108351,100646911,150184063,151887871,200555743,222524023,303775741,400504843,442802167,536866807,607551103,607551487,1073733343,1604445943,2147477503,2147483647,2430205927,2430205951,2656380631,3204439087,3220676611,3626320651,4860411901,6104946751,6441353221,8182546303,10625522527,12882796543,12882804607],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1032 : PLift (header v1032=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1032_0 : PLift (piece v1032 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1032_1 : PLift (piece v1032 1 1=true) := ⟨by decide +kernel⟩
lemma x1032 : Dead s1032 := close_halves v1032 emptyKnown h1032.down b1032_0.down b1032_1.down
def s1033 : Node := ⟨[191,283,6143,18541,131071,391711,499423,524221,524287],[],11150414672852154682645888826113848302395523,144,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1033 : PLift (Dead s1033) := ⟨endWheel 9492990 [1048573,1572607,2373247,4194271,4746493] emptyKnown (by decide +kernel)⟩
def s1034 : Node := ⟨[191,6143,18541,131071,499423,524221,579583,783421],[],87112519288821112212987843025014379238219,137,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1034 : PLift (Dead s1034) := ⟨endWheel 6267366 [1572607,2373247,4194271,4636663,4746493] emptyKnown (by decide +kernel)⟩
def s1035 : Node := ⟨[191,262111,499423,783421,1048573,1572607,4194271,593492863,607551103],[],12554203470924316588507757201609280341061410441944252941079,194,68718952447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1035 : PLift (Dead s1035) := ⟨endWheel 29706818732286 [137437872127,410686523461,410738229247,549686607871,820332299263,824395186753,8796067856383,13123767762943,13143623335903,19684913119231,26283937501567,26287246671871] emptyKnown (by decide +kernel)⟩
def s1036 : Node := ⟨[191,6143,18541,131071,262111,499423,524287,579583,783421],[],22836024261932502595953512726773668380942655623,155,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1036 : WindowCase := ⟨s1036,68718952446,[1048573,1572607,2373247,4194271,4636663,4746493,6267367,9492991,16777183,25161727,33554167,63926143,67108351,100646911,150184063,151887871,200555743,303775741,536866807,593492863,607551103,607551487,1073733343,1186985983,1604445943,2147477503,2147483647,2430205927,2430205951,3204439087,3220676611,3626320651,4860411901,6104946751,6441353221,8182546303,12882796543,12882804607,19223560063,29157724927,38883294847,51530825767],[s1035]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1036 : PLift (header v1036=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1036_0 : PLift (piece v1036 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1036_1 : PLift (piece v1036 1 1=true) := ⟨by decide +kernel⟩
lemma x1036 : Dead s1036 := close_halves v1036 (addKnown x1035.down emptyKnown) h1036.down b1036_0.down b1036_1.down
def s1037 : Node := ⟨[191,6143,18541,131071,262111,391711,499423,524287,579583],[],11418026705520840677443604937469432674344226893,154,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1037 : PLift (Dead s1037) := ⟨endWheel 4746492 [1048573,1572607,2373247,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s1038 : Node := ⟨[191,283,6143,18541,131071,262111,499423,524287,783421],[],11150421710310513308110907500180212586992323,144,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1038 : PLift (Dead s1038) := ⟨endWheel 6267366 [1048573,1572607,2373247,4194271,4746493] emptyKnown (by decide +kernel)⟩
def s1039 : Node := ⟨[191,6143,15607,18541,131071,524221,524287,579583,783421],[],1427251651557300838444884373557608532287372477,151,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1039 : PLift (Dead s1039) := ⟨endWheel 67108350 [1048573,1572607,2373247,4194271,4636663,4746493,6267367,9492991,16777183,25161727,33554167,47694991] emptyKnown (by decide +kernel)⟩
def s1040 : Node := ⟨[191,6143,15607,18541,131071,391711,524221,524287,579583],[],713626736688398535050865502521153244284770207,150,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1040 : PLift (Dead s1040) := ⟨endWheel 4746492 [1048573,1572607,2373247,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s1041 : Node := ⟨[191,283,6143,15607,18541,131071,524221,524287,783421],[],696901422903563660907760023528645965525777,140,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1041 : PLift (Dead s1041) := ⟨endWheel 6267366 [1048573,1572607,2373247,4194271,4746493] emptyKnown (by decide +kernel)⟩
def s1042 : Node := ⟨[191,6143,15607,18541,131071,262111,524287,579583,783421],[],713627187085858216411832200613020710742941407,150,1048573⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1042 : PLift (Dead s1042) := ⟨endWheel 4746492 [1048573,1572607,2373247,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s1043 : Node := ⟨[191,283,6143,15607,18541,131071,262111,391711],[],332310185962535853474793926104970551,119,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1043 : PLift (Dead s1043) := ⟨endWheel 1048572 [499423,524221,524287,579583,783421] (addKnown x1030 (addKnown x1031 (addKnown x1032 (addKnown x1033.down (addKnown x1034.down (addKnown x1036 (addKnown x1037.down (addKnown x1038.down (addKnown x1039.down (addKnown x1040.down (addKnown x1041.down (addKnown x1042.down emptyKnown)))))))))))) (by decide +kernel)⟩
def s1044 : Node := ⟨[191,283,6143,12241,15607,18541,131071,262111],[],10384719822438995541062039231604281,114,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1044 : PLift (Dead s1044) := ⟨endWheel 4194270 [499423,524221,524287,579583,1048573,1566847,1572607,2373247] emptyKnown (by decide +kernel)⟩
def s1045 : Node := ⟨[191,283,6143,8191,15607,18541,131071,391711],[],10384732930777919186192250797279831,114,499423⟩
def v1045 : OMA.SixtyOneDivision.WindowCase := ⟨s1045,2373246,[499423,524287,579583,783421,1048447,1048573,1572607,2096893],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1045 : PLift (OMA.SixtyOneDivision.header v1045=true) := ⟨by decide +kernel⟩
private def trees1045 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1045 : PLift (trees1045.Evidence v1045 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x1045 : PLift (Dead s1045) := ⟨OMA.SixtyOneDivision.end_tree v1045 emptyKnown h1045.down trees1045 pass1045.down⟩
def s1046 : Node := ⟨[191,283,6143,8191,12241,15607,18541,131071],[],324523732562150434269600144007961,109,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1046 : PLift (Dead s1046) := ⟨endWheel 1566846 [499423,524287,579583,1048447,1048573] emptyKnown (by decide +kernel)⟩
def s1047 : Node := ⟨[6143,15607,18541,216211,262111,391711],[],10141332529635234870236544192847,104,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1047 : PLift (Dead s1047) := ⟨endWheel 1572606 [499423,524221,524287,783421,1048573] emptyKnown (by decide +kernel)⟩
def s1048 : Node := ⟨[6143,12241,15607,18541,216211,262111],[],316917450608394735012714826657,99,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1048 : PLift (Dead s1048) := ⟨endWheel 1572606 [499423,524221,524287,1048573,1566847] emptyKnown (by decide +kernel)⟩
def s1049 : Node := ⟨[191,283,6143,15607,18541,262111,391711],[],2535344858607440650294832007881,102,499423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1049 : PLift (Dead s1049) := ⟨endWheel 1048572 [499423,524221,524287,579583,783421] emptyKnown (by decide +kernel)⟩
def s1050 : Node := ⟨[191,283,6143,8191,12241,15607,18541],[],2475938480382010011898895591,92,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1050 : PLift (Dead s1050) := ⟨endWheel 499422 [97927,131071,216211,262111,391711] (addKnown x975 (addKnown x981.down (addKnown x1006.down (addKnown x1008 (addKnown x1009.down (addKnown x1010 (addKnown x1011.down (addKnown x1015 (addKnown x1018 (addKnown x1025 (addKnown x1026.down (addKnown x1043.down (addKnown x1044.down (addKnown x1045.down (addKnown x1046.down (addKnown x1047.down (addKnown x1048.down (addKnown x1049.down emptyKnown)))))))))))))))))) (by decide +kernel)⟩
def s1051 : Node := ⟨[191,6143,24481,71881,131071,149503,262111,499423],[],1361133042599341970245301819203455622889,131,524221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1051 : WindowCase := ⟨s1051,19223560062,[524221,524287,1048573,1572607,4194271,12534271,16777183,25161727,33554167,36803071,63926143,67108351,100646911,150184063,200548351,400504843,536866807,802193407,878673343,1073733343,2147477503,2147483647,3204439087,3220676611,6104946751,6417498301,6441353221,8182546303,12882796543,12882804607,14077750087,14694350863],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1051 : PLift (header v1051=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1051_0 : PLift (piece v1051 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1051_1 : PLift (piece v1051 1 1=true) := ⟨by decide +kernel⟩
lemma x1051 : Dead s1051 := close_halves v1051 emptyKnown h1051.down b1051_0.down b1051_1.down
def s1052 : Node := ⟨[191,6143,15607,24481,71881,131071,149503,262111],[],42535492750329740780097083018419920401,126,524221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1052 : WindowCase := ⟨s1052,19223560062,[524221,524287,1048573,1572607,4194271,12534271,16777183,25161727,33554167,36803071,47694991,67108351,100646911,150184063,200548351,400504843,536866807,802193407,878673343,1073733343,1526239711,2147477503,2147483647,3052479487,3204439087,3220676611,6417498301,6441353221,12882796543,12882804607,14077750087,14694350863],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1052 : PLift (header v1052=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1052_0 : PLift (piece v1052 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1052_1 : PLift (piece v1052 1 1=true) := ⟨by decide +kernel⟩
lemma x1052 : Dead s1052 := close_halves v1052 emptyKnown h1052.down b1052_0.down b1052_1.down
def s1053 : Node := ⟨[191,6143,8191,24481,71881,131071,149503,499423],[],42535569861361064885789864603528676809,126,524221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1053 : PLift (Dead s1053) := ⟨endWheel 4194270 [524287,1048447,1048573,1572607,2096893] emptyKnown (by decide +kernel)⟩
def s1054 : Node := ⟨[524221,1572607,16777183,33554167,36803071,802193407,913764343,8182546303],[],26328072917192902405489422577703273750271842581570214977118076947,215,412249747423⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1054 : PLift (Dead s1054) := ⟨endRun 2 (by decide +kernel)⟩
def s1055 : Node := ⟨[6143,24481,71881,131071,223087,262111,499423],[],10633875356380962574184756836049457991,124,524221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1055 : WindowCase := ⟨s1055,412249747422,[524221,524287,1048573,1572607,4194271,12534271,16777183,25161727,33554167,36803071,63926143,67108351,100646911,114220543,200548351,536866807,802193407,913764343,1073733343,2147477503,2147483647,3220676611,6417498301,6441353221,8182546303,12882796543,12882804607,14077750087,29240459263,32071433293,51530825767,68718952447,87707100223,97810995703,102680748031,137437872127,174764571103,205359945631,226081127533,233893780453,274842779647,274842779713],[s1054]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1055 : PLift (header v1055=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1055_0 : PLift (piece v1055 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1055_1 : PLift (piece v1055 1 1=true) := ⟨by decide +kernel⟩
lemma x1055 : Dead s1055 := close_halves v1055 (addKnown x1054.down emptyKnown) h1055.down b1055_0.down b1055_1.down
def s1056 : Node := ⟨[6143,15607,24481,71881,131071,223087,262111],[],332309270271969218268484831375855519,119,524221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1056 : PLift (Dead s1056) := ⟨endWheel 12534270 [524221,524287,1048573,1572607,4194271] emptyKnown (by decide +kernel)⟩
def s1057 : Node := ⟨[73,191,6143,24481,71881,131071,262111,499423],[],664620188957759802999986841748006799,120,524221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1057 : PLift (Dead s1057) := ⟨endWheel 4194270 [524221,524287,892351,1048573,1572607] emptyKnown (by decide +kernel)⟩
def s1058 : Node := ⟨[73,191,6143,15607,24481,71881,131071,262111],[],20769422491682916576570952157111591,115,524221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1058 : PLift (Dead s1058) := ⟨endWheel 4194270 [524221,524287,892351,1048573,1572607] emptyKnown (by decide +kernel)⟩
def s1059 : Node := ⟨[73,191,6143,8191,15607,24481,71881],[],4951872871076818766910211001,93,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1059 : PLift (Dead s1059) := ⟨endWheel 524220 [131071,149503,223087,262111,499423] (addKnown x1051 (addKnown x1052 (addKnown x1053.down (addKnown x1055 (addKnown x1056.down (addKnown x1057.down (addKnown x1058.down emptyKnown))))))) (by decide +kernel)⟩
def s1060 : Node := ⟨[6143,24481,74167,131071,216211,499423,524221,524287],[],11150387139195764386271990322211198742054977,144,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1060 : WindowCase := ⟨s1060,340015148286,[1048573,1572607,1729687,3459373,4194271,12534271,16777183,25161727,27675007,33554167,55350013,63926143,67108351,100646911,200548351,536866807,607576063,802193407,1073733343,2147477503,2147483647,3220676611,4860608503,6417498301,6441353221,8182546303,12882796543,12882804607,14169595903,51530825767,58101834463,68718952447,97810995703,102680748031,113356826623,137437872127,155539472383,169377967711,205359945631,226713657343,274842779647,296325645127],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1060 : PLift (header v1060=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1060_0 : PLift (piece v1060 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1060_1 : PLift (piece v1060 1 1=true) := ⟨by decide +kernel⟩
lemma x1060 : Dead s1060 := close_halves v1060 emptyKnown h1060.down b1060_0.down b1060_1.down
def s1061 : Node := ⟨[6143,24481,74167,131071,216211,262111,499423,524287],[],5575204204794811728355288428630481254048907,143,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1061 : PLift (Dead s1061) := ⟨endWheel 12534270 [1048573,1572607,1729687,3459373,4194271] emptyKnown (by decide +kernel)⟩
def s1062 : Node := ⟨[6143,15607,24481,74167,131071,216211,524221,524287],[],348450295804214653262959361020117573213993,139,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1062 : PLift (Dead s1062) := ⟨endWheel 12534270 [1048573,1572607,1729687,3459373,4194271] emptyKnown (by decide +kernel)⟩
def s1063 : Node := ⟨[191,6143,24481,74167,131071,499423,524221,524287,579583],[],5709014769811116241380585089016578440961106971,153,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1063 : PLift (Dead s1063) := ⟨endWheel 16777182 [1048573,1572607,4194271,4636663,12534271] emptyKnown (by decide +kernel)⟩
def s1064 : Node := ⟨[73,127,191,283,6143,8191,15607,24481],[],2475970880474283097084346261,92,74167⟩
def v1064 : OMA.SixtyOneDivision.WindowCase := ⟨s1064,892350,[74167,131071,149503,216211,223087,262111,388111,499423,524221,524287,579583,776221],[s1060,s1061,s1062,s1063]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1064 : PLift (OMA.SixtyOneDivision.header v1064=true) := ⟨by decide +kernel⟩
private def trees1064 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf))) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1064 : PLift (trees1064.Evidence v1064 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x1064 : PLift (Dead s1064) := ⟨OMA.SixtyOneDivision.end_tree v1064 (addKnown x1060 (addKnown x1061.down (addKnown x1062.down (addKnown x1063.down emptyKnown)))) h1064.down trees1064 pass1064.down⟩
def s1065 : Node := ⟨[73,191,8191,12241,15607,49141,71881],[],19807091381279228683904869507,95,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1065 : Dead s1065 := endComposite (by decide)
def s1066 : Node := ⟨[73,127,191,283,8191,12241,15607,49141],[],9903683467600016111743366327,94,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1066 : Dead s1066 := endComposite (by decide)
def s1067 : Node := ⟨[8191,24571,71881,97927,524287,63926143,67108351,114220927],[],93536104892092226386911822643627414733935434677243,167,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1067 : PLift (Dead s1067) := ⟨endWheel 205367803902 [2147483647,4710218167,8182546303,58481114623,150726981343] emptyKnown (by decide +kernel)⟩
def s1068 : Node := ⟨[191,1048447,14349463,16777183,36803071,50138623,63926143,67108351],[],98079714643716658384145731765636407055726283140543276489,187,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1068 : PLift (Dead s1068) := ⟨endWheel 1099376361462 [8182546303,8588877823,38305907971,137422045183,781433172031] emptyKnown (by decide +kernel)⟩
def s1069 : Node := ⟨[191,71881,786271,2096893,9114487,16777183,33554167,50138623],[],1496577681629166427926337973774226374946442665669301,171,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1069 : PLift (Dead s1069) := ⟨endWheel 6408105006 [878673343,1073733343,1610283007,2147483647,4666617343] emptyKnown (by decide +kernel)⟩
def s1070 : Node := ⟨[191,786271,2096893,4194271,16777183,36803071,50138623,291663583],[],3064991089531603151414819024603095559640332662629060547,182,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1070 : PLift (Dead s1070) := ⟨endWheel 38305907970 [1610283007,2147483647,6408105007,25632420031,37332938623] emptyKnown (by decide +kernel)⟩
def s1071 : Node := ⟨[24571,149503,391711,524221,33554167,36803071,47694991],[],11417981558792273996514944601437503883821146377,154,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1071 : PLift (Dead s1071) := ⟨endWheel 97679341566 [802224127,1073733343,1526239711,2147483647,51342344191] emptyKnown (by decide +kernel)⟩
def s1072 : Node := ⟨[24571,149503,262111,391711,524287,33554167,36803071,47694991],[],2993155358466810087643653461805041583300816623398109,172,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1072 : PLift (Dead s1072) := ⟨endWheel 549686607870 [802224127,1073733343,1526239711,2147483647,51342344191,97679341567,206116487167,274842779713] emptyKnown (by decide +kernel)⟩
def s1073 : Node := ⟨[191,15607,71881,131071,149503,262111,786271,1048573,1566847],[],365375411991205694639227156766178143145302836147,159,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1073 : PLift (Dead s1073) := ⟨endWheel 3204439086 [878673343,1610283007,2147477503,2147483647,3052479487] emptyKnown (by decide +kernel)⟩
def s1074 : Node := ⟨[191,149503,783421,786271,2096893,36803071,63926143,67108351],[],1496577679072873957586755427040764888719978858191529,171,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1074 : PLift (Dead s1074) := ⟨endWheel 29240394750 [1610283007,2147483647,6408105007,8182546303,25632420031] emptyKnown (by decide +kernel)⟩
def s1075 : Node := ⟨[15607,223087,262111,391711,786271,1048573,33554167,36803071],[],93536105113454900508671180955602719547207869650563,167,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1075 : PLift (Dead s1075) := ⟨endWheel 29240459262 [802224127,1073733343,1610283007,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s1076 : Node := ⟨[15607,524221,786271,1048573,1566847,33554167,36803071,114220543],[],383123885904694132211972347216690862935034251313612729,179,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1076 : PLift (Dead s1076) := ⟨endWheel 103058112510 [913764343,1073733343,1610283007,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s1077 : Node := ⟨[223087,499423,783421,786271,2096893,16777183,33554167,36803071],[],766247772931737387269478982273361124338916252039377921,180,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1077 : PLift (Dead s1077) := ⟨endWheel 350813677152 [1073733343,1610283007,2147483647,29240459263,103058112511] emptyKnown (by decide +kernel)⟩
def s1078 : Node := ⟨[71881,783421,786271,2096893,16777183,33554167,63926143,114220543],[],98079715207296330498081862816630947085992606888314367719,187,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1078 : PLift (Dead s1078) := ⟨endWheel 103058112510 [913764343,1073733343,1610283007,2147483647,8182546303] emptyKnown (by decide +kernel)⟩
def s1079 : Node := ⟨[499423,786271,16777183,33554167,36803071,38273023,200555743,400504843],[],6427752180672612369639305600296713597813280753413961382717597,203,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1079 : PLift (Dead s1079) := ⟨endRun 2 (by decide +kernel)⟩
def s1080 : Node := ⟨[191,499423,524221,786271,16777183,33554167,36803071,38273023,200555743],[],1606938049180434275157354605144663402487798848710963696765669,201,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1080 : PLift (Dead s1080) := ⟨endWheel 102529240062 [1073733343,1604445943,1610283007,2147483647,6104946751] emptyKnown (by decide +kernel)⟩
def s1081 : Node := ⟨[524221,786271,6267367,16777183,33554167,36803071,57110527,63926143],[],50216813934509039275221337535346416477716483415686002635939,196,802224127⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1081 : PLift (Dead s1081) := ⟨endWheel 274842779646 [1073733343,1610283007,2147483647,8182546303,103058112511] emptyKnown (by decide +kernel)⟩
def s1082 : Node := ⟨[73,191,8191,12241,15607,24571,71881],[],9903747223894750371222127117,94,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1082 : WindowCase := ⟨s1082,802224126,[97927,131071,149503,223087,262111,391711,499423,524221,524287,783421,786271,892351,1048447,1048573,1566847,2096893,4194271,6267367,9114487,14349463,16777183,32570701,33554167,36457951,36803071,38273023,47694991,50138623,57110527,57189367,63926143,67108351,100278271,114220543,114220927,200555743,260565607,291663583,400504843,459182263,536866807,612366631],[s1067,s1068,s1069,s1070,s1071,s1072,s1073,s1074,s1075,s1076,s1077,s1078,s1079,s1080,s1081]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1082 : PLift (header v1082=true) := ⟨by decide +kernel⟩
private def trees1082 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1082 : PLift (trees1082.Evidence v1082 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x1082 : Dead s1082 := OMA.SixtyOneDivision.end_tree v1082 (addKnown x1067.down (addKnown x1068.down (addKnown x1069.down (addKnown x1070.down (addKnown x1071.down (addKnown x1072.down (addKnown x1073.down (addKnown x1074.down (addKnown x1075.down (addKnown x1076.down (addKnown x1077.down (addKnown x1078.down (addKnown x1079.down (addKnown x1080.down (addKnown x1081.down emptyKnown))))))))))))))) h1082.down trees1082 pass1082.down
def s1083 : Node := ⟨[8191,15607,24571,74167,97927,131071,216211],[],166153644755009378161456219726828631,118,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1083 : PLift (Dead s1083) := ⟨endWheel 536866806 [1729687,3459373,4194271,27675007,33554167,50138623,55350013,67108351] emptyKnown (by decide +kernel)⟩
def s1084 : Node := ⟨[191,283,8191,74167,499423,786271,4194271,16777183,50138623],[],11692013098995414741617740713307371680530686376819,164,6104946751⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1084 : WindowCase := ⟨s1084,44017670684670,[38305907971,103058112511,137437872127,155539472383,206091064351,226714714111,296325645127,453374077951,523619045503,820332299263,824464900087,1375384294807,1813717712887,1816221479551,2720019607231,3141454573063,3281348559871,3285483687943,4920424161403,6561908916223,13189828118527,14509741703167,26382876803071,29704412755711],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1084 : PLift (header v1084=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1084_0 : PLift (piece v1084 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1084_1 : PLift (piece v1084 1 1=true) := ⟨by decide +kernel⟩
lemma x1084 : Dead s1084 := close_halves v1084 emptyKnown h1084.down b1084_0.down b1084_1.down
def s1085 : Node := ⟨[8191,97927,499423,786271,4194271,16777183,55350271,4860608503],[],1532495540951870216251037154793473281596832633115583553,181,6104946751⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1085 : PLift (Dead s1085) := ⟨endWheel 824464900086 [103058112511,137437872127,205367803903,206091064351,523619045503] emptyKnown (by decide +kernel)⟩
def s1086 : Node := ⟨[191,283,8191,15607,24571,74167,97927,131071],[],41538603308538982372595256693203713,116,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1086 : WindowCase := ⟨s1086,6104946750,[262111,499423,524221,524287,579583,786271,1048447,1048573,2096893,4194271,4636663,16777183,33554167,47694991,50138623,55350271,56663587,63926143,67108351,113327173,400504843,442802167,536866807,593421001,593492863,607576063,906617407,1073733343,1186985983,1312175911,1526239711,1610283007,1770992491,2147205121,2147477503,2147483647,2261391871,2315048737,3052479487,3204439087,4747365751,4860608503],[s1084,s1085]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1086 : PLift (header v1086=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1086_0 : PLift (piece v1086 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1086_1 : PLift (piece v1086 1 1=true) := ⟨by decide +kernel⟩
lemma x1086 : Dead s1086 := close_halves v1086 (addKnown x1084 (addKnown x1085.down emptyKnown)) h1086.down b1086_0.down b1086_1.down
def s1087 : Node := ⟨[8191,15607,24571,74167,97927,216211],[],1267661380129924835863434472361,101,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1087 : PLift (Dead s1087) := ⟨endWheel 2147477502 [262111,499423,524221,524287,786271,1048447,1048573,1729687,2096893,3459373,16777183,27675007,50138623,55350013,63926143,607576063,1610283007] emptyKnown (by decide +kernel)⟩
def s1088 : Node := ⟨[191,283,8191,15607,24571,74167,97927],[],316916810801313657274265525503,99,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1088 : PLift (Dead s1088) := ⟨endWheel 50138622 [262111,499423,524221,524287,579583,786271,1048447,1048573,2096893,4636663,16777183,47694991] emptyKnown (by decide +kernel)⟩
def s1089 : Node := ⟨[15607,24571,131071,262111,783421,1729687,2147477503,4860608503],[],47890485652745576346093065950131286923789439147010807,176,38879973073⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1089 : PLift (Dead s1089) := ⟨endWheel 55286220818430 [85000278553,103057457311,130904524063,153995499127,196341553663,206116487167,410686523461,410738229247,549686607871,824459658487,1099503239167,10880035654783,13143623335903,26283937501567,26287246671871,52574092232191,52759178289151] emptyKnown (by decide +kernel)⟩
def s1090 : Node := ⟨[15607,24571,131071,262111,783421,1048573,1729687,2147483647,4860608503],[],50216813883813412365107919805674720382176962157866073274139,196,38879973073⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1090 : PLift (Dead s1090) := ⟨endWheel 26287246671870 [85000278553,103057457311,130904524063,153995499127,196341553663,206116487167,410686523461,410738229247,549686607871,824459658487,1099500093463,1099503239167,8378920351231,8796067856383,10880035654783,13143623335903,26283937501567] emptyKnown (by decide +kernel)⟩
def s1091 : Node := ⟨[74167,262111,499423,786271,1048573,3459373,33554167,6417809407],[],1532495541019898656466278316546567561360670728383131497,181,38879973073⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1091 : PLift (Dead s1091) := ⟨endRun 2 (by decide +kernel)⟩
def s1092 : Node := ⟨[74167,524287,783421,786271,3459373,4194271,63926143,8588877823],[],49039857307889842752956982691993048585473158699813708801,186,38879973073⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1092 : PLift (Dead s1092) := ⟨endRun 2 (by decide +kernel)⟩
def s1093 : Node := ⟨[8191,12241,15607,24571,74167,131071,216211],[],20769417683029907973024656996294273,115,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1093 : WindowCase := ⟨s1093,38879973072,[262111,391711,499423,524221,524287,783421,786271,1048447,1048573,1566847,1729687,2096893,3459373,4194271,6267367,16777183,27675007,33554167,55350013,63926143,67108351,100278271,200555743,536866807,607576063,802224127,1073733343,1604445943,1604452351,1610283007,2147205121,2147477503,2147483647,2315048737,3208880221,4860608503,6417760441,6417809407,8182546303,8588877823,14169595903,37040779807],[s1089,s1090,s1091,s1092]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1093 : PLift (header v1093=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1093_0 : PLift (piece v1093 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1093_1 : PLift (piece v1093 1 1=true) := ⟨by decide +kernel⟩
lemma x1093 : Dead s1093 := close_halves v1093 (addKnown x1089.down (addKnown x1090.down (addKnown x1091.down (addKnown x1092.down emptyKnown)))) h1093.down b1093_0.down b1093_1.down
def s1094 : Node := ⟨[391711,524221,524287,33554167,63926143,113327173,593492863,1610283007],[],6427752178851468783736126504194603655964241229606312208871257,203,8182546303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1094 : PLift (Dead s1094) := ⟨endRun 2 (by decide +kernel)⟩
def s1095 : Node := ⟨[191,283,8191,12241,15607,24571,74167,131071],[],5192378435976040144423279965499879,113,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1095 : WindowCase := ⟨s1095,8182546302,[262111,391711,499423,524221,524287,579583,783421,786271,1048447,1048573,1566847,2096893,4194271,4636663,6267367,16777183,33554167,47694991,55350271,56663587,63926143,67108351,100278271,113327173,200555743,400504843,442802167,536866807,593421001,593492863,607576063,802224127,906617407,1073733343,1186985983,1312175911,1526239711,1604445943,1604452351,1610283007,1770992491,2147205121,2147477503,2147483647,2261391871,2315048737,3052479487,3204439087,3208880221,4747365751,4860608503,6104946751,6408105007,6417760441,6417809407],[s1094]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1095 : PLift (header v1095=true) := ⟨by decide +kernel⟩
private def trees1095 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1095 : PLift (trees1095.Evidence v1095 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩⟩⟩
lemma x1095 : Dead s1095 := OMA.SixtyOneDivision.end_tree v1095 (addKnown x1094.down emptyKnown) h1095.down trees1095 pass1095.down
def s1096 : Node := ⟨[8191,12241,15607,24571,74167,216211],[],158459290636600834456322580863,98,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1096 : PLift (Dead s1096) := ⟨endWheel 1048572 [262111,391711,499423,524221,524287,783421,786271,1048447] emptyKnown (by decide +kernel)⟩
def s1097 : Node := ⟨[191,283,8191,12241,15607,24571,74167],[],39615005882125261456945319449,96,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1097 : PLift (Dead s1097) := ⟨endWheel 579582 [262111,391711,499423,524221,524287] emptyKnown (by decide +kernel)⟩
def s1098 : Node := ⟨[127,8191,15607,24571,97927,131071,149503,216211],[],42535622051311731862358839250113227233,126,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1098 : WindowCase := ⟨s1098,102670779732,[262111,499423,524221,524287,786271,1048447,1048573,1729687,2096893,3459373,4194271,6241033,16777183,27675007,33292033,33554167,50138623,55350013,63926143,67108351,151895047,532610821,536866807,1073733343,1585222381,1610283007,2130434143,2147205121,2147477503,2147483647,4260888607,4261412863,8182546303,8522758417,8522760703,8588877823,9796632583,14169595903,17043546271,38581341937,68718952447,85000278553],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1098 : PLift (header v1098=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1098_0 : PLift (piece v1098 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1098_1 : PLift (piece v1098 1 1=true) := ⟨by decide +kernel⟩
lemma x1098 : Dead s1098 := close_halves v1098 emptyKnown h1098.down b1098_0.down b1098_1.down
def s1099 : Node := ⟨[24571,149503,388111,524221,4636663,50138623,63926143,67108351,2147483647],[],411376139338300677344822785594132448419048468907736006745824809,209,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1099 : PLift (Dead s1099) := ⟨endWheel 2199006445566 [206116487167,274842779647,1220643248767,1254122061823,1386390056977] emptyKnown (by decide +kernel)⟩
def s1100 : Node := ⟨[24571,149503,262111,388111,524287,4636663,50138623,63926143,67108351,2147483647],[],107839786696595846777008283986540025229603550698558304124127749526653,227,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1100 : PLift (Dead s1100) := ⟨endWheel 549686607870 [8182546303,12717621247,25435242493,206116487167,274842779713] emptyKnown (by decide +kernel)⟩
def s1101 : Node := ⟨[15607,97927,524221,6209773,16777183,33554167,338474791,1610283007,2147483647],[],842498333498516130905544724402628231363593219917022930945328840711,220,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1101 : PLift (Dead s1101) := ⟨endWheel 1386392743806 [10831193311,102670779733,203481841663,205367803903,274842779647] emptyKnown (by decide +kernel)⟩
def s1102 : Node := ⟨[15607,149503,262111,50138623,198712831,536866807,1186985983,1610283007,2147477503],[],3450873173475298049656680895369874180309317468249877115754037646083471,232,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1102 : PLift (Dead s1102) := ⟨endWheel 6260107913286 [130904524063,151934205823,549686607871,1254122061823,5015856746623] emptyKnown (by decide +kernel)⟩
def s1103 : Node := ⟨[15607,149503,262111,1048573,50138623,198712831,536866807,1186985983,1610283007,2147483647],[],3618502788750038948544731459503597591975634179955965124383043396551605053267,252,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1103 : PLift (Dead s1103) := ⟨endWheel 6260107913286 [130904524063,151934205823,549686607871,1254122061823,5015856746623] emptyKnown (by decide +kernel)⟩
def s1104 : Node := ⟨[97927,149503,776221,786271,2096893,16777183,63926143,67108351,1186985983],[],411376139437579568475514090659630288353357018745649402536377567,209,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1104 : PLift (Dead s1104) := ⟨endRun 2 (by decide +kernel)⟩
def s1105 : Node := ⟨[97927,149503,579583,776221,2096893,16777183,63926143,67108351,1610283007,2147483647],[],883423532403837830558723300295845761762982211045947389320549583171541633,240,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1105 : PLift (Dead s1105) := ⟨endRun 2 (by decide +kernel)⟩
def s1106 : Node := ⟨[149503,499423,786271,1048447,16777183,33554167,50138623,397425151,593492863,2147483647],[],226156424299934327749719086412783286444634715232270723764409618324651426793,248,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1106 : PLift (Dead s1106) := ⟨endWheel 1254122061822 [103058112511,137422045183,813926709247,824464900087,1099376361463] emptyKnown (by decide +kernel)⟩
def s1107 : Node := ⟨[149503,499423,786271,1048447,16777183,33554167,50138623,397425151,593492863],[],105312291721462560571349061552496789021944396316174007989737962519,217,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1107 : PLift (Dead s1107) := ⟨endWheel 813926709246 [3179401207,8588877823,12717604831,103058112511,137422045183] emptyKnown (by decide +kernel)⟩
def s1108 : Node := ⟨[149503,499423,1048447,4636663,16777183,50138623,397425151,1073733343,1610283007,2147483647],[],115792089256920574229501714400585929947812633773899373024992295901772045948649,257,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1108 : PLift (Dead s1108) := ⟨endRun 2 (by decide +kernel)⟩
def s1109 : Node := ⟨[149503,499423,1048447,4636663,16777183,50138623,397425151,1073733343,1610283007],[],53919893368538686818462052018869659847897614176290569455028914546967,226,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1109 : PLift (Dead s1109) := ⟨endWheel 1099376361462 [3179401207,8588877823,12717604831,137422045183,813926709247] emptyKnown (by decide +kernel)⟩
def s1110 : Node := ⟨[149503,499423,786271,1048447,4636663,16777183,50138623,397425151,1073733343,2147483647],[],56539106117592034441685282271294004735154351268663443038950057982560706697,246,2261391871⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1110 : PLift (Dead s1110) := ⟨endWheel 813926709246 [3179401207,8588877823,12717604831,103058112511,137422045183] emptyKnown (by decide +kernel)⟩
def s1111 : Node := ⟨[127,191,283,8191,15607,24571,97927,131071,149503],[],10633954695827469658602394595956589959,124,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1111 : WindowCase := ⟨s1111,2261391870,[262111,388111,499423,524221,524287,579583,776221,786271,1048447,1048573,2096893,3104887,4194271,4600447,4636663,6209773,6241033,16777183,33292033,33554167,47694991,50138623,55350271,63926143,67108351,99356287,99356671,147214303,151895047,198712831,294428671,338474791,397425151,397425661,400504843,442802167,532610821,536866807,593421001,593492863,794851327,878683303,1073733343,1121862373,1177714687,1186985983,1312175911,1526239711,1585222381,1610283007,1770992491,2130434143,2147205121,2147477503,2147483647],[s1099,s1100,s1101,s1102,s1103,s1104,s1105,s1106,s1107,s1108,s1109,s1110]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1111 : PLift (header v1111=true) := ⟨by decide +kernel⟩
private def trees1111 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf)))))) .leaf))) (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf))) .leaf) (.fork .leaf (.fork .leaf .leaf)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1111 : PLift (trees1111.Evidence v1111 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩⟩
lemma x1111 : Dead s1111 := OMA.SixtyOneDivision.end_tree v1111 (addKnown x1099.down (addKnown x1100.down (addKnown x1101.down (addKnown x1102.down (addKnown x1103.down (addKnown x1104.down (addKnown x1105.down (addKnown x1106.down (addKnown x1107.down (addKnown x1108.down (addKnown x1109.down (addKnown x1110.down emptyKnown)))))))))))) h1111.down trees1111 pass1111.down
def s1112 : Node := ⟨[73,127,8191,15607,24571,97927,131071,216211],[],20769485627350330267300290062796503,115,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1112 : PLift (Dead s1112) := ⟨endWheel 2096892 [262111,499423,524221,524287,786271,1048447,1048573,1729687] emptyKnown (by decide +kernel)⟩
def s1113 : Node := ⟨[73,127,191,283,8191,15607,24571,97927,131071],[],5192395422134708233801159879767169,113,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1113 : PLift (Dead s1113) := ⟨endWheel 6209772 [223087,262111,388111,499423,524221,524287,579583,776221,786271,892351,1048447,1048573,2096893,3104887,4194271,4600447,4636663] emptyKnown (by decide +kernel)⟩
def s1114 : Node := ⟨[127,8191,15607,24571,97927,149503,216211],[],324523518179549495024519834670623,109,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1114 : PLift (Dead s1114) := ⟨endWheel 1048446 [262111,499423,524221,524287,786271] emptyKnown (by decide +kernel)⟩
def s1115 : Node := ⟨[127,191,283,8191,15607,24571,97927,149503],[],81131254784257918674629739575929,107,223087⟩
def v1115 : OMA.SixtyOneDivision.WindowCase := ⟨s1115,1048446,[262111,388111,499423,524221,524287,579583,776221,786271],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1115 : PLift (OMA.SixtyOneDivision.header v1115=true) := ⟨by decide +kernel⟩
private def trees1115 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1115 : PLift (trees1115.Evidence v1115 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩
def x1115 : PLift (Dead s1115) := ⟨OMA.SixtyOneDivision.end_tree v1115 emptyKnown h1115.down trees1115 pass1115.down⟩
def s1116 : Node := ⟨[73,127,191,283,8191,15607,24571,97927],[],39615135477220042830230637439,96,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1116 : PLift (Dead s1116) := ⟨endWheel 524286 [223087,262111,388111,499423,524221] emptyKnown (by decide +kernel)⟩
def s1117 : Node := ⟨[127,8191,12241,15607,24571,131071,149503,216211],[],5317007051478212441176943552448620039,123,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1117 : PLift (Dead s1117) := ⟨endWheel 3109212 [262111,391711,499423,524221,524287,783421,786271,1048447,1048573,1566847,1729687,2096893] emptyKnown (by decide +kernel)⟩
def s1118 : Node := ⟨[127,191,283,8191,12241,15607,24571,131071,149503],[],1329257910807275379527116242191679697,121,223087⟩
def v1118 : OMA.SixtyOneDivision.WindowCase := ⟨s1118,4600446,[262111,388111,391711,499423,524221,524287,579583,776221,783421,786271,1048447,1048573,1566847,2096893,3104887,3109213,4194271],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1118 : PLift (OMA.SixtyOneDivision.header v1118=true) := ⟨by decide +kernel⟩
private def trees1118 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1118 : PLift (trees1118.Evidence v1118 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩⟩
def x1118 : PLift (Dead s1118) := ⟨OMA.SixtyOneDivision.end_tree v1118 emptyKnown h1118.down trees1118 pass1118.down⟩
def s1119 : Node := ⟨[73,127,8191,12241,15607,24571,131071,216211],[],2596212214857959426940709412712449,112,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1119 : PLift (Dead s1119) := ⟨endWheel 783420 [262111,391711,499423,524221,524287] emptyKnown (by decide +kernel)⟩
def s1120 : Node := ⟨[73,127,191,283,8191,12241,15607,24571,131071],[],649056055657285156187364037377127,110,223087⟩
def v1120 : OMA.SixtyOneDivision.WindowCase := ⟨s1120,776220,[223087,262111,388111,391711,499423,524221,524287,579583],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1120 : PLift (OMA.SixtyOneDivision.header v1120=true) := ⟨by decide +kernel⟩
private def trees1120 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1120 : PLift (trees1120.Evidence v1120 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x1120 : PLift (Dead s1120) := ⟨OMA.SixtyOneDivision.end_tree v1120 emptyKnown h1120.down trees1120 pass1120.down⟩
def s1121 : Node := ⟨[127,191,283,8191,12241,15607,24571,149503],[],10141510408917879466297779388207,104,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1121 : PLift (Dead s1121) := ⟨endWheel 524286 [262111,388111,391711,499423,524221] emptyKnown (by decide +kernel)⟩
def s1122 : Node := ⟨[73,127,191,283,8191,12241,15607,24571],[],4951942501829429516730352537,93,223087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1122 : PLift (Dead s1122) := ⟨endWheel 524220 [223087,262111,388111,391711,499423] emptyKnown (by decide +kernel)⟩
def s1123 : Node := ⟨[73,127,191,283,8191,12241,15607,24571],[],4951942501829429516730352537,93,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1123 : PLift (Dead s1123) := ⟨endWheel 223086 [74167,97927,131071,149503,216211] (addKnown x1083.down (addKnown x1086 (addKnown x1087.down (addKnown x1088.down (addKnown x1093 (addKnown x1095 (addKnown x1096.down (addKnown x1097.down (addKnown x1098 (addKnown x1111 (addKnown x1112.down (addKnown x1113.down (addKnown x1114.down (addKnown x1115.down (addKnown x1116.down (addKnown x1117.down (addKnown x1118.down (addKnown x1119.down (addKnown x1120.down (addKnown x1121.down (addKnown x1122.down emptyKnown))))))))))))))))))))) (by decide +kernel)⟩
def s1124 : Node := ⟨[73,191,6143,8191,12241,15607,71881],[],2476037572601255607440377961,92,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1124 : PLift (Dead s1124) := ⟨endWheel 391710 [97927,131071,149503,223087,262111] emptyKnown (by decide +kernel)⟩
def s1125 : Node := ⟨[73,127,191,283,6143,8191,12241,15607],[],1238036009472068109611922821,91,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1125 : PLift (Dead s1125) := ⟨endWheel 223086 [74167,97927,131071,149503,216211] emptyKnown (by decide +kernel)⟩
def s1126 : Node := ⟨[73,127,191,283,6143,8191,12241,15607],[],1238036009472068109611922821,91,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1126 : PLift (Dead s1126) := ⟨endWheel 74166 [18541,24481,24571,49141,71881] (addKnown x1050.down (addKnown x1059.down (addKnown x1064.down (addKnown x1065 (addKnown x1066 (addKnown x1082 (addKnown x1123.down (addKnown x1124.down (addKnown x1125.down emptyKnown))))))))) (by decide +kernel)⟩
def s1127 : Node := ⟨[6143,16381,18541,97927,131071,216211,249727],[],332307047060814354092106534286170979,119,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1127 : WindowCase := ⟨s1127,3732188766210,[9492991,25161727,27675007,33548287,50138623,55350013,67108351,100646911,127860223,151887871,303775741,536866807,607551487,2045763583,2147483647,2430205927,2430205951,3220676611,4294148101,4860411901,6441353221,12882804607,16366108543,29157724927,32070145207,38883294847,51530825767,68718952447,113356826623,137412739231,155533180927,205367803903,226713657343,274825478461,311066329087,340015148287,352019092261,412249747423,466523598847,616003134463,622132717567,680030272003,821320799743,824348508163,1099503239167,1244037484567,1244265435103,1648697065471,1648986424831,1727799180703,1859240259313,2199006445567,2370656413183,2488530894847,3297972849151],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1127 : PLift (header v1127=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1127_0 : PLift (piece v1127 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1127_1 : PLift (piece v1127 1 1=true) := ⟨by decide +kernel⟩
lemma x1127 : Dead s1127 := close_halves v1127 emptyKnown h1127.down b1127_0.down b1127_1.down
def s1128 : Node := ⟨[16381,131071,216211,1048573,1572607,4746493,50138623,4091543551],[],191561942609420843116807570048293730732546272634406783,178,65452709887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1128 : PLift (Dead s1128) := ⟨endWheel 35177828993022 [680029864153,1099500093463,1099503239167,8796067856383,9954088808977] emptyKnown (by decide +kernel)⟩
def s1129 : Node := ⟨[1951,216211,1048573,1572607,4746493,50138623,4294148101],[],182687704669599376256799992659158144124855082633,158,65452709887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1129 : PLift (Dead s1129) := ⟨endWheel 3455612198910 [137412739231,261858787327,274825478461,680029864153,1047435149311] emptyKnown (by decide +kernel)⟩
def s1130 : Node := ⟨[131071,1729687,25161727,50138623,607551103,2147477503,2147483647,32726354431],[],6739986666804094913386678888332722437331401646080411503919242949097,223,65452709887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1130 : PLift (Dead s1130) := ⟨endWheel 1688562032443902 [1099503239167,4188973367167,6595945439233,70368542818303,348175296715591] emptyKnown (by decide +kernel)⟩
def s1131 : Node := ⟨[131071,1729687,25161727,50138623,63918661,607551103,2147477503,2147483647],[],13164036459003993611688801115496179620254251058369459534119725107,214,65452709887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1131 : PLift (Dead s1131) := ⟨endWheel 70368542818302 [68718952447,77766541183,523621670911,1099503239167,6595945439233] emptyKnown (by decide +kernel)⟩
def s1132 : Node := ⟨[1951,97927,1572607,3459373,4746493,16777183,33548287,536866807,2147483647],[],822752278677840559627698807113310168938126349703746323129242823,210,65452709887⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1132 : PLift (Dead s1132) := ⟨endWheel 929619640020 [97820455423,130905415873,205367803903,261858787327,782563643383] emptyKnown (by decide +kernel)⟩
def s1133 : Node := ⟨[1951,6143,16381,18541,97927,131071,216211],[],2596159201110207565996867973396227,112,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1133 : WindowCase := ⟨s1133,65452709886,[524287,1048573,1572607,1729687,2373247,3459373,3995647,4194271,4746493,9492991,16777183,25161727,27675007,33548287,33554167,50138623,55350013,63918661,67108351,100646911,151887871,255721471,303775741,511442941,536866807,607551103,607551487,1022698591,1073733343,2147477503,2147483647,2430205927,2430205951,3220676611,4091543551,4294148101,4860411901,6136312513,6441353221,6749238673,12272632831,12882796543,12882804607,14169595903,16366174207,29157724927,32070145207,32726354431,32732348413,37041650881,38883294847,51530825767,53993909383,53993940607,65452708861],[s1128,s1129,s1130,s1131,s1132]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1133 : PLift (header v1133=true) := ⟨by decide +kernel⟩
private def trees1133 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1133 : PLift (trees1133.Evidence v1133 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩
lemma x1133 : Dead s1133 := OMA.SixtyOneDivision.end_tree v1133 (addKnown x1128.down (addKnown x1129.down (addKnown x1130.down (addKnown x1131.down (addKnown x1132.down emptyKnown))))) h1133.down trees1133 pass1133.down
def s1134 : Node := ⟨[191,249727,579583,2373247,16777183,50138623,4294148101,12882796543],[],784637716964892424751839309431663494168852657112756507163,190,29157724927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1134 : PLift (Dead s1134) := ⟨endWheel 4397207655390 [38305907971,113357161471,137412739231,274825478461,3281348559871] emptyKnown (by decide +kernel)⟩
def s1135 : Node := ⟨[191,249727,579583,1572607,2373247,16777183,50138623,4294148101],[],95780971316625766369654896511967683612776657241672987,177,29157724927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1135 : PLift (Dead s1135) := ⟨endRun 2 (by decide +kernel)⟩
def s1136 : Node := ⟨[191,97927,524287,4194271,33548287,127860223,593492863,607551103,12882804607],[],210624583348034428756617713036318092860144969445143951478741671079,218,29157724927⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1136 : PLift (Dead s1136) := ⟨endWheel 820332299262 [77766541183,137437872127,205367803903,410168594431,412249747423] emptyKnown (by decide +kernel)⟩
def s1137 : Node := ⟨[191,283,6143,16381,18541,97927,131071,249727],[],83077146004496525531728887511599317,117,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1137 : WindowCase := ⟨s1137,29157724926,[524287,579583,1048573,1572607,2373247,4194271,4636663,4746493,9492991,16777183,25161727,27815503,33548287,33554167,50138623,55350271,67108351,100646911,127860223,141345481,150184063,151887871,222524023,303775741,442802167,536866807,593492863,607551103,607551487,1073733343,1186985983,1312175911,2045763583,2147477503,2147483647,2430205927,2430205951,2656380631,3204439087,3220676611,3541768771,3626320651,4294148101,4860411901,6441353221,9046110847,10497405031,10625522527,12882796543,12882804607,16366108543,19223560063,20994814591,21251045047,21492124831],[s1134,s1135,s1136]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1137 : PLift (header v1137=true) := ⟨by decide +kernel⟩
private def trees1137 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1137 : PLift (trees1137.Evidence v1137 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩
lemma x1137 : Dead s1137 := OMA.SixtyOneDivision.end_tree v1137 (addKnown x1134.down (addKnown x1135.down (addKnown x1136.down emptyKnown))) h1137.down trees1137 pass1137.down
def s1138 : Node := ⟨[191,283,1951,6143,16381,18541,97927,131071],[],649042802159048566283994359981621,110,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1138 : PLift (Dead s1138) := ⟨endWheel 3995646 [524287,579583,1048573,1572607,2373247] emptyKnown (by decide +kernel)⟩
def s1139 : Node := ⟨[6143,16381,18541,131071,216211,249727,391711],[],1329238368491209282994201217761907547,121,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1139 : PLift (Dead s1139) := ⟨endWheel 2373246 [524287,783421,1048573,1572607,1729687] emptyKnown (by decide +kernel)⟩
def s1140 : Node := ⟨[191,283,6143,16381,18541,131071,249727,391711],[],332311129091745264457800752152685981,119,524287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1140 : PLift (Dead s1140) := ⟨endWheel 2373246 [524287,579583,783421,1048573,1572607] emptyKnown (by decide +kernel)⟩
def s1141 : Node := ⟨[191,283,1951,6143,12241,16381,18541],[],618986493943966010509081133,90,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1141 : PLift (Dead s1141) := ⟨endWheel 524286 [97927,131071,216211,249727,391711] (addKnown x1127 (addKnown x1133 (addKnown x1137 (addKnown x1138.down (addKnown x1139.down (addKnown x1140.down emptyKnown)))))) (by decide +kernel)⟩
def s1142 : Node := ⟨[73,191,1951,6143,16381,24481,71881],[],1237971965463036535353590963,91,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1142 : PLift (Dead s1142) := ⟨endWheel 892350 [131071,149503,223087,249727,524287] emptyKnown (by decide +kernel)⟩
def s1143 : Node := ⟨[73,127,191,283,1951,6143,16381,24481],[],618994593991555433524066343,90,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1143 : PLift (Dead s1143) := ⟨endWheel 579582 [74167,131071,149503,216211,223087,249727,388111,524287] emptyKnown (by decide +kernel)⟩
def s1144 : Node := ⟨[73,191,1951,12241,16381,49141,71881],[],4951787835792327165454614241,93,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1144 : Dead s1144 := endComposite (by decide)
def s1145 : Node := ⟨[73,127,191,283,1951,12241,16381,49141],[],2475928362240536868624591901,92,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1145 : Dead s1145 := endComposite (by decide)
def s1146 : Node := ⟨[24571,1048573,33548287,36803071,50138623,67108351,114220927,127860223],[],401734512492888741261185646580555958494083916261427282877071,199,153064063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1146 : PLift (Dead s1146) := ⟨endWheel 206116487166 [536866807,2147477503,2147483647,16366108543,58481114623] emptyKnown (by decide +kernel)⟩
def s1147 : Node := ⟨[73,191,1951,12241,16381,24571,71881],[],2475944301362472696574862671,92,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1147 : WindowCase := ⟨s1147,153064062,[97927,131071,149503,223087,249727,391711,524287,783421,786271,892351,1048573,1566847,3995647,4194271,6267367,14349463,16777183,32570701,33548287,33554167,36803071,38273023,50138623,57110527,57189367,63918661,67108351,95876041,100278271,114220543,114220927,127860223],[s1146]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1147 : PLift (header v1147=true) := ⟨by decide +kernel⟩
private def trees1147 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf)) .leaf)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1147 : PLift (trees1147.Evidence v1147 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩
lemma x1147 : Dead s1147 := OMA.SixtyOneDivision.end_tree v1147 (addKnown x1146.down emptyKnown) h1147.down trees1147 pass1147.down
def s1148 : Node := ⟨[73,127,191,283,1951,12241,16381,24571],[],1237989373203887413747682131,91,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1148 : WindowCase := ⟨s1148,100278270,[74167,97927,131071,149503,216211,223087,249727,388111,391711,524287,579583,776221,783421,786271,892351,1048573,1566847,1729687,3104887,3109213,3459373,3995647,4194271,4600447,4636663,6209773,6241033,6267367,7928863,10577407,10828381,14349463,16777183,21154813,27675007,32570701,33292033,33548287,33554167,38273023,50138623,55350013,55350271,56663587,57110527,57189367,63918661,66572383,67108351,70673023,75353671,80611417,95876041,99356287,99356671],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1148 : PLift (header v1148=true) := ⟨by decide +kernel⟩
private def trees1148 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1148 : PLift (trees1148.Evidence v1148 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩
lemma x1148 : Dead s1148 := OMA.SixtyOneDivision.end_tree v1148 emptyKnown h1148.down trees1148 pass1148.down
def s1149 : Node := ⟨[73,191,1951,6143,12241,16381,71881],[],619011267073772731067493443,90,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1149 : PLift (Dead s1149) := ⟨endWheel 391710 [97927,131071,149503,223087,249727] emptyKnown (by decide +kernel)⟩
def s1150 : Node := ⟨[73,127,191,283,1951,6143,12241,16381],[],309509939342781343154613623,89,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1150 : PLift (Dead s1150) := ⟨endWheel 223086 [74167,97927,131071,149503,216211] emptyKnown (by decide +kernel)⟩
def s1151 : Node := ⟨[73,127,191,283,1951,6143,12241,16381],[],309509939342781343154613623,89,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1151 : PLift (Dead s1151) := ⟨endWheel 74166 [18541,24481,24571,49141,71881] (addKnown x1141.down (addKnown x1142.down (addKnown x1143.down (addKnown x1144 (addKnown x1145 (addKnown x1147 (addKnown x1148 (addKnown x1149.down (addKnown x1150.down emptyKnown))))))))) (by decide +kernel)⟩
def s1152 : Node := ⟨[1951,18541,24571,2096893,55350013,200548351],[],5316911983589406945345898552740186743,123,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1152 : PLift (Dead s1152) := ⟨endWheel 261858787326 [16366174207,32728305943,32732348413,113356826623,155533180927,206116487167,233252306431,261826447543] emptyKnown (by decide +kernel)⟩
def s1153 : Node := ⟨[18541,24481,24571,2096893,55350013,255721471],[],85070591828951500497815813787612257993,127,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1153 : PLift (Dead s1153) := ⟨endWheel 155533180926 [911141821,2147483647,2430205951,4860411901,113356826623] emptyKnown (by decide +kernel)⟩
def s1154 : Node := ⟨[1951,18541,24481,24571,2096893,55350013],[],649037110608066138768764757729833,110,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1154 : PLift (Dead s1154) := ⟨endWheel 4091543550 [607551487,802193407,911141821,2147483647,2430205951] emptyKnown (by decide +kernel)⟩
def s1155 : Node := ⟨[24481,2096893,27675007,95876041,303775741],[],10633823996393447694412344383263013327,124,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1155 : PLift (Dead s1155) := ⟨endWheel 226713657342 [802193407,2147483647,2430205927,38883294847,49088532991] emptyKnown (by decide +kernel)⟩
def s1156 : Node := ⟨[24571,2096893,27675007,200548351,255721471,303775741],[],5708990795744836733060364701056629139756191917,153,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1156 : PLift (Dead s1156) := ⟨endWheel 226713657342 [511442941,2147483647,2430205927,38883294847,206116487167] emptyKnown (by decide +kernel)⟩
def s1157 : Node := ⟨[191,283,18541,24571,262111,3995647,12534271,16777183],[],1393796578922866696100681031894558963887611,141,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1157 : PLift (Dead s1157) := ⟨endWheel 4860411900 [607551487,911141821,2147483647,2261536201,2430205951] emptyKnown (by decide +kernel)⟩
def s1158 : Node := ⟨[191,24481,24571,262111,3995647,4636663,9492991],[],1361129472075784683220027281082073754157,131,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1158 : PLift (Dead s1158) := ⟨endWheel 307979597310 [593492863,802193407,2147483647,195634868413,206116487167] emptyKnown (by decide +kernel)⟩
def s1159 : Node := ⟨[191,18541,524287,579583,786271,1048447,3995647,200548351],[],182687704932523292790116758616378388893283801523,158,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1159 : PLift (Dead s1159) := ⟨endWheel 2430942658566 [1186985983,1610283007,2147483647,2430205951,4860411901,8588877823,29156501221,103058112511,113357161471,137422045183,151934205823,155533180927,311065768543,410168594431,824464900087,1099374264577,1099376361463] emptyKnown (by decide +kernel)⟩
def s1160 : Node := ⟨[191,18541,24481,524287,579583,786271,1048447,3995647],[],22300745342219755927062438761650846675356013,145,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1160 : PLift (Dead s1160) := ⟨endWheel 2430205950 [607551487,802193407,1186985983,1610283007,2147483647] emptyKnown (by decide +kernel)⟩
def s1161 : Node := ⟨[191,8191,18541,579583,786271,1048573,3995647,200548351],[],2854495389897832024315898056207464275187048601,152,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1161 : PLift (Dead s1161) := ⟨endWheel 3645674439942 [1186985983,1610283007,2147477503,2147483647,2430205951,3204439087,4860411901,29156501221,103058112511,113357161471,151934205823,155533180927,206091064351,824464900087,1047307026463,1640672812291,2488530894847] emptyKnown (by decide +kernel)⟩
def s1162 : Node := ⟨[191,8191,18541,24481,579583,786271,1048573,3995647],[],348449146012119669771193981615011797932231,139,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1162 : PLift (Dead s1162) := ⟨endWheel 4860411900 [607551487,802193407,1186985983,1610283007,2147477503,2147483647,2430205951,3204439087] emptyKnown (by decide +kernel)⟩
def s1163 : Node := ⟨[191,579583,1048573,2096893,12534271,95876041,151887871],[],11417981555042753340875140095152018781869348689,154,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1163 : PLift (Dead s1163) := ⟨endWheel 1640672812290 [1186985983,2147477503,2147483647,3204439087,6408105007,25632420031,49088532991,73249295323,102680748031,113357161471,151934205823,1640474882047] emptyKnown (by decide +kernel)⟩
def s1164 : Node := ⟨[191,18541,579583,1048573,2096893,12534271,95876041],[],1393796585719788578069976189897438092569219,141,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1164 : PLift (Dead s1164) := ⟨endWheel 3204439086 [607551487,1186985983,2147477503,2147483647,2430205951] emptyKnown (by decide +kernel)⟩
def s1165 : Node := ⟨[191,24571,579583,1048573,2096893,12534271,255721471,303775741],[],1496577683213108975361585687652125807813808007330119,171,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1165 : PLift (Dead s1165) := ⟨endWheel 38883294846 [511442941,1186985983,2147477503,2147483647,2430205927,3204439087,6408105007,25632420031] emptyKnown (by decide +kernel)⟩
def s1166 : Node := ⟨[191,24571,579583,1048573,2096893,12534271,151887871,255721471],[],748288844069848097444564229641867214054444402247789,170,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1166 : PLift (Dead s1166) := ⟨endWheel 6408105006 [511442941,1186985983,2147477503,2147483647,3204439087] emptyKnown (by decide +kernel)⟩
def s1167 : Node := ⟨[191,24481,24571,1048447,1048573,3995647,4636663,9492991],[],5708990791255023878269398923024058345046663897,153,442802167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1167 : PLift (Dead s1167) := ⟨endWheel 206116487166 [593492863,802193407,2147477503,2147483647,3204439087,8588877823,137422045183,195634868413] emptyKnown (by decide +kernel)⟩
def s1168 : Node := ⟨[191,283,1951,8191,18541,24481,24571],[],2475895218770976157716622651,92,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1168 : WindowCase := ⟨s1168,442802166,[216211,249727,262111,524221,524287,579583,786271,1048447,1048573,1729687,2096893,2373247,3459373,3995647,4636663,4746493,9492991,12534271,16777183,27675007,55350013,55350271,70673023,95876041,127860223,141345481,151887871,200548351,255721471,303775741,381584383,400504843],[s1152,s1153,s1154,s1155,s1156,s1157,s1158,s1159,s1160,s1161,s1162,s1163,s1164,s1165,s1166,s1167]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1168 : PLift (header v1168=true) := ⟨by decide +kernel⟩
private def trees1168 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1168 : PLift (trees1168.Evidence v1168 0 0) := ⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x1168 : Dead s1168 := OMA.SixtyOneDivision.end_tree v1168 (addKnown x1152.down (addKnown x1153.down (addKnown x1154.down (addKnown x1155.down (addKnown x1156.down (addKnown x1157.down (addKnown x1158.down (addKnown x1159.down (addKnown x1160.down (addKnown x1161.down (addKnown x1162.down (addKnown x1163.down (addKnown x1164.down (addKnown x1165.down (addKnown x1166.down (addKnown x1167.down emptyKnown)))))))))))))))) h1168.down trees1168 pass1168.down
def s1169 : Node := ⟨[191,283,1951,6143,8191,18541,24481],[],618998995926503053878686783,90,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1169 : PLift (Dead s1169) := ⟨endWheel 524286 [131071,216211,249727,262111,524221] emptyKnown (by decide +kernel)⟩
def s1170 : Node := ⟨[191,283,1951,8191,12241,18541,49141],[],2475945969624658384449634981,92,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1170 : Dead s1170 := endComposite (by decide)
def s1171 : Node := ⟨[191,283,1951,8191,12241,18541,24571],[],1237998177075099838511873611,91,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1171 : PLift (Dead s1171) := ⟨endWheel 391710 [97927,131071,216211,249727,262111] emptyKnown (by decide +kernel)⟩
def s1172 : Node := ⟨[73,191,1951,8191,24481,49141,71881],[],4951887849549744986633599291,93,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1172 : Dead s1172 := endComposite (by decide)
def s1173 : Node := ⟨[73,127,191,283,1951,8191,24481,49141],[],2475978369814935581928439951,92,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1173 : Dead s1173 := endComposite (by decide)
def s1174 : Node := ⟨[73,191,1951,8191,24481,24571,71881],[],2475994309258801897938059221,92,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1174 : PLift (Dead s1174) := ⟨endWheel 524220 [131071,149503,223087,249727,262111] emptyKnown (by decide +kernel)⟩
def s1175 : Node := ⟨[73,127,191,283,1951,8191,24481,24571],[],1238014377499903994293231681,91,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1175 : PLift (Dead s1175) := ⟨endWheel 249726 [74167,131071,149503,216211,223087] emptyKnown (by decide +kernel)⟩
def s1176 : Node := ⟨[73,127,191,283,1951,6143,8191,24481],[],309516190671194100237813773,89,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1176 : PLift (Dead s1176) := ⟨endRun 2 (by decide +kernel)⟩
def s1177 : Node := ⟨[73,191,1951,8191,12241,49141,71881],[],2476045062143639082610264651,92,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1177 : Dead s1177 := endComposite (by decide)
def s1178 : Node := ⟨[73,127,191,283,1951,8191,12241,49141],[],1238039754295356662652098911,91,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1178 : Dead s1178 := endComposite (by decide)
def s1179 : Node := ⟨[73,127,191,283,1951,8191,12241,24571],[],619032473958429998535331441,90,74167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1179 : PLift (Dead s1179) := ⟨endWheel 223086 [74167,97927,131071,149503,216211] emptyKnown (by decide +kernel)⟩
def s1180 : Node := ⟨[73,127,191,283,1951,6143,8191,12241],[],154764416894983333238473853,88,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1180 : PLift (Dead s1180) := ⟨endWheel 74166 [18541,24481,24571,49141,71881] (addKnown x1168 (addKnown x1169.down (addKnown x1170 (addKnown x1171.down (addKnown x1172 (addKnown x1173 (addKnown x1174.down (addKnown x1175.down (addKnown x1176.down (addKnown x1177 (addKnown x1178 (addKnown x1179.down emptyKnown)))))))))))) (by decide +kernel)⟩
def s1181 : Node := ⟨[191,283,6121,16381,18541,24571,499423],[],316913135892546648407066611513,99,579583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1181 : PLift (Dead s1181) := ⟨endWheel 443453640 [783487,786271,2373247,4746493,9492991,12535807,33548287,55350271,63926143,151887871,303775741,442802167] emptyKnown (by decide +kernel)⟩
def s1182 : Node := ⟨[191,283,6121,15607,16381,18541,24571,524287],[],5192305311515479466955961575483679,113,579583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1182 : PLift (Dead s1182) := ⟨endWheel 607551102 [783487,786271,1048573,2373247,4746493,9492991,12535807,16777183,33548287,47694991,55350271,151887871,191060893,303775741,442802167,443453641,578738773] emptyKnown (by decide +kernel)⟩
def s1183 : Node := ⟨[191,283,6121,15607,16381,18541,24571],[],9903555326596843841170888417,94,579583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1183 : PLift (Dead s1183) := ⟨endWheel 191060892 [579583,783487,786271,2373247,4636663,4746493,9492991,12535807,33548287,47694991,55350271,151887871] emptyKnown (by decide +kernel)⟩
def s1184 : Node := ⟨[191,6121,16381,49141,71881,131071,149503,499423,524287],[],89203424966229730955788367803169394570718351,147,579583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1184 : Dead s1184 := endComposite (by decide)
def s1185 : Node := ⟨[73,127,191,283,6121,6143,15607,16381],[],1238061568821670839782691191,91,18541⟩
def v1185 : OMA.SixtyOneDivision.WindowCase := ⟨s1185,579582,[18541,24571,49141,71881,74167,131071,149503,216211,223087,388111,499423,524287],[s1181,s1182,s1183,s1184]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1185 : PLift (OMA.SixtyOneDivision.header v1185=true) := ⟨by decide +kernel⟩
private def trees1185 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass1185 : PLift (trees1185.Evidence v1185 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x1185 : PLift (Dead s1185) := ⟨OMA.SixtyOneDivision.end_tree v1185 (addKnown x1181.down (addKnown x1182.down (addKnown x1183.down (addKnown x1184 emptyKnown)))) h1185.down trees1185 pass1185.down⟩
def s1186 : Node := ⟨[73,127,191,283,6121,6143,8191,15607],[],619068573970960615875711101,90,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1186 : PLift (Dead s1186) := ⟨endWheel 223086 [18541,24571,49141,71881,74167,131071,149503,216211] emptyKnown (by decide +kernel)⟩
def s1187 : Node := ⟨[73,127,191,283,1951,6121,6143,16381],[],154767612018394297969887263,88,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1187 : PLift (Dead s1187) := ⟨endWheel 223086 [18541,24571,49141,71881,74167,131071,149503,216211] emptyKnown (by decide +kernel)⟩
def s1188 : Node := ⟨[73,127,191,283,1951,6121,6143,8191],[],77388530006877949738803893,87,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1188 : PLift (Dead s1188) := ⟨endWheel 131070 [18541,24571,49141,71881,74167] emptyKnown (by decide +kernel)⟩
def s1189 : Node := ⟨[283,786271,12534271,63926143,67108351,99356671,306151423],[],93536104849272460006185481789214815102885372914299,167,878683303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1189 : PLift (Dead s1189) := ⟨endWheel 824464900086 [1610283007,2147483647,8182546303,12717653887,25435307773,102680748031,103058112511,454041432703] emptyKnown (by decide +kernel)⟩
def s1190 : Node := ⟨[283,9343,786271,12534271,63926143,99356671,536866807],[],22835963130021707579468005498901558927858954963,155,878683303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1190 : PLift (Dead s1190) := ⟨endWheel 102680748030 [1610283007,2147483647,8182546303,12717653887,25435307773] emptyKnown (by decide +kernel)⟩
def s1191 : Node := ⟨[191,9343,15607,131071,524287,786271,4600447,802193407],[],1427247693620314425926802600519979794194801641,151,878683303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1191 : WindowCase := ⟨s1191,29939160055806,[1610283007,2147483647,3052479487,56235864127,68718952447,74657894911,103058112511,195358687231,206114652481,410168594431,467799375871,824464900087,1099503239167,1194526318591,1782457241023,3599095304191,3742366454767,6562659958783,6562697510911,9328377312271,9375297263707,14969465819071,26382876803071,28792762433023],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1191 : PLift (header v1191=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1191_0 : PLift (piece v1191 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1191_1 : PLift (piece v1191 1 1=true) := ⟨by decide +kernel⟩
lemma x1191 : Dead s1191 := close_halves v1191 emptyKnown h1191.down b1191_0.down b1191_1.down
def s1192 : Node := ⟨[191,9343,15607,24481,131071,524287,786271,4600447],[],43556143048080320935764128591659723453303,136,878683303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1192 : PLift (Dead s1192) := ⟨endWheel 29276925822 [1166529607,1610283007,2147483647,3052479487,6417498301] emptyKnown (by decide +kernel)⟩
def s1193 : Node := ⟨[191,9343,15607,24571,1048573,4194271,4600447,12534271],[],44601490478872088716725244969038966230403367,146,878683303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1193 : PLift (Dead s1193) := ⟨endWheel 615959145480 [1166529607,2147477503,2147483647,3052479487,3204439087,56235864127,74657894911,102680748031,137437872127,175389075691,195358687231,196341553663,206116487167,313496591623,313498161247,467799375871,597263158783] emptyKnown (by decide +kernel)⟩
def s1194 : Node := ⟨[283,1048573,6241033,12534271,33554167,47694991,306151423],[],2923003289098727917020015524841219137217043760879,162,878683303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1194 : PLift (Dead s1194) := ⟨endWheel 102680748030 [1073733343,1526239711,2147477503,2147483647,97679341567] emptyKnown (by decide +kernel)⟩
def s1195 : Node := ⟨[127,191,283,9343,15607,24481,24571],[],154744211398264885305078817,88,131071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v1195 : WindowCase := ⟨s1195,878683302,[131071,216211,388111,499423,524287,579583,776221,786271,1048573,1729687,3104887,3459373,4194271,4600447,4636663,6209773,6241033,12534271,16777183,27675007,33292033,33554167,47694991,55350013,55350271,63926143,67108351,99356287,99356671,147214303,198712831,200548351,294428671,306151423,397425151,397425661,442802167,489501703,536866807,593492863,794851327,802193407],[s1189,s1190,s1191,s1192,s1193,s1194]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h1195 : PLift (header v1195=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1195_0 : PLift (piece v1195 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b1195_1 : PLift (piece v1195 1 1=true) := ⟨by decide +kernel⟩
lemma x1195 : Dead s1195 := close_halves v1195 (addKnown x1189.down (addKnown x1190.down (addKnown x1191 (addKnown x1192.down (addKnown x1193.down (addKnown x1194.down emptyKnown)))))) h1195.down b1195_0.down b1195_1.down
def s1196 : Node := ⟨[191,9343,15607,49141,71881,97927],[],2475898405613931528982971229,92,131071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1196 : Dead s1196 := endComposite (by decide)
def s1197 : Node := ⟨[191,9343,12241,15607,49141,71881],[],309490461089588528661968107,89,131071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1197 : Dead s1197 := endComposite (by decide)
def s1198 : Node := ⟨[127,191,283,9343,15607,49141,97927],[],1237966425010368707769465769,91,131071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1198 : Dead s1198 := endComposite (by decide)
def s1199 : Node := ⟨[127,191,283,9343,12241,15607,49141],[],154747383342203103861100927,88,131071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
lemma x1199 : Dead s1199 := endComposite (by decide)
def s1200 : Node := ⟨[127,191,283,9343,15607,24571,97927],[],618995808569824983590149639,90,131071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1200 : PLift (Dead s1200) := ⟨endWheel 579582 [131071,216211,388111,499423,524287] emptyKnown (by decide +kernel)⟩
def s1201 : Node := ⟨[127,191,283,9343,12241,15607,24571],[],77375266195260016380845137,87,131071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1201 : PLift (Dead s1201) := ⟨endWheel 524286 [131071,216211,388111,391711,499423] emptyKnown (by decide +kernel)⟩
def s1202 : Node := ⟨[127,191,283,6143,9343,12241,15607],[],19344603810894236320358621,85,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1202 : PLift (Dead s1202) := ⟨endWheel 131070 [24481,24571,49141,71881,97927] (addKnown x1195 (addKnown x1196 (addKnown x1197 (addKnown x1198 (addKnown x1199 (addKnown x1200.down (addKnown x1201.down emptyKnown))))))) (by decide +kernel)⟩
def s1203 : Node := ⟨[127,191,283,1951,6143,9343,12241],[],2418230411677750692703253,82,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1203 : PLift (Dead s1203) := ⟨endWheel 131070 [24481,24571,49141,71881,97927] emptyKnown (by decide +kernel)⟩
def s1204 : Node := ⟨[73,127,191,283,6143,12241,15607],[],151145892988898560567931,78,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1204 : PLift (Dead s1204) := ⟨endWheel 149502 [18541,24481,24571,49141,71881,74167,97927,131071] emptyKnown (by decide +kernel)⟩
def s1205 : Node := ⟨[73,127,191,283,1951,6143,12241],[],18894447185323322334083,75,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1205 : PLift (Dead s1205) := ⟨endWheel 74166 [18541,24481,24571,49141,71881] emptyKnown (by decide +kernel)⟩
def s1206 : Node := ⟨[73,127,191,283,6121,6143,15607],[],75579120250391968731011,77,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1206 : PLift (Dead s1206) := ⟨endRun 3 (by decide +kernel)⟩
def s1207 : Node := ⟨[73,127,191,283,1951,6121,6143],[],9447995361601507720523,74,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x1207 : PLift (Dead s1207) := ⟨endRun 2 (by decide +kernel)⟩
end OMA.QA1531

namespace OMA.SixtyOneDivision
open Finset ElevenPartitionStart ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
open OMA.QA1531

private def thirdNode : Node := ⟨[73,127,191,283,1951,6121,6143],[],9447995361601507720523,74,6144⟩
private def thirdCandidates : List ℕ := [8191,9343,12241,15607,16381]
private def thirdForced : Finset ℕ := {8191,12241,15607,16381}
private def thirdEnds : List Node := [s369,s439,s536,s537,s1126,s1151,s1180,s1185,s1186,s1187,s1188,s1202,s1203,s1204,s1205,s1206,s1207]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem third_check : ∀ A ∈ thirdCandidates.toFinset.powerset, A ≠ thirdForced →
    chosenScan 18540 A (coveredFinish thirdEnds) thirdCandidates thirdNode = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem third_slice :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1.H3 := by
  intro a R ha pr bal no total allR
  have r : Realizes true a thirdNode R := normalized_realizes (Or.inl rfl) (by decide +kernel)
    (by decide) (by
      intro z hz
      change z ∈ ([73, 127, 191, 283, 1951, 6121, 6143] : List ℕ) at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [thirdNode]) (by decide) (by decide)
    (fun p hp => ⟨(pr p hp).1,(pr p hp).2⟩) bal (fun p hp => (no p hp).2.2) total
  apply support_slice ha r 18540 thirdCandidates thirdForced thirdEnds (by decide) (by decide)
    (by decide) (by decide) _ _ third_check
  · intro p hp low
    simpa only [thirdCandidates,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,
      Finset.mem_singleton] using allR p hp low
  · intro n hn
    simp only [thirdEnds,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact x369.down ha
    · exact x439.down ha
    · exact x536.down ha
    · exact x537.down ha
    · exact x1126.down ha
    · exact x1151.down ha
    · exact x1180.down ha
    · exact x1185.down ha
    · exact x1186.down ha
    · exact x1187.down ha
    · exact x1188.down ha
    · exact x1202.down ha
    · exact x1203.down ha
    · exact x1204.down ha
    · exact x1205.down ha
    · exact x1206.down ha
    · exact x1207.down ha

end OMA.SixtyOneDivision

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1.H3 := OMA.SixtyOneDivision.third_slice
