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
open OMA.SixtyOneDirect OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.SixtyOneWindow
def s538 : Node := ⟨[73,191,6143,15607,16381,71881,391711],[],158456326920344818872565145621,98,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x538 : PLift (Dead s538) := ⟨endWheel 19223560062 [100646911,150184063,153064063,685214791,802224127,878673343,1224512503,1836806143,2147483647,3052479487,3655073791,12882804607] emptyKnown (by decide +kernel)⟩
def s539 : Node := ⟨[73,191,6143,15607,16381,71881,524287,1566847],[],332307005347673218280265217558047179,119,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x539 : PLift (Dead s539) := ⟨endWheel 4898937726 [57110527,100646911,150184063,153064063,685214791,878673343,1224512503,1224734431,1836806143,2147483647,3052479487,3655073791] emptyKnown (by decide +kernel)⟩
def s540 : Node := ⟨[73,12241,16381,71881,524287,1572607,47694991],[],10633823973028736016886341887521966259,124,1224734431⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v540 : OMA.SixtyOneDivision.WindowCase := ⟨s540,22887837060540,[1604452351,2147483647,4898937727,6417809407,12882796543,27853874743,97679341567,222830997943,226081127533,313532612461,410664593407,616009033183,627065224921,1254128058367,1873657207423,2411484489727,2411926126591,3125738930143,4822968979453,5015593682647,6570633494527,10031206498303,11443918530271,15047106363391],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h540 : PLift (OMA.SixtyOneDivision.header v540=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b540_0 : PLift (OMA.SixtyOneDivision.piece v540 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b540_1 : PLift (OMA.SixtyOneDivision.piece v540 1 1=true) := ⟨by decide +kernel⟩
lemma x540 : Dead s540 := OMA.SixtyOneDivision.close_halves v540 emptyKnown h540.down b540_0.down b540_1.down
def s541 : Node := ⟨[73,191,12241,15607,16381,71881,524287,1572607],[],664614012248966799385057464989647813,120,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x541 : PLift (Dead s541) := ⟨endWheel 1224734430 [47694991,57110527,100278271,153064063,229600621,459201241,878673343,1224512503] (addKnown x540 emptyKnown) (by decide +kernel)⟩
def s542 : Node := ⟨[73,191,6143,12241,15607,16381,71881],[],4951772857621922610851035451,93,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x542 : PLift (Dead s542) := ⟨endWheel 33548286 [391711,499423,524287,783421,892351,1048573,1566847,1572607,6267367,9114487,16777183,25161727] (addKnown x538.down (addKnown x539.down (addKnown x541.down emptyKnown))) (by decide +kernel)⟩
def s543 : Node := ⟨[191,283,6143,12241,15607,16381,74167],[],19807099923588010282777836047,95,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x543 : PLift (Dead s543) := ⟨endWheel 63926142 [391711,499423,524287,579583,783421,1048573,1566847,1572607,4636663,6267367,16777183,25161727,27815503,33548287,47694991,55350271,56663587] emptyKnown (by decide +kernel)⟩
def s544 : Node := ⟨[73,127,6143,15607,16381,97927,216211],[],79228292439575046200041450879,97,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v544 : OMA.SixtyOneDivision.WindowCase := ⟨s544,505068456,[1572607,1729687,3120643,3459373,9114487,25161727,27675007,33548287,36457951,38273023,49930303,50138623,55350013,57189367,66572383,100646911,126267223,153064063,227807011,229600621,291663583,303792127,455614021,459201241],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h544 : PLift (OMA.SixtyOneDivision.header v544=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b544_0 : PLift (OMA.SixtyOneDivision.piece v544 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b544_1 : PLift (OMA.SixtyOneDivision.piece v544 1 1=true) := ⟨by decide +kernel⟩
lemma x544 : Dead s544 := OMA.SixtyOneDivision.close_halves v544 emptyKnown h544.down b544_0.down b544_1.down
def s545 : Node := ⟨[127,283,6143,15607,16381,97927,223087],[],316913214935796568575921627553,99,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v545 : OMA.SixtyOneDivision.WindowCase := ⟨s545,4709996166,[579583,1572607,3120643,4600447,4636663,25161727,27815503,33548287,49930303,50138623,66572383,100646911,114220543,126267241,147214303,222524023,294428671,593492863,792643321,913764343,1010137927,1121862373,1177499041,1177714687,1186985983,1312175911,2020275853,2147483647,2261391871,2354998081,2603853001,4261412863],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h545 : PLift (OMA.SixtyOneDivision.header v545=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b545_0 : PLift (OMA.SixtyOneDivision.piece v545 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b545_1 : PLift (OMA.SixtyOneDivision.piece v545 1 1=true) := ⟨by decide +kernel⟩
lemma x545 : Dead s545 := OMA.SixtyOneDivision.close_halves v545 emptyKnown h545.down b545_0.down b545_1.down
def s546 : Node := ⟨[73,6143,15607,524287,33548287,50138623,198712831,1186985983],[],374144419176778181887059016381586843389998985196911,169,4898049901⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x546 : PLift (Dead s546) := ⟨endWheel 346599907032 [29280955831,29388898303,37332942847,151934205823,173299953517] emptyKnown (by decide +kernel)⟩
def s547 : Node := ⟨[73,6143,15607,524287,579583,33548287,50138623,198712831,2147483647],[],392318858630538495922004679300625621103558200711057500817,189,4898049901⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x547 : PLift (Dead s547) := ⟨endWheel 29388898302 [4898049901,4898937727,9796099801,21662494207,29280955831] emptyKnown (by decide +kernel)⟩
def s548 : Node := ⟨[73,6143,15607,524287,579583,33548287,50138623,198712831],[],182687704830070119701360724401653905168740128111,158,4898049901⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x548 : PLift (Dead s548) := ⟨endRun 2 (by decide +kernel)⟩
def s549 : Node := ⟨[16381,97927,579583,1572607,99356287,1166654431,2147483647],[],93536104792575523226304830286837673828910905127861,167,4898049901⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x549 : PLift (Dead s549) := ⟨endRun 2 (by decide +kernel)⟩
def s550 : Node := ⟨[16381,97927,1572607,99356287,1186985983,4666617727],[],356811923284382988451519439579047207919192171,149,4898049901⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x550 : PLift (Dead s550) := ⟨endRun 3 (by decide +kernel)⟩
def s551 : Node := ⟨[73,283,6143,15607,16381,97927,388111],[],316913818962480502837601857591,99,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v551 : OMA.SixtyOneDivision.WindowCase := ⟨s551,4898049900,[499423,524287,579583,776221,1048573,1572607,3104887,4636663,6209773,9114487,10577407,16777183,21154813,25161727,27815503,33548287,36457951,38273023,50138623,57189367,63926143,99356287,100646911,153064063,169238527,198712831,222524023,226656823,229600621,291663583,338477053,397425151,397425661,459201241,593492863,612366631,676830157,794851327,878683303,1166654431,1186985983,1224512503,1224734431,1312175911,1813254007,1830059743,1836806143,2147477503,2147483647,2261391871,2707320631,2707816063,3179401207,4666617343,4666617727],[s546,s547,s548,s549,s550]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h551 : PLift (OMA.SixtyOneDivision.header v551=true) := ⟨by decide +kernel⟩
private def trees551 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass551 : PLift (trees551.Evidence v551 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x551 : Dead s551 := OMA.SixtyOneDivision.end_tree v551 (addKnown x546.down (addKnown x547.down (addKnown x548.down (addKnown x549.down (addKnown x550.down emptyKnown))))) h551.down trees551 pass551.down
def s552 : Node := ⟨[73,191,16381,97927,499423,3120643,4636663,16777183],[],696898311307275715556785759196682681039697,140,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x552 : PLift (Dead s552) := ⟨endWheel 4898049900 [33548287,38273023,50138623,57110527,57189367,63926143,153064063,593492863,1224512503,1830059743,2147483647,3655073791] emptyKnown (by decide +kernel)⟩
def s553 : Node := ⟨[73,191,16381,97927,499423,524287,3120643,4636663],[],21778073526429178431332634050182987978033,135,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v553 : OMA.SixtyOneDivision.WindowCase := ⟨s553,313475201022,[33548287,38273023,50138623,57110527,57189367,63926143,153064063,593492863,1224512503,1224734431,1830059743,2147483647,3655073791,4898049901,4898937727,6104946751,7289822047,8182546303,9333216877,9796099801,19592200063,29280955831,29280955903,33398590327,38305907971,43632442627,78368798407,86649957997,149331470047,173299915993,205367803903,267188722477],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h553 : PLift (OMA.SixtyOneDivision.header v553=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b553_0 : PLift (OMA.SixtyOneDivision.piece v553 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b553_1 : PLift (OMA.SixtyOneDivision.piece v553 1 1=true) := ⟨by decide +kernel⟩
lemma x553 : Dead s553 := OMA.SixtyOneDivision.close_halves v553 emptyKnown h553.down b553_0.down b553_1.down
def s554 : Node := ⟨[6143,16381,97927,499423,892351,1048573,4600447],[],5444518217262321857588133697149305284831,133,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x554 : PLift (Dead s554) := ⟨endWheel 205367803902 [25161727,33548287,50138623,63926143,100646911,114220927,147214303,2147477503,2147483647,8182546303,12882804607,58481114623] emptyKnown (by decide +kernel)⟩
def s555 : Node := ⟨[127,283,6143,16381,97927,499423,892351,1048573],[],42535307818267466157870118536142940293,126,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x555 : PLift (Dead s555) := ⟨endWheel 63926142 [25161727,27815503,33548287,49930303,50138623] emptyKnown (by decide +kernel)⟩
def s556 : Node := ⟨[15607,16381,97927,892351,1048573,3120643,4636663],[],87112287833408227778468774116831882168691,137,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x556 : PLift (Dead s556) := ⟨endWheel 58481114622 [50138623,114220927,593492863,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s557 : Node := ⟨[73,127,191,283,6143,15607,16381,97927],[],19807164719816984206404117017,95,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x557 : PLift (Dead s557) := ⟨endWheel 21154812 [499423,524287,579583,892351,1048573,1572607,3120643,4600447,4636663,9114487,10577407,16777183] (addKnown x552.down (addKnown x553 (addKnown x554.down (addKnown x555.down (addKnown x556.down emptyKnown))))) (by decide +kernel)⟩
def s558 : Node := ⟨[127,191,283,6143,12241,16381,131071,149503,499423],[],21267651252114586531206795340135315199,125,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x558 : PLift (Dead s558) := ⟨endWheel 442802166 [25161727,27815503,33292033,33548287,49930303,55350271,63926143,66572383,67108351,99356671,100278271,100646911,150184063,151895047,222524023,294428671,338474791] emptyKnown (by decide +kernel)⟩
def s559 : Node := ⟨[127,191,283,6143,12241,15607,16381,149503,524287,4194271],[],11150372740011350146176720813430249094974217,144,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v559 : OMA.SixtyOneDivision.WindowCase := ⟨s559,21251045046,[99356671,100278271,100646911,150184063,151895047,294428671,338474791,1121862373,1177499041,1177714687,1604452351,2147483647,2261391871,2354998081,2656380631,3052479487,3541768771,4261412863,4709996167,4710858751,6357662671,6417809407,9421717471,10625522527,10831193311,12717653887,12882804607,14694350863,17042530303,18843434941,19003515967,19223560063],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h559 : PLift (OMA.SixtyOneDivision.header v559=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b559_0 : PLift (OMA.SixtyOneDivision.piece v559 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b559_1 : PLift (OMA.SixtyOneDivision.piece v559 1 1=true) := ⟨by decide +kernel⟩
lemma x559 : Dead s559 := OMA.SixtyOneDivision.close_halves v559 emptyKnown h559.down b559_0.down b559_1.down
def s560 : Node := ⟨[191,6143,12241,15607,131071,149503,524287,4600447,33548287],[],91343852686228064894947157190793196757420982553,157,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x560 : PLift (Dead s560) := ⟨endWheel 6417760440 [1604452351,2147483647,3052479487,3208880221,3220676611] emptyKnown (by decide +kernel)⟩
def s561 : Node := ⟨[6143,12241,16381,131071,149503,524287,4600447,47694991],[],713623855420461321195771487735859046100550077,150,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x561 : PLift (Dead s561) := ⟨endWheel 12882804606 [100278271,100646911,147214303,1526239711,1604452351,2147483647,3208880221,3220676611,4294148101,6417760441,6417809407,6441353221] emptyKnown (by decide +kernel)⟩
def s562 : Node := ⟨[191,6143,12241,15607,16381,131071,149503,524287,4600447],[],44601491898918771353187999790939649350302539,146,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v562 : OMA.SixtyOneDivision.WindowCase := ⟨s562,458962496526,[67108351,100278271,100646911,147214303,150184063,536866807,1604452351,2147483647,3052479487,3208880221,3220676611,4294148101,6417760441,6417809407,6441353221,12882804607,14694350863,19223560063,29240394751,51342474751,51530825767,56235864127,68718952447,76612599043,97815186943,137412739231,195358687231,205368334111,274825478461,410168594431,410664593407,412249747423],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h562 : PLift (OMA.SixtyOneDivision.header v562=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b562_0 : PLift (OMA.SixtyOneDivision.piece v562 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b562_1 : PLift (OMA.SixtyOneDivision.piece v562 1 1=true) := ⟨by decide +kernel⟩
lemma x562 : Dead s562 := OMA.SixtyOneDivision.close_halves v562 emptyKnown h562.down b562_0.down b562_1.down
def s563 : Node := ⟨[127,191,283,6143,12241,15607,16381,131071,149503,524287],[],348449231202759114756659494280917036387817,139,4194271⟩
def v563 : OMA.SixtyOneDivision.WindowCase := ⟨s563,67108350,[4194271,4600447,16777183,25161727,27815503,33292033,33548287,33554167,47694991,49930303,55350271,66572383],[s559,s560,s561,s562]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h563 : PLift (OMA.SixtyOneDivision.header v563=true) := ⟨by decide +kernel⟩
private def trees563 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass563 : PLift (trees563.Evidence v563 0 0) := ⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x563 : PLift (Dead s563) := ⟨OMA.SixtyOneDivision.end_tree v563 (addKnown x559 (addKnown x560.down (addKnown x561.down (addKnown x562 emptyKnown)))) h563.down trees563 pass563.down⟩
def s564 : Node := ⟨[191,6143,15607,16381,131071,149503,579583,3109213],[],2722259238604695282824738183419367840369,132,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x564 : PLift (Dead s564) := ⟨endWheel 1526239710 [25161727,33548287,47694991,67108351,100646911,150184063,536866807,1186985983] emptyKnown (by decide +kernel)⟩
def s565 : Node := ⟨[191,12241,15607,16381,131071,149503,579583,3120643],[],5444518483623125447087671558329664052833,133,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x565 : PLift (Dead s565) := ⟨endWheel 1186985982 [33548287,47694991,67108351,100278271,536866807] emptyKnown (by decide +kernel)⟩
def s566 : Node := ⟨[127,191,6143,12241,15607,16381,131071,149503,579583],[],1361130057075385160021625328696050473291,131,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x566 : PLift (Dead s566) := ⟨endWheel 66572382 [4194271,4636663,25161727,33292033,33548287,33554167,47694991,49930303] emptyKnown (by decide +kernel)⟩
def s567 : Node := ⟨[127,191,283,15607,16381,131071,149503,1566847,1572607],[],21778090740919070532981333114660999337753,135,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x567 : PLift (Dead s567) := ⟨endWheel 47694990 [4194271,4600447,33292033,33548287,33554167] emptyKnown (by decide +kernel)⟩
def s568 : Node := ⟨[127,191,283,6143,15607,16381,131071,149503,1566847],[],85070721052027525175777755868670633497,127,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x568 : PLift (Dead s568) := ⟨endRun 3 (by decide +kernel)⟩
def s569 : Node := ⟨[127,191,283,12241,15607,16381,131071,149503,1572607],[],170141442501782460185470884302401761559,128,4194271⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x569 : PLift (Dead s569) := ⟨endRun 3 (by decide +kernel)⟩
def s570 : Node := ⟨[127,191,283,6143,12241,15607,16381,131071,149503],[],664615432392485632404884146051527191,120,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x570 : PLift (Dead s570) := ⟨endWheel 4194270 [499423,524287,579583,1048573,1566847,1572607,3109213,3120643] (addKnown x558.down (addKnown x563.down (addKnown x564.down (addKnown x565.down (addKnown x566.down (addKnown x567.down (addKnown x568.down (addKnown x569.down emptyKnown)))))))) (by decide +kernel)⟩
def s571 : Node := ⟨[127,16381,216211,783421,100646911,291663583,1073733343,2147483647],[],6129982163758190817886777991758176794031743145932271317,183,17042530303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x571 : PLift (Dead s571) := ⟨endRun 2 (by decide +kernel)⟩
def s572 : Node := ⟨[73,15607,783421,25161727,33548287,33554167,55350013,2147483647,4261412863],[],3291009114883624681070562737183605198676701794904205496636611873,212,17042530303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x572 : PLift (Dead s572) := ⟨endWheel 597327085566 [37332942847,113356826623,117124573183,313532612461,410738229247] emptyKnown (by decide +kernel)⟩
def s573 : Node := ⟨[127,15607,783421,25161727,33554167,55350013,2147483647,9796099801],[],392318858462340000175189066388953171593728056002173548367,189,17042530303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x573 : PLift (Dead s573) := ⟨endWheel 26287246671870 [899769811327,1727695305781,2488209349453,8727304620031,19905674795623] emptyKnown (by decide +kernel)⟩
def s574 : Node := ⟨[73,127,6143,15607,16381,131071,216211,783421],[],83076782364775279791384756981086107,117,1566847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v574 : OMA.SixtyOneDivision.WindowCase := ⟨s574,17042530302,[3120643,4194271,6267367,9114487,25161727,27675007,33292033,33548287,33554167,36457951,38273023,49930303,55350013,66572383,67108351,100646911,126267223,153064063,200555743,227807011,291663583,303792127,455614021,536866807,792643321,911228047,1010137783,1073733343,1166654431,1224512503,1604445943,1836806143,2020275583,2147483647,3220676611,4008984361,4261412863,4294148101,4666617343,4666617727,4898049901,4898908381,6441353221,7289822047,7289824351,7320285823,8522758417,8522760703,9260319553,9333235447,9333235453,9796099801,12682296961,12882804607,16162204087],[s571,s572,s573]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h574 : PLift (OMA.SixtyOneDivision.header v574=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b574_0 : PLift (OMA.SixtyOneDivision.piece v574 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b574_1 : PLift (OMA.SixtyOneDivision.piece v574 1 1=true) := ⟨by decide +kernel⟩
lemma x574 : Dead s574 := OMA.SixtyOneDivision.close_halves v574 (addKnown x571.down (addKnown x572.down (addKnown x573.down emptyKnown))) h574.down b574_0.down b574_1.down
def s575 : Node := ⟨[73,127,6143,15607,16381,131071,216211,391711],[],41538444204187135170442347782122537,116,1566847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v575 : OMA.SixtyOneDivision.WindowCase := ⟨s575,455614020,[1572607,1729687,3120643,3459373,4194271,9114487,25161727,27675007,33292033,33548287,33554167,36457951,38273023,49930303,55350013,66572383,67108351,100646911,126267223,153064063,227807011,229600621,291663583,303792127],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h575 : PLift (OMA.SixtyOneDivision.header v575=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b575_0 : PLift (OMA.SixtyOneDivision.piece v575 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b575_1 : PLift (OMA.SixtyOneDivision.piece v575 1 1=true) := ⟨by decide +kernel⟩
lemma x575 : Dead s575 := OMA.SixtyOneDivision.close_halves v575 emptyKnown h575.down b575_0.down b575_1.down
def s576 : Node := ⟨[16381,216211,499423,4194271,16777183,100278271,227807011],[],730750818704122844726800753184232350757754243733,160,51342474751⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x576 : PLift (Dead s576) := ⟨endRun 3 (by decide +kernel)⟩
def s577 : Node := ⟨[16381,524287,4194271,25161727,63926143,100278271,126267223,2147483647,4261412863],[],1725436586769026617819138652695434320709673004876842108158260205913637,231,51342474751⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x577 : PLift (Dead s577) := ⟨endRun 3 (by decide +kernel)⟩
def s578 : Node := ⟨[524287,4194271,33548287,63926143,100278271,100646911,126267223,2147483647,4261412863],[],14134776518803296937822739250851662894855159521976508287354358857425511607,244,51342474751⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x578 : PLift (Dead s578) := ⟨endRun 3 (by decide +kernel)⟩
def s579 : Node := ⟨[524287,33554167,100278271,126267223,2147483647,8182546303,12882804607,17042530303],[],220855883102188408226482982048772719484254738545174051192278845933314289,238,51342474751⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x579 : PLift (Dead s579) := ⟨endWheel 26287347072486 [51342474751,412249747423,1642959192031,3285918384061,4137524363263] emptyKnown (by decide +kernel)⟩
def s580 : Node := ⟨[216211,524287,100278271,100646911,1073733343,1224512503,4261412863,8182546303],[],13479973333952189578203615516630647007642796254316501507106230643189,224,51342474751⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x580 : PLift (Dead s580) := ⟨endRun 2 (by decide +kernel)⟩
def s581 : Node := ⟨[73,127,6143,12241,16381,131071,216211,499423,524287],[],21778078287282593798039110132225367638321,135,1566847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v581 : OMA.SixtyOneDivision.WindowCase := ⟨s581,51342474750,[4194271,16777183,25161727,27675007,33292033,33548287,33554167,38273023,49930303,55350013,63926143,66572383,67108351,100278271,100646911,126267223,153064063,226972621,227807011,303792127,455614021,536866807,911228047,1010137783,1073733343,1224512503,1224734431,1604452351,1836806143,2020275583,2147483647,3208880221,3220676611,4008984361,4261412863,4294148101,4898049901,4898908381,4898937727,6417760441,6417809407,6441353221,7289824351,8182546303,8522758417,8522760703,9333216877,9796099801,12682296961,12882804607,16162204087,17042530303,19592200063,29159296951,29388898303],[s576,s577,s578,s579,s580]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h581 : PLift (OMA.SixtyOneDivision.header v581=true) := ⟨by decide +kernel⟩
private def trees581 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass581 : PLift (trees581.Evidence v581 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩
lemma x581 : Dead s581 := OMA.SixtyOneDivision.end_tree v581 (addKnown x576.down (addKnown x577.down (addKnown x578.down (addKnown x579.down (addKnown x580.down emptyKnown))))) h581.down trees581 pass581.down
def s582 : Node := ⟨[73,127,6143,12241,16381,131071,216211,499423],[],41538467074870431267681842449317583,116,1566847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v582 : OMA.SixtyOneDivision.WindowCase := ⟨s582,4261412862,[1566847,1572607,1729687,3109213,3120643,3459373,4194271,25161727,27675007,33292033,33548287,33554167,38273023,49930303,55350013,63926143,66572383,67108351,100278271,100646911,126267223,153064063,226972621,227807011,229600621,303792127,455614021,459201241,505068457,536866807,792643321,911228047,1010137783,1073733343,1224512503,1604452351,1836806143,2020275583,2147483647,3208880221,3220676611,4008984361],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h582 : PLift (OMA.SixtyOneDivision.header v582=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b582_0 : PLift (OMA.SixtyOneDivision.piece v582 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b582_1 : PLift (OMA.SixtyOneDivision.piece v582 1 1=true) := ⟨by decide +kernel⟩
lemma x582 : Dead s582 := OMA.SixtyOneDivision.close_halves v582 emptyKnown h582.down b582_0.down b582_1.down
def s583 : Node := ⟨[73,15607,1566847,1572607,55350013,66572383,536866807,2147477503,2147483647],[],6582018229576390647369124801375972312861732894215309421495916459,213,6417809407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x583 : PLift (Dead s583) := ⟨endWheel 627065224920 [37332942847,113356826623,234249893887,313532612461,597327085567] emptyKnown (by decide +kernel)⟩
def s584 : Node := ⟨[1566847,1729687,33548287,291663583,2147477503,2147483647,3220676611,4261412863],[],431359146795397883053969968543520251585223102427351955574692871763429,229,6417809407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x584 : PLift (Dead s584) := ⟨endWheel 3297972849150 [6441353221,14169595903,37332938623,51530825767,1648986424831] emptyKnown (by decide +kernel)⟩
def s585 : Node := ⟨[127,1566847,1729687,33548287,291663583,2147477503,2147483647,3220676611],[],12855504360694358552663472824606028310879328663694817959248741,204,6417809407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x585 : PLift (Dead s585) := ⟨endWheel 101882659326 [6441353221,14169595903,25470664831,37332938623,51530825767] emptyKnown (by decide +kernel)⟩
def s586 : Node := ⟨[16381,1048573,1566847,1729687,9114487,49930303,67108351],[],365375409356167362941552712091229865201384101639,159,6417809407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x586 : PLift (Dead s586) := ⟨endRun 2 (by decide +kernel)⟩
def s587 : Node := ⟨[16381,1048573,1566847,3120643,4194271,9114487,55350013],[],45671926169549443558934456514569690262345197561,156,6417809407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x587 : PLift (Dead s587) := ⟨endWheel 29019347615742 [51333041413,113356826623,137437872127,8796067856383,13141258601983] emptyKnown (by decide +kernel)⟩
def s588 : Node := ⟨[16381,1572607,3109213,4194271,55350013,2147477503,2147483647,4666617343],[],102844034840677579371549333335344551454683300482842975224575003,207,6417809407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x588 : PLift (Dead s588) := ⟨endWheel 26383967320062 [12882796543,37332938743,113356826623,137437872127,9557232318463] emptyKnown (by decide +kernel)⟩
def s589 : Node := ⟨[73,127,6143,12241,15607,16381,131071,216211,1048573],[],1361131320280370037641782595028197577931,131,1566847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v589 : OMA.SixtyOneDivision.WindowCase := ⟨s589,6417809406,[1566847,1572607,1729687,3109213,3120643,3459373,4194271,9114487,25161727,27675007,33292033,33548287,33554167,36457951,38273023,49930303,55350013,66572383,67108351,100278271,100646911,126267223,153064063,226972621,227807011,229600621,291663583,303792127,455614021,459201241,505068457,536866807,612366631,792643321,911228047,1010137783,1073733343,1166654431,1224512503,1604452351,1836806143,2020275583,2147477503,2147483647,3208880221,3220676611,4008984361,4261412863,4294148101,4666617343,4666617727,4898049901,4898908381,6391074847,6417760441],[s583,s584,s585,s586,s587,s588]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h589 : PLift (OMA.SixtyOneDivision.header v589=true) := ⟨by decide +kernel⟩
private def trees589 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass589 : PLift (trees589.Evidence v589 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩
lemma x589 : Dead s589 := OMA.SixtyOneDivision.end_tree v589 (addKnown x583.down (addKnown x584.down (addKnown x585.down (addKnown x586.down (addKnown x587.down (addKnown x588.down emptyKnown)))))) h589.down trees589 pass589.down
def s590 : Node := ⟨[127,16381,131071,1566847,1572607,3459373,16777183,291663583],[],2923003276650362366968924349219608078089623888057,162,536866807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x590 : PLift (Dead s590) := ⟨endWheel 137412739230 [2147483647,4261412863,4294148101,6391074847,8522760703,12882796543,17042530303,25470664831,37332938623,51333041413,68718952447,101882659327] emptyKnown (by decide +kernel)⟩
def s591 : Node := ⟨[73,127,6143,12241,15607,16381,131071,216211,524287],[],680566309180032640479105671612323246489,130,1566847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v591 : OMA.SixtyOneDivision.WindowCase := ⟨s591,536866806,[1566847,1572607,1729687,3109213,3120643,3459373,4194271,9114487,16777183,25161727,27675007,33292033,33548287,33554167,36457951,38273023,49930303,55350013,66572383,67108351,100278271,100646911,126267223,153064063,226972621,227807011,229600621,291663583,303792127,455614021,459201241,505068457],[s590]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h591 : PLift (OMA.SixtyOneDivision.header v591=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b591_0 : PLift (OMA.SixtyOneDivision.piece v591 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b591_1 : PLift (OMA.SixtyOneDivision.piece v591 1 1=true) := ⟨by decide +kernel⟩
lemma x591 : Dead s591 := OMA.SixtyOneDivision.close_halves v591 (addKnown x590.down emptyKnown) h591.down b591_0.down b591_1.down
def s592 : Node := ⟨[73,127,6143,12241,15607,16381,131071,216211],[],1298079695243316428748196448915047,111,1566847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x592 : PLift (Dead s592) := ⟨endWheel 3459372 [1566847,1572607,1729687,3109213,3120643] emptyKnown (by decide +kernel)⟩
def s593 : Node := ⟨[73,127,6143,12241,15607,16381,131071,216211],[],1298079695243316428748196448915047,111,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x593 : PLift (Dead s593) := ⟨endWheel 1566846 [391711,499423,524287,783421,1048573] (addKnown x574 (addKnown x575 (addKnown x581 (addKnown x582 (addKnown x589 (addKnown x591 (addKnown x592.down emptyKnown))))))) (by decide +kernel)⟩
def s594 : Node := ⟨[127,15607,223087,391711,579583,25161727,33548287,536866807],[],11692013099385474940204738942978391115672445926209,164,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x594 : PLift (Dead s594) := ⟨endWheel 1565038995702 [29240459263,51342344191,58024036351,195629874463,407529857023] emptyKnown (by decide +kernel)⟩
def s595 : Node := ⟨[15607,783421,4600447,33548287,33554167,100646911,913764343],[],1496577676801340004133302639251648209804517064212021,171,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x595 : PLift (Dead s595) := ⟨endRun 2 (by decide +kernel)⟩
def s596 : Node := ⟨[127,12241,16381,131071,223087,499423,1572607,1186985983],[],178405961630939505780408556484584249465705469,148,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v596 : OMA.SixtyOneDivision.WindowCase := ⟨s596,4328802696960,[4261412863,4294148101,6391074847,6417809407,8522760703,12882796543,17042530303,29240459263,58024036351,68718952447,87385854943,137412739231,151934205823,274825478461,410664593407,616009033183,693625223617,699086839543,782519928703,814912552543,1099503239167,1552812983521,1630123589377,3713538326527],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h596 : PLift (OMA.SixtyOneDivision.header v596=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b596_0 : PLift (OMA.SixtyOneDivision.piece v596 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b596_1 : PLift (OMA.SixtyOneDivision.piece v596 1 1=true) := ⟨by decide +kernel⟩
lemma x596 : Dead s596 := OMA.SixtyOneDivision.close_halves v596 emptyKnown h596.down b596_0.down b596_1.down
def s597 : Node := ⟨[127,16381,131071,223087,499423,579583,1572607,1604452351],[],11417981546882999077467100967577556515222202259,154,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x597 : PLift (Dead s597) := ⟨endWheel 68718952446 [4261412863,4294148101,6391074847,8522760703,12882796543,17042530303,29240459263,58024036351] emptyKnown (by decide +kernel)⟩
def s598 : Node := ⟨[127,16381,223087,499423,579583,1572607,2147483647,3208880221],[],374144419270632330199432036060976359148346768408473,169,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x598 : PLift (Dead s598) := ⟨endWheel 821473336446 [4261412863,6391074847,6417760441,12882796543,17042530303,29240459263,58024036351,205368334111] emptyKnown (by decide +kernel)⟩
def s599 : Node := ⟨[127,12241,16381,131071,223087,499423,579583,1572607,2147483647],[],187072209693614448847128029985332666127069301591043,168,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x599 : PLift (Dead s599) := ⟨endWheel 58024036350 [4261412863,4294148101,6391074847,6417809407,8522760703,12882796543,17042530303,29240459263] emptyKnown (by decide +kernel)⟩
def s600 : Node := ⟨[127,16381,223087,499423,579583,1572607,3208880221],[],174224571997698816562598036892513928953959,138,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x600 : PLift (Dead s600) := ⟨endWheel 29240459262 [4261412863,6391074847,6417760441,12882796543,17042530303] emptyKnown (by decide +kernel)⟩
def s601 : Node := ⟨[127,12241,16381,131071,223087,499423,579583,1572607],[],87112286025996662151592174608691055670269,137,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x601 : PLift (Dead s601) := ⟨endWheel 12882796542 [4261412863,4294148101,6391074847,6417809407,8522760703] emptyKnown (by decide +kernel)⟩
def s602 : Node := ⟨[6143,223087,579583,3109213,33548287,63926143,1073733343,2147483647],[],3138550868549551347572430998072523863382827644359349322803,192,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x602 : PLift (Dead s602) := ⟨endWheel 35184094183422 [8182546303,29240459263,87707100223,824348508163,16550071388287] emptyKnown (by decide +kernel)⟩
def s603 : Node := ⟨[12241,223087,3120643,33548287,63926143,1073733343,1186985983,2147483647],[],12855504361892588072487290108868810036400248152690581191623171,204,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x603 : PLift (Dead s603) := ⟨endWheel 305598327702 [6417809407,8182546303,29240459263,87385854943,151934205823] emptyKnown (by decide +kernel)⟩
def s604 : Node := ⟨[127,15607,16381,579583,1566847,16777183,67108351,100646911,114220543,2147483647],[],210624583345528690774126229078685621516943748361236012441138149499,218,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x604 : PLift (Dead s604) := ⟨endWheel 59416612704222 [25470664831,29012017921,51333041413,101882659327,1856769147007,2094720068113,2199006445567,3260245098367,3713538294013,9647822077951,13141258601983,14968373719063,19295644155901,19444017403903,19447540109377,29059772313631,52758305570911] emptyKnown (by decide +kernel)⟩
def s605 : Node := ⟨[127,15607,16381,579583,1566847,16777183,67108351,100646911,114220543],[],98079714665007034986807622045973894914108162408389232517,187,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x605 : PLift (Dead s605) := ⟨endWheel 51333041412 [4261412863,12882804607,17042530303,25470664831,29012017921] emptyKnown (by decide +kernel)⟩
def s606 : Node := ⟨[127,15607,524287,579583,1566847,25161727,33548287,67108351,114220543,2147483647],[],3369993333494101576575249812321525408252472499219663414272288485129,222,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x606 : PLift (Dead s606) := ⟨endRun 2 (by decide +kernel)⟩
def s607 : Node := ⟨[127,15607,524287,579583,1566847,25161727,33548287,67108351,114220543],[],1569275434624113613366784260463113742282421440585555906807,191,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x607 : PLift (Dead s607) := ⟨endRun 2 (by decide +kernel)⟩
def s608 : Node := ⟨[127,15607,16381,1572607,16777183,100278271,114220543,536866807,1186985983],[],1606938044422229424880210435575915489771432103614279433520429,201,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x608 : PLift (Dead s608) := ⟨endWheel 1642959192030 [12882796543,17042530303,29012017921,51342474751,151934205823] emptyKnown (by decide +kernel)⟩
def s609 : Node := ⟨[127,15607,16381,579583,1572607,16777183,100278271,114220543,536866807,2147483647],[],1684996667503004950572058415815660223618147641591945843541979454163,221,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x609 : PLift (Dead s609) := ⟨endWheel 51342474750 [4261412863,6391074847,12882796543,17042530303,29012017921] emptyKnown (by decide +kernel)⟩
def s610 : Node := ⟨[127,15607,16381,579583,1572607,16777183,100278271,114220543,536866807],[],784637717664075395202326500331045465520207354385477117229,190,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x610 : PLift (Dead s610) := ⟨endWheel 51342474750 [4261412863,6391074847,12882796543,17042530303,29012017921] emptyKnown (by decide +kernel)⟩
def s611 : Node := ⟨[127,15607,16381,1572607,16777183,67108351,100278271,913764343,1186985983,2147483647],[],3450873174790152466139172873983210887860056806899039436808599806581459,232,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x611 : PLift (Dead s611) := ⟨endWheel 151934205822 [4261412863,6391074847,12882796543,17042530303,51342474751] emptyKnown (by decide +kernel)⟩
def s612 : Node := ⟨[127,15607,16381,1572607,16777183,67108351,100278271,913764343,1186985983],[],1606938045656816340887914046119491073293400872588362688849197,201,4261412863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x612 : PLift (Dead s612) := ⟨endWheel 151934205822 [4261412863,6391074847,12882796543,17042530303,51342474751] emptyKnown (by decide +kernel)⟩
def s613 : Node := ⟨[127,283,6143,12241,15607,16381,131071,223087],[],5192319521163277792226564768025529,113,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v613 : OMA.SixtyOneDivision.WindowCase := ⟨s613,4261412862,[391711,499423,524287,579583,783421,1048573,1566847,1572607,3109213,3120643,4194271,4600447,4636663,6267367,16777183,25161727,27815503,33292033,33548287,33554167,49930303,63926143,66572383,67108351,100278271,100646911,114220543,126267241,147214303,200555743,222524023,294428671,536866807,593492863,792643321,802224127,913764343,1010137927,1073733343,1121862373,1177499041,1177714687,1186985983,1312175911,1604445943,1604452351,1759814557,2020275853,2147477503,2147483647,2261391871,2354998081,2603853001,3208880221,3220676611],[s594,s595,s596,s597,s598,s599,s600,s601,s602,s603,s604,s605,s606,s607,s608,s609,s610,s611,s612]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h613 : PLift (OMA.SixtyOneDivision.header v613=true) := ⟨by decide +kernel⟩
private def trees613 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf))) (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))) (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass613 : PLift (trees613.Evidence v613 0 0) := ⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩
lemma x613 : Dead s613 := OMA.SixtyOneDivision.end_tree v613 (addKnown x594.down (addKnown x595.down (addKnown x596 (addKnown x597.down (addKnown x598.down (addKnown x599.down (addKnown x600.down (addKnown x601.down (addKnown x602.down (addKnown x603.down (addKnown x604.down (addKnown x605.down (addKnown x606.down (addKnown x607.down (addKnown x608.down (addKnown x609.down (addKnown x610.down (addKnown x611.down (addKnown x612.down emptyKnown))))))))))))))))))) h613.down trees613 pass613.down
def s614 : Node := ⟨[6143,16381,776221,1073733343,2707816063,8182546303,51342344191],[],24519928653874945564295290460048039190541001312189482807,185,117124722541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x614 : PLift (Dead s614) := ⟨endWheel 105516612190206 [1642955014111,1648697065471,3285910028221,4882765417471,26379153047551,35184094183423,52758306095071,104182619045887] emptyKnown (by decide +kernel)⟩
def s615 : Node := ⟨[73,283,6143,16381,131071,391711,499423,776221],[],10633828508208665258783955281639956267,124,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v615 : OMA.SixtyOneDivision.WindowCase := ⟨s615,117124722540,[4194271,10577407,21154813,25161727,27815503,33548287,33554167,38273023,63926143,67108351,99356287,100646911,153064063,169238527,222524023,338477053,397425151,536866807,676830157,802224127,1073733343,1224512503,1836806143,2147483647,2707320631,2707816063,3179401207,3220676611,4294148101,4898049901,4898908381,6441353221,8182546303,9333216877,9796099801,12354410791,12717604831,12882804607,19592200063,21662366311,21662531017,24708824941,29388898303,43317130111,43325063167,51342344191,51530825767,58024071607,58562361343,58777796023,68718952447,76293209647,78368798407,95788997791,116048144383],[s614]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h615 : PLift (OMA.SixtyOneDivision.header v615=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b615_0 : PLift (OMA.SixtyOneDivision.piece v615 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b615_1 : PLift (OMA.SixtyOneDivision.piece v615 1 1=true) := ⟨by decide +kernel⟩
lemma x615 : Dead s615 := OMA.SixtyOneDivision.close_halves v615 (addKnown x614.down emptyKnown) h615.down b615_0.down b615_1.down
def s616 : Node := ⟨[6143,16381,131071,499423,783421,3104887,10577407],[],43556143939224722459614680598115805552847,136,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x616 : PLift (Dead s616) := ⟨endWheel 3220676610 [63926143,67108351,100646911,536866807,2147483647] emptyKnown (by decide +kernel)⟩
def s617 : Node := ⟨[73,283,6143,16381,131071,499423,783421,3104887],[],85070601673968255291034909262399983939,127,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x617 : PLift (Dead s617) := ⟨endWheel 676830156 [25161727,27815503,33548287,38273023,63926143,67108351,100646911,153064063,169238527,222524023,338477053,536866807] emptyKnown (by decide +kernel)⟩
def s618 : Node := ⟨[73,16381,499423,4194271,6267367,27815503,198712831],[],22300745198536628358488924115124650625563443,145,313475201023⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x618 : PLift (Dead s618) := ⟨endWheel 111133615638150 [10031206498303,14989197868741,40124510298583,66536463368191,80249651986423] emptyKnown (by decide +kernel)⟩
def s619 : Node := ⟨[73,283,6143,16381,388111,499423,4194271,6267367],[],2722259046936109360050549315555160917409,132,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v619 : OMA.SixtyOneDivision.WindowCase := ⟨s619,313475201022,[25161727,27815503,33548287,33554167,38273023,63926143,100646911,153064063,169238527,198712831,200555743,222524023,226656823,338477053,397425661,676830157,794851327,878683303,1073733343,1224512503,1604445943,1836806143,2147483647,2707320631,4898049901,4898908381,8182546303,9333216877,9796099801,12715292581,12717621247,12882804607,19592200063,21662531017,24708824941,25430585161,25435242493,29388898303,43317130111,43325063167,58562277247,58777796023,78368798407,113514550537,117124553911,128287761817,128287762237,137437872127,149331470047,156765068191,197670599527,203444681311,227864606503,234249107821,268173696877],[s618]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h619 : PLift (OMA.SixtyOneDivision.header v619=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b619_0 : PLift (OMA.SixtyOneDivision.piece v619 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b619_1 : PLift (OMA.SixtyOneDivision.piece v619 1 1=true) := ⟨by decide +kernel⟩
lemma x619 : Dead s619 := OMA.SixtyOneDivision.close_halves v619 (addKnown x618.down emptyKnown) h619.down b619_0.down b619_1.down
def s620 : Node := ⟨[6143,16381,388111,499423,783421,4194271,10577407],[],174224590331209394839667815004715207485191,138,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x620 : PLift (Dead s620) := ⟨endWheel 25435242492 [21154813,25161727,33548287,33554167,63926143,100646911,198712831,397425661,794851327,1073733343,2147483647,2707816063,8182546303,12715292581,12717621247,12882804607,25430585161] emptyKnown (by decide +kernel)⟩
def s621 : Node := ⟨[73,283,6143,16381,388111,499423,783421,4194271],[],340282435161325917400426908994086307867,129,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x621 : PLift (Dead s621) := ⟨endWheel 63926142 [25161727,27815503,33548287,33554167,38273023] emptyKnown (by decide +kernel)⟩
def s622 : Node := ⟨[6143,16381,131071,388111,499423,6267367,10577407],[],43556151017805903653230299967371026730757,136,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x622 : PLift (Dead s622) := ⟨endWheel 100646910 [21154813,25161727,33548287,63926143,67108351] emptyKnown (by decide +kernel)⟩
def s623 : Node := ⟨[73,283,6143,16381,131071,388111,499423,6267367],[],85070615499323431874379492726895924609,127,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x623 : PLift (Dead s623) := ⟨endWheel 67108350 [25161727,27815503,33548287,38273023,63926143] emptyKnown (by decide +kernel)⟩
def s624 : Node := ⟨[73,283,6143,16381,131071,388111,499423,783421],[],10633828634113091242695418438332641467,124,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x624 : PLift (Dead s624) := ⟨endWheel 21154812 [3104887,4194271,6209773,6267367,10577407] (addKnown x616.down (addKnown x617.down (addKnown x619 (addKnown x620.down (addKnown x621.down (addKnown x622.down (addKnown x623.down emptyKnown))))))) (by decide +kernel)⟩
def s625 : Node := ⟨[73,283,6143,16381,131071,388111,391711,499423],[],5316921103847194654939636609048924297,123,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x625 : PLift (Dead s625) := ⟨endWheel 21154812 [1572607,3104887,4194271,6209773,10577407] emptyKnown (by decide +kernel)⟩
def s626 : Node := ⟨[391711,579583,16777183,67108351,2147483647,412249747423,597327085567,6510229801951],[],226156424291638698529499706405004044525583513357362279952074521619226588481,248,38228933476351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x626 : PLift (Dead s626) := ⟨endWheel 53836349903470590 [52574560452607,77790313447423,311160641750047,13459061002471423,13508599723556863] emptyKnown (by decide +kernel)⟩
def s627 : Node := ⟨[73,15607,16381,388111,391711,579583,16777183,67108351,100646911],[],47890485678517431100458550648011705204294673602711683,176,397425661⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v627 : OMA.SixtyOneDivision.WindowCase := ⟨s627,38228933476350,[2147483647,12715292581,12717621247,12882804607,21662494207,25430585161,25435242493,37332942847,51342344191,58562361343,58777796023,195629874463,203444681311,313532612461,346599907327,412249747423,597327085567,627065224921,693199814623,693199814653,1565038995703,1642955014111,1816232292103,2094720068113,2199006445567,2389308342271,3101311169023,3162724154221,3255114900991,3285910028221,3570245208967,3712865433943,4864875133471,6510229801951,10031206498303,13020459602431,13020459603967,14854181617663,19444017403903,19447540109377,19459500533887,28561961671597],[s626]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h627 : PLift (OMA.SixtyOneDivision.header v627=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b627_0 : PLift (OMA.SixtyOneDivision.piece v627 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b627_1 : PLift (OMA.SixtyOneDivision.piece v627 1 1=true) := ⟨by decide +kernel⟩
lemma x627 : Dead s627 := OMA.SixtyOneDivision.close_halves v627 (addKnown x626.down emptyKnown) h627.down b627_0.down b627_1.down
def s628 : Node := ⟨[6143,15607,388111,391711,579583,16777183,67108351,153064063],[],374144420636448496549368719348414484312303412065529,169,397425661⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v628 : OMA.SixtyOneDivision.WindowCase := ⟨s628,77790313447422,[536866807,794851327,802224127,1186985983,1224512503,2147483647,12717621247,19592200063,25435242493,51342344191,151934205823,195629874463,313475201023,406963879423,616007852287,1565038995703,1642955014111,1816232292103,2094720068113,2199006445567,2507801608063,3101311169023,3285910028221,4864875133471,5015603216383,19447540109377,19447578345343,19459500533887,19712251248643,52091274170503,52574560452607,70368206127103],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h628 : PLift (OMA.SixtyOneDivision.header v628=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b628_0 : PLift (OMA.SixtyOneDivision.piece v628 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b628_1 : PLift (OMA.SixtyOneDivision.piece v628 1 1=true) := ⟨by decide +kernel⟩
lemma x628 : Dead s628 := OMA.SixtyOneDivision.close_halves v628 emptyKnown h628.down b628_0.down b628_1.down
def s629 : Node := ⟨[73,6143,15607,16381,391711,579583,16777183,67108351,198712831],[],1496577684791894439500121807009002331838520134503859,171,397425661⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x629 : PLift (Dead s629) := ⟨endWheel 37332942846 [397425661,536866807,802224127,1186985983,1836806143,2147483647,21662494207,29388898303] emptyKnown (by decide +kernel)⟩
def s630 : Node := ⟨[6143,15607,16381,391711,579583,16777183,67108351,226656823],[],23384026339381533783488915816597202332199201522739,165,397425661⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x630 : PLift (Dead s630) := ⟨endWheel 151934205822 [536866807,802224127,1186985983,2147483647,51342344191] emptyKnown (by decide +kernel)⟩
def s631 : Node := ⟨[73,6143,15607,16381,388111,391711,579583,16777183,67108351],[],2923003305318854537424570105591575533500299675779,162,397425661⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x631 : PLift (Dead s631) := ⟨endWheel 2147483646 [536866807,794851327,802224127,1186985983,1836806143] emptyKnown (by decide +kernel)⟩
def s632 : Node := ⟨[15607,131071,391711,579583,16777183,100646911,153064063,198712831],[],6129982187297860608677126515918856123464958999959900553,183,397425661⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v632 : OMA.SixtyOneDivision.WindowCase := ⟨s632,674212249600000,[397425661,802224127,1186985983,1224512503,2147483647,12882804607,19592200063,51342344191,68718952447,151934205823,195629874463,313475201023,412249747423,607732187143,1099503239167,1565038995703,1642955014111,1816232292103,2507801608063,3255711014911,3285910028221,5015603216383,6511422029821,19447540109377,19447578345343,26045688119287,52574560452607,77790313447423,152887733074567,305775466398847,311160641750047,420593274724351,420596483612287,422140520693791,592809287573791],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h632 : PLift (OMA.SixtyOneDivision.header v632=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b632_0 : PLift (OMA.SixtyOneDivision.piece v632 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b632_1 : PLift (OMA.SixtyOneDivision.piece v632 1 1=true) := ⟨by decide +kernel⟩
lemma x632 : Dead s632 := OMA.SixtyOneDivision.close_halves v632 emptyKnown h632.down b632_0.down b632_1.down
def s633 : Node := ⟨[15607,131071,388111,391711,579583,16777183,100646911,153064063],[],11972621519817006576159585030620308403407068879379193,174,397425661⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x633 : PLift (Dead s633) := ⟨endWheel 12717621246 [794851327,802224127,1186985983,1224512503,2147483647] emptyKnown (by decide +kernel)⟩
def s634 : Node := ⟨[73,15607,16381,131071,391711,579583,16777183,100646911,198712831],[],47890486151143241167223038437052824721953206067834803,176,397425661⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x634 : PLift (Dead s634) := ⟨endWheel 12882804606 [397425661,802224127,1186985983,2147483647,4294148101] emptyKnown (by decide +kernel)⟩
def s635 : Node := ⟨[73,6143,15607,16381,131071,388111,391711,579583,16777183],[],5708990915772130700615424573761220816637526659,153,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x635 : PLift (Dead s635) := ⟨endWheel 397425660 [67108351,100646911,153064063,198712831,226656823] (addKnown x627 (addKnown x628 (addKnown x629.down (addKnown x630.down (addKnown x631.down (addKnown x632 (addKnown x633.down (addKnown x634.down emptyKnown)))))))) (by decide +kernel)⟩
def s636 : Node := ⟨[73,15607,131071,388111,391711,524287,579583,25161727,33548287],[],1496577699739327623013892869556824835249013023424353,171,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v636 : OMA.SixtyOneDivision.WindowCase := ⟨s636,195629874462,[67108351,198712831,226656823,397425661,536866807,794851327,802224127,1186985983,1224734431,2147483647,4898049901,4898937727,9796099801,12717621247,21662494207,25435242493,37332942847,51342344191,58562361343,68718952447,78368798407,117124722541,151934205823,173299953517],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h636 : PLift (OMA.SixtyOneDivision.header v636=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b636_0 : PLift (OMA.SixtyOneDivision.piece v636 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b636_1 : PLift (OMA.SixtyOneDivision.piece v636 1 1=true) := ⟨by decide +kernel⟩
lemma x636 : Dead s636 := OMA.SixtyOneDivision.close_halves v636 emptyKnown h636.down b636_0.down b636_1.down
def s637 : Node := ⟨[16381,131071,388111,391711,524287,579583,25161727,36457951],[],23384026614055771850497371605437447712416220697299,165,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v637 : OMA.SixtyOneDivision.WindowCase := ⟨s637,2430942658566,[67108351,198712831,397425661,536866807,794851327,802224127,1166654431,1186985983,2147483647,4294148101,4666617727,9333235447,9333235453,12715292581,12717621247,25430585161,25435242493,51342344191,68718952447,137412739231,151934205823,203444681311,274825478461,298663534591,406963879423,607732187143,1099503239167,1194654137983,1642955014111,1816232292103,2199006445567,2389308274687],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h637 : PLift (OMA.SixtyOneDivision.header v637=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b637_0 : PLift (OMA.SixtyOneDivision.piece v637 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b637_1 : PLift (OMA.SixtyOneDivision.piece v637 1 1=true) := ⟨by decide +kernel⟩
lemma x637 : Dead s637 := OMA.SixtyOneDivision.close_halves v637 emptyKnown h637.down b637_0.down b637_1.down
def s638 : Node := ⟨[15607,16381,131071,388111,391711,524287,579583,25161727,38273023],[],383123892543055367486173260850774340492248817516012789,179,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x638 : PLift (Dead s638) := ⟨endWheel 25435242492 [67108351,198712831,397425661,536866807,794851327,802224127,1186985983,2147483647,4294148101,12715292581,12717621247,25430585161] emptyKnown (by decide +kernel)⟩
def s639 : Node := ⟨[73,15607,16381,131071,388111,391711,524287,579583,25161727],[],730750851732904448820012154307918840273844155939,160,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x639 : PLift (Dead s639) := ⟨endWheel 536866806 [67108351,153064063,198712831,226656823,397425661] emptyKnown (by decide +kernel)⟩
def s640 : Node := ⟨[6143,131071,388111,391711,524287,579583,33548287,36457951],[],11692013423189423172636878655885594103984004899057,164,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v640 : OMA.SixtyOneDivision.WindowCase := ⟨s640,6511422029820,[67108351,100646911,198712831,397425661,536866807,794851327,802224127,1166654431,1186985983,2147483647,3220676611,4666617727,6441353221,9333235447,9333235453,12717621247,12882804607,25435242493,51342344191,51530825767,68718952447,151934205823,298663534591,406963879423,412249747423,607732187143,616007852287,824348508163,895844771971,1099503239167,1194654137983,1642955014111,1648986424831,1816232292103,2199006445567,2389308274687,2430942658567,3255711014911,3285910028221,3297972849151,4778616553471,4864875133471],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h640 : PLift (OMA.SixtyOneDivision.header v640=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b640_0 : PLift (OMA.SixtyOneDivision.piece v640 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b640_1 : PLift (OMA.SixtyOneDivision.piece v640 1 1=true) := ⟨by decide +kernel⟩
lemma x640 : Dead s640 := OMA.SixtyOneDivision.close_halves v640 emptyKnown h640.down b640_0.down b640_1.down
def s641 : Node := ⟨[6143,15607,131071,388111,391711,524287,579583,33548287,38273023],[],191561948174718312479955425847515180262393319996617127,178,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x641 : PLift (Dead s641) := ⟨endWheel 151934205822 [67108351,100646911,198712831,397425661,536866807,794851327,802224127,1186985983,2147483647,3220676611,6441353221,12717621247,12882804607,25435242493,51342344191,51530825767,68718952447] emptyKnown (by decide +kernel)⟩
def s642 : Node := ⟨[73,6143,15607,131071,388111,391711,524287,579583,33548287],[],365375429496500362958963186338027392274571892577,159,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x642 : PLift (Dead s642) := ⟨endWheel 536866806 [67108351,100646911,198712831,226656823,397425661] emptyKnown (by decide +kernel)⟩
def s643 : Node := ⟨[6143,16381,131071,388111,391711,524287,579583,36457951],[],5708991099464063276642551354769974306508167891,153,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x643 : PLift (Dead s643) := ⟨endWheel 794851326 [67108351,100646911,198712831,397425661,536866807] emptyKnown (by decide +kernel)⟩
def s644 : Node := ⟨[6143,15607,16381,131071,388111,391711,524287,579583,38273023],[],93536110295290506985770982310010229967278656429301,167,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x644 : PLift (Dead s644) := ⟨endWheel 794851326 [67108351,100646911,198712831,397425661,536866807] emptyKnown (by decide +kernel)⟩
def s645 : Node := ⟨[73,6143,15607,16381,131071,388111,391711,524287,579583],[],178405976751724236937366606986616834202287651,148,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x645 : PLift (Dead s645) := ⟨endWheel 397425660 [67108351,100646911,153064063,198712831,226656823] emptyKnown (by decide +kernel)⟩
def s646 : Node := ⟨[73,6143,15607,16381,131071,388111,391711,524287,579583],[],178405976751724236937366606986616834202287651,148,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x646 : PLift (Dead s646) := ⟨endWheel 67108350 [16777183,25161727,33548287,36457951,38273023] (addKnown x635.down (addKnown x636 (addKnown x637 (addKnown x638.down (addKnown x639.down (addKnown x640 (addKnown x641.down (addKnown x642.down (addKnown x643.down (addKnown x644.down (addKnown x645.down emptyKnown))))))))))) (by decide +kernel)⟩
def s647 : Node := ⟨[73,283,6143,15607,16381,131071,391711,524287,776221],[],174224662822552120152411715166830188228061,138,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v647 : OMA.SixtyOneDivision.WindowCase := ⟨s647,37332942846,[4194271,9114487,10577407,16777183,21154813,25161727,27815503,33548287,33554167,36457951,38273023,67108351,99356287,100646911,153064063,169238527,222524023,291663583,338477053,397425151,536866807,676830157,802224127,1073733343,1166654431,1224512503,1224734431,1836806143,2147483647,2261391871,2707320631,2707816063,3179401207,3220676611,4294148101,4666617343,4666617727,4898049901,4898908381,4898937727,5158799641,6441353221,9333235447,9333235453,9796099801,12354410791,12717604831,12882804607,19592200063,21662366311,21662531017,24708824941,29388898303,37332938623,37332938743],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h647 : PLift (OMA.SixtyOneDivision.header v647=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b647_0 : PLift (OMA.SixtyOneDivision.piece v647 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b647_1 : PLift (OMA.SixtyOneDivision.piece v647 1 1=true) := ⟨by decide +kernel⟩
lemma x647 : Dead s647 := OMA.SixtyOneDivision.close_halves v647 emptyKnown h647.down b647_0.down b647_1.down
def s648 : Node := ⟨[73,283,6143,15607,16381,131071,524287,783421,6209773],[],2787593291453273418229704351386561210176423,142,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v648 : OMA.SixtyOneDivision.WindowCase := ⟨s648,4898937726,[25161727,27815503,33548287,36457951,38273023,67108351,100646911,153064063,169238527,222524023,338477053,536866807,676830157,1166654431,1224512503,1224734431,1836806143,2147483647,2261391871,2707320631,3220676611,4294148101,4666617727,4898049901],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h648 : PLift (OMA.SixtyOneDivision.header v648=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b648_0 : PLift (OMA.SixtyOneDivision.piece v648 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b648_1 : PLift (OMA.SixtyOneDivision.piece v648 1 1=true) := ⟨by decide +kernel⟩
lemma x648 : Dead s648 := OMA.SixtyOneDivision.close_halves v648 emptyKnown h648.down b648_0.down b648_1.down
def s649 : Node := ⟨[283,16381,524287,3104887,6267367,36457951,67108351,100646911],[],2993155353324770777300677163402579764618202958971183,172,227864606503⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x649 : PLift (Dead s649) := ⟨endRun 3 (by decide +kernel)⟩
def s650 : Node := ⟨[73,283,6143,15607,16381,131071,524287,3104887,6267367],[],11150373182313921147274927835373772279198399,144,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v650 : OMA.SixtyOneDivision.WindowCase := ⟨s650,227864606502,[25161727,27815503,33548287,36457951,38273023,67108351,100646911,153064063,169238527,200555743,222524023,338477053,536866807,676830157,1166654431,1224512503,1224734431,1604445943,1813254007,1836806143,2147483647,2261391871,2707320631,3220676611,4294148101,4666617727,4898049901,4898937727,6441353221,9333235447,9333235453,9796099801,12882804607,19592200063,21662366311,21662531017,24708824941,28117856671,29012064127,29388898303,37332942847,41270401663,43317130111,43325063167,51530825767,58024128223,58562277247,58777796023,68718952447,78368798407,86649961063,113514550537,117124553911,137412739231,197670599527],[s649]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h650 : PLift (OMA.SixtyOneDivision.header v650=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b650_0 : PLift (OMA.SixtyOneDivision.piece v650 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b650_1 : PLift (OMA.SixtyOneDivision.piece v650 1 1=true) := ⟨by decide +kernel⟩
lemma x650 : Dead s650 := OMA.SixtyOneDivision.close_halves v650 (addKnown x649.down emptyKnown) h650.down b650_0.down b650_1.down
def s651 : Node := ⟨[283,6143,16381,131071,524287,783421,3104887,9114487],[],11150373738061744911912717990562373693806429,144,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x651 : PLift (Dead s651) := ⟨endWheel 4666617342 [16777183,25161727,27815503,33548287,67108351,100646911,222524023,291663583,536866807,2147483647,3220676611,4294148101] emptyKnown (by decide +kernel)⟩
def s652 : Node := ⟨[15607,524287,783421,3104887,21154813,25161727,33548287,2147483647,68718952447],[],13479973333624480360580115004876672206025611171769475940284456250983,224,117124573183⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x652 : PLift (Dead s652) := ⟨endWheel 131366607742260 [410738229247,4188704921671,13143623335903,26287246671871,100162367873023] emptyKnown (by decide +kernel)⟩
def s653 : Node := ⟨[73,283,6143,15607,16381,131071,524287,783421,3104887],[],1393796870178745623021481148258328585631237,141,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v653 : OMA.SixtyOneDivision.WindowCase := ⟨s653,117124573182,[10577407,16777183,21154813,25161727,27815503,33548287,36457951,38273023,67108351,100646911,153064063,169238527,222524023,338477053,536866807,676830157,1166654431,1224512503,1224734431,1813254007,1836806143,2147483647,2261391871,2707320631,2707816063,3220676611,4294148101,4666617727,4898049901,4898937727,6441353221,7320285823,9333235447,9333235453,9796099801,12354410791,12882804607,19592200063,21662366311,21662531017,24708824941,28117856671,29012064127,29388898303,37332942847,41270401663,43317130111,43325063167,51530825767,58024128223,58777796023,68718952447,78368798407,86649961063,95788997791],[s652]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h653 : PLift (OMA.SixtyOneDivision.header v653=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b653_0 : PLift (OMA.SixtyOneDivision.piece v653 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b653_1 : PLift (OMA.SixtyOneDivision.piece v653 1 1=true) := ⟨by decide +kernel⟩
lemma x653 : Dead s653 := OMA.SixtyOneDivision.close_halves v653 (addKnown x652.down emptyKnown) h653.down b653_0.down b653_1.down
def s654 : Node := ⟨[283,6143,16381,388111,524287,4194271,6267367,9114487],[],356811932534454213859283054105004091699937599,149,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x654 : PLift (Dead s654) := ⟨endWheel 794851326 [100646911,198712831,200555743,291663583,397425661] emptyKnown (by decide +kernel)⟩
def s655 : Node := ⟨[283,4194271,16777183,25161727,33548287,200555743,794851327,2147483647,37332942847],[],55213970777080319273101696091403763726757796251112023190349892862561083,236,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x655 : PLift (Dead s655) := ⟨endWheel 19447611907230 [113514550537,137437872127,406963879423,911458398847,7198173617311] emptyKnown (by decide +kernel)⟩
def s656 : Node := ⟨[73,283,15607,4194271,16777183,25161727,33548287,200555743,794851327,2147483647],[],1684996666826149914185916265589843856953422121543546000356394748779,221,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x656 : PLift (Dead s656) := ⟨endRun 2 (by decide +kernel)⟩
def s657 : Node := ⟨[4194271,16777183,25161727,33548287,878683303,1604445943,37332942847],[],803469022139405978331964200373100587654570367854005607056287,200,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x657 : PLift (Dead s657) := ⟨endRun 2 (by decide +kernel)⟩
def s658 : Node := ⟨[73,15607,4194271,16777183,25161727,33548287,878683303,1604445943],[],24519928654813467257746836501117621192958515563393110031,185,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x658 : PLift (Dead s658) := ⟨endRun 3 (by decide +kernel)⟩
def s659 : Node := ⟨[73,15607,388111,4194271,16777183,33548287,222524023,1604445943,2147483647],[],205688069667074937319581114819415845516245927090006770351185041,208,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x659 : PLift (Dead s659) := ⟨endWheel 59967771565566 [137437872127,313532612461,519816117727,597327085567,627065224921,2389308342271,3101311169023,4188704921671,14854181617663,16634115767263,38228933476351,52091274170503] emptyKnown (by decide +kernel)⟩
def s660 : Node := ⟨[73,15607,16381,388111,16777183,33554167,222524023,1604445943,2147483647],[],803469022141208383737883478562234310185918336410505658618091,200,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x660 : PLift (Dead s660) := ⟨endWheel 2389308342270 [203444681311,313532612461,519816117727,597327085567,627065224921] emptyKnown (by decide +kernel)⟩
def s661 : Node := ⟨[73,283,15607,16777183,33548287,33554167,200555743,794851327,2147483647,12882804607],[],6901746346816043874828696794341696796393571818663165673600600184383203,233,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x661 : PLift (Dead s661) := ⟨endWheel 20065928732670 [313532612461,406963879423,412249747423,597327085567,627065224921,693199647193,2389308342271,4188704921671,4861864581631,6260146962001,7198173617311,19447611907231] emptyKnown (by decide +kernel)⟩
def s662 : Node := ⟨[73,16777183,33548287,33554167,200555743,794851327,2261391871,12882804607],[],1645504557365877517616361890049671647381622409499485739531082159,211,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x662 : PLift (Dead s662) := ⟨endWheel 20065928732670 [117124553911,234249107821,406963879423,412249747423,7495971450271] emptyKnown (by decide +kernel)⟩
def s663 : Node := ⟨[283,15607,16777183,100646911,200555743,1073733343,2147483647,12717621247,78368798407],[],883423532398420492623011176463041691478681733576725433620176149641658427,240,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x663 : PLift (Dead s663) := ⟨endRun 3 (by decide +kernel)⟩
def s664 : Node := ⟨[283,15607,16777183,100646911,200555743,1073733343,2147483647,9796099801,12717621247],[],110427941551211642025637083898314804459995572610608331468866670396818661,237,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x664 : PLift (Dead s664) := ⟨endRun 2 (by decide +kernel)⟩
def s665 : Node := ⟨[283,15607,388111,16777183,200555743,1073733343,2147483647,12882804607,78368798407],[],3450873173434809246046917192190157231873939274388925986973565018840587,232,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x665 : PLift (Dead s665) := ⟨endWheel 19447611907230 [113514550537,412249747423,2507801549023,3101311169023,6260146962001] emptyKnown (by decide +kernel)⟩
def s666 : Node := ⟨[283,15607,388111,16777183,200555743,1073733343,2147483647,9796099801,12882804607],[],431359146684855376254935381391440733683354806255954520463896601355541,229,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x666 : PLift (Dead s666) := ⟨endRun 3 (by decide +kernel)⟩
def s667 : Node := ⟨[283,16381,6267367,16777183,100646911,397425661,1073733343,2147483647,4666617727],[],53919893334855534358975022791728920662518843836497112594532813444347,226,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x667 : PLift (Dead s667) := ⟨endRun 2 (by decide +kernel)⟩
def s668 : Node := ⟨[283,524287,6267367,25161727,33548287,397425661,1073733343,2147483647,4666617727],[],862718293348893035936304246391987071848089492287973837123911655065737,230,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x668 : PLift (Dead s668) := ⟨endWheel 7466652961825332 [19447611907231,35184094183423,38228932419583,140711445970951,232477800660991,281474439839743,315395554925617,416730215057413,622323581031391,1261582219702471,1859822405287927,2489274663477247] emptyKnown (by decide +kernel)⟩
def s669 : Node := ⟨[524287,25161727,33548287,33554167,38273023,198712831,200555743,2261391871],[],13164036458569669000453490711694285442477641711314600925993211433,214,86649961063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x669 : PLift (Dead s669) := ⟨endWheel 41087819518771230 [2251369649123857,3364760602567711,9007110939611647,18969929940205567,40370630829185287] emptyKnown (by decide +kernel)⟩
def s670 : Node := ⟨[73,283,6143,15607,16381,388111,524287,4194271,6267367],[],44601496460279285586367464856269619641648247,146,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v670 : OMA.SixtyOneDivision.WindowCase := ⟨s670,86649961062,[10577407,16777183,21154813,25161727,27815503,33548287,33554167,36457951,38273023,100646911,153064063,169238527,198712831,200555743,222524023,226656823,338477053,397425661,676830157,794851327,878683303,1073733343,1166654431,1224512503,1224734431,1604445943,1836806143,2147483647,2261391871,2707320631,2707816063,4666617727,4898049901,4898908381,4898937727,9333235447,9333235453,9796099801,12354410791,12715292581,12717621247,12882804607,19592200063,21662531017,24708824941,25430585161,25435242493,29388898303,37332942847,41270401663,43317130111,43325063167,58562277247,58777796023,78368798407],[s655,s656,s657,s658,s659,s660,s661,s662,s663,s664,s665,s666,s667,s668,s669]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h670 : PLift (OMA.SixtyOneDivision.header v670=true) := ⟨by decide +kernel⟩
private def trees670 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf) .leaf))) .leaf) (.fork (.fork .leaf .leaf) .leaf)) .leaf)) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass670 : PLift (trees670.Evidence v670 0 0) := ⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x670 : Dead s670 := OMA.SixtyOneDivision.end_tree v670 (addKnown x655.down (addKnown x656.down (addKnown x657.down (addKnown x658.down (addKnown x659.down (addKnown x660.down (addKnown x661.down (addKnown x662.down (addKnown x663.down (addKnown x664.down (addKnown x665.down (addKnown x666.down (addKnown x667.down (addKnown x668.down (addKnown x669.down emptyKnown))))))))))))))) h670.down trees670 pass670.down
def s671 : Node := ⟨[283,6143,16381,388111,524287,783421,4194271,9114487],[],44601498683270766603559898364017363355880837,146,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x671 : PLift (Dead s671) := ⟨endWheel 100646910 [16777183,25161727,27815503,33548287,33554167] emptyKnown (by decide +kernel)⟩
def s672 : Node := ⟨[73,283,6143,15607,16381,388111,524287,783421,4194271],[],5575187947093007030441585068365009052330861,143,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x672 : PLift (Dead s672) := ⟨endWheel 38273022 [10577407,16777183,21154813,25161727,27815503,33548287,33554167,36457951] emptyKnown (by decide +kernel)⟩
def s673 : Node := ⟨[283,6143,16381,131071,388111,524287,6267367,9114487],[],11150375550178671875219815120338430993896799,144,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x673 : PLift (Dead s673) := ⟨endWheel 100646910 [16777183,25161727,27815503,33548287,67108351] emptyKnown (by decide +kernel)⟩
def s674 : Node := ⟨[73,283,6143,15607,16381,131071,388111,524287,6267367],[],1393797096693386345586818301959056845885847,141,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x674 : PLift (Dead s674) := ⟨endWheel 33548286 [10577407,16777183,21154813,25161727,27815503] emptyKnown (by decide +kernel)⟩
def s675 : Node := ⟨[73,283,6143,15607,16381,131071,388111,524287,783421],[],174224664885370431354342386673553068339661,138,10577407⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x675 : PLift (Dead s675) := ⟨endWheel 33548286 [10577407,16777183,21154813,25161727,27815503] emptyKnown (by decide +kernel)⟩
def s676 : Node := ⟨[73,283,6143,15607,16381,131071,388111,524287,783421],[],174224664885370431354342386673553068339661,138,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x676 : PLift (Dead s676) := ⟨endWheel 10577406 [3104887,4194271,6209773,6267367,9114487] (addKnown x648 (addKnown x650 (addKnown x651.down (addKnown x653 (addKnown x654.down (addKnown x670 (addKnown x671.down (addKnown x672.down (addKnown x673.down (addKnown x674.down (addKnown x675.down emptyKnown))))))))))) (by decide +kernel)⟩
def s677 : Node := ⟨[73,283,6143,15607,16381,131071,388111,391711,1048573],[],174224721120830349882454559671433718261229,138,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v677 : OMA.SixtyOneDivision.WindowCase := ⟨s677,4294148100,[1572607,3104887,4194271,6209773,9114487,10577407,21154813,25161727,27815503,33548287,33554167,36457951,38273023,67108351,100646911,153064063,169238527,198712831,222524023,226656823,229600621,291663583,338477053,397425661,459201241,536866807,612366631,676830157,794851327,802224127,878683303,1073733343,1166654431,1224512503,1813254007,1836806143,2147477503,2147483647,2261391871,2707320631,2707816063,3220676611],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h677 : PLift (OMA.SixtyOneDivision.header v677=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b677_0 : PLift (OMA.SixtyOneDivision.piece v677 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b677_1 : PLift (OMA.SixtyOneDivision.piece v677 1 1=true) := ⟨by decide +kernel⟩
lemma x677 : Dead s677 := OMA.SixtyOneDivision.close_halves v677 emptyKnown h677.down b677_0.down b677_1.down
def s678 : Node := ⟨[73,283,6143,15607,16381,131071,388111,391711,524287],[],87112443637473768301131589051460384585551,137,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x678 : PLift (Dead s678) := ⟨endWheel 25161726 [1572607,3104887,4194271,6209773,9114487,10577407,16777183,21154813] emptyKnown (by decide +kernel)⟩
def s679 : Node := ⟨[131071,391711,579583,1572607,33548287,99356287,1166654431],[],46768052394938076724566346153874766069675276453503,166,19592200063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x679 : PLift (Dead s679) := ⟨endWheel 52574560452606 [607732187143,1099503239167,1816232292103,2389308274687,26282466098113] emptyKnown (by decide +kernel)⟩
def s680 : Node := ⟨[131071,391711,1572607,33548287,36457951,99356287,1186985983],[],2993155353319982162901097208150156163368825709377663,172,19592200063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x680 : PLift (Dead s680) := ⟨endWheel 1642955014110 [51342344191,68718952447,151934205823,298663534591,1099503239167] emptyKnown (by decide +kernel)⟩
def s681 : Node := ⟨[73,6143,15607,16381,131071,391711,579583,776221],[],680565212995431469768356913351210060903,130,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v681 : OMA.SixtyOneDivision.WindowCase := ⟨s681,19592200062,[1572607,4194271,4636663,9114487,25161727,33548287,33554167,36457951,38273023,67108351,99356287,100646911,153064063,229600621,291663583,397425151,459201241,536866807,593492863,802224127,1073733343,1166654431,1186985983,1224512503,1836806143,2147483647,3179401207,3220676611,4294148101,4666617343,4666617727,4898049901,4898908381,6441353221,7347219871,9333235447,9333235453,9796099801,12717604831,12882796543,12882804607,14694439741],[s679,s680]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h681 : PLift (OMA.SixtyOneDivision.header v681=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b681_0 : PLift (OMA.SixtyOneDivision.piece v681 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b681_1 : PLift (OMA.SixtyOneDivision.piece v681 1 1=true) := ⟨by decide +kernel⟩
lemma x681 : Dead s681 := OMA.SixtyOneDivision.close_halves v681 (addKnown x679.down (addKnown x680.down emptyKnown)) h681.down b681_0.down b681_1.down
def s682 : Node := ⟨[73,6143,15607,16381,783421,6209773,67108351,593492863,2147483647],[],12259964327651437323939442612935431049023479182022771483,184,29388898303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x682 : PLift (Dead s682) := ⟨endWheel 203481841662 [29388898303,37332942847,86649957997,117124573183,173299915993] emptyKnown (by decide +kernel)⟩
def s683 : Node := ⟨[15607,131071,783421,4636663,6209773,2147483647,12882804607,19592200063],[],6427752177342535793351256576863063537677631300954808204400457,203,29388898303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x683 : PLift (Dead s683) := ⟨endWheel 2507801608062 [68718952447,203481841663,410738229247,412249747423,1099503239167] emptyKnown (by decide +kernel)⟩
def s684 : Node := ⟨[73,6143,15607,16381,3104887,6267367,536866807,593492863],[],182687704692291336747476212495469323178279312149,158,29388898303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x684 : PLift (Dead s684) := ⟨endWheel 597327085566 [29388898303,37332942847,58562277247,86649957997,173299915993] emptyKnown (by decide +kernel)⟩
def s685 : Node := ⟨[15607,593492863,1604445943,1813254007,2147483647,4294148101,12882804607],[],822752278687811959206737663811531776659847701747391231806390973,210,29388898303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x685 : PLift (Dead s685) := ⟨endWheel 4397207655390 [58024128223,137412739231,274825478461,412249747423,464193025783] emptyKnown (by decide +kernel)⟩
def s686 : Node := ⟨[16381,131071,6209773,25161727,200555743,1186985983,4666617727],[],95780971305267230064771243124612866564497490152751911,177,29388898303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x686 : PLift (Dead s686) := ⟨endWheel 19447578345342 [151934205823,203481841663,1099503239167,6511369255063,6595945439233] emptyKnown (by decide +kernel)⟩
def s687 : Node := ⟨[131071,579583,6209773,33548287,200555743,9333235447,12882804607],[],98079714617989609513950348542593392635505580235774881397,187,29388898303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x687 : PLift (Dead s687) := ⟨endWheel 6511369255062 [68718952447,203481841663,412249747423,607732187143,1099503239167] emptyKnown (by decide +kernel)⟩
def s688 : Node := ⟨[131071,6209773,33548287,100646911,200555743,1186985983,4666617727],[],784637716932273467232416760570511196714249421247426455821,190,29388898303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x688 : PLift (Dead s688) := ⟨endWheel 38228932419582 [151934205823,203481841663,1099503239167,6511369255063,19447578345343] emptyKnown (by decide +kernel)⟩
def s689 : Node := ⟨[131071,579583,6209773,33548287,1604445943,9333235453,12882804607],[],784637716959292455686880174340400081748803962682601208703,190,29388898303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x689 : PLift (Dead s689) := ⟨endWheel 1194654137982 [68718952447,203481841663,412249747423,607732187143,1099503239167] emptyKnown (by decide +kernel)⟩
def s690 : Node := ⟨[73,15607,6267367,25161727,33548287,593492863,1073733343,25435242493],[],25108406945458180819738615731008374921709026057413412382117,195,29388898303⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x690 : PLift (Dead s690) := ⟨endRun 2 (by decide +kernel)⟩
def s691 : Node := ⟨[73,6143,15607,16381,131071,388111,579583,783421],[],680565221053316964222565630595954427703,130,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v691 : OMA.SixtyOneDivision.WindowCase := ⟨s691,29388898302,[1572607,3104887,4194271,4636663,6209773,6267367,9114487,25161727,33548287,33554167,36457951,38273023,67108351,100646911,153064063,198712831,200555743,226656823,229600621,291663583,397425661,459201241,536866807,593492863,794851327,1073733343,1166654431,1186985983,1224512503,1604445943,1813254007,1836806143,2147483647,3220676611,4294148101,4666617343,4666617727,4898049901,4898908381,6441353221,7320285823,7347219871,9333235447,9333235453,9796099801,12715292581,12717621247,12882796543,12882804607,14694439741,19592200063,21662494207,25430585161,25435242493,29012064127],[s682,s683,s684,s685,s686,s687,s688,s689,s690]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h691 : PLift (OMA.SixtyOneDivision.header v691=true) := ⟨by decide +kernel⟩
private def trees691 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf))) (.fork (.fork .leaf .leaf) .leaf)) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass691 : PLift (trees691.Evidence v691 0 0) := ⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x691 : Dead s691 := OMA.SixtyOneDivision.end_tree v691 (addKnown x682.down (addKnown x683.down (addKnown x684.down (addKnown x685.down (addKnown x686.down (addKnown x687.down (addKnown x688.down (addKnown x689.down (addKnown x690.down emptyKnown))))))))) h691.down trees691 pass691.down
def s692 : Node := ⟨[73,6143,15607,16381,131071,388111,391711,579583],[],340283044881380306849810517877835678173,129,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x692 : PLift (Dead s692) := ⟨endWheel 33554166 [1572607,3104887,4194271,4636663,6209773,9114487,25161727,33548287] emptyKnown (by decide +kernel)⟩
def s693 : Node := ⟨[73,283,6143,15607,16381,131071,776221,783421],[],664614764177870202571162031896671433,120,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v693 : OMA.SixtyOneDivision.WindowCase := ⟨s693,21662366310,[1572607,4194271,6267367,9114487,10577407,21154813,25161727,27815503,33548287,33554167,36457951,38273023,67108351,99356287,100646911,153064063,169238527,200555743,222524023,229600621,291663583,338477053,397425151,459201241,536866807,676830157,1073733343,1166654431,1224512503,1604445943,1836806143,2147483647,2261391871,2707320631,2707816063,3179401207,3220676611,4294148101,4666617343,4666617727,4898049901,4898908381,5158799641,6441353221,7320285823,7347219871,9333235447,9333235453,9796099801,12354410791,12717604831,12882796543,12882804607,14694439741,19592200063],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h693 : PLift (OMA.SixtyOneDivision.header v693=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b693_0 : PLift (OMA.SixtyOneDivision.piece v693 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b693_1 : PLift (OMA.SixtyOneDivision.piece v693 1 1=true) := ⟨by decide +kernel⟩
lemma x693 : Dead s693 := OMA.SixtyOneDivision.close_halves v693 emptyKnown h693.down b693_0.down b693_1.down
def s694 : Node := ⟨[73,283,6143,15607,16381,131071,391711,776221],[],332307806263653533565416871230509603,119,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x694 : PLift (Dead s694) := ⟨endWheel 25161726 [1572607,4194271,9114487,10577407,21154813] emptyKnown (by decide +kernel)⟩
def s695 : Node := ⟨[73,283,6143,15607,16381,131071,388111,783421],[],332307810198174723680622229186596403,119,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x695 : PLift (Dead s695) := ⟨endWheel 9114486 [1572607,3104887,4194271,6209773,6267367] emptyKnown (by decide +kernel)⟩
def s696 : Node := ⟨[73,6143,12241,16381,499423,579583,3104887,4194271,16777183],[],1461501659964874128021366001288596642105610684477,161,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x696 : PLift (Dead s696) := ⟨endWheel 1604452350 [100278271,100646911,153064063,1186985983,1224512503] emptyKnown (by decide +kernel)⟩
def s697 : Node := ⟨[73,6143,12241,16381,499423,524287,579583,3104887,4194271],[],45671929596166648593982548602920673136820663453,156,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v697 : OMA.SixtyOneDivision.WindowCase := ⟨s697,346599907326,[25161727,33548287,33554167,38273023,63926143,100278271,100646911,153064063,1073733343,1186985983,1224512503,1224734431,1604452351,1813254007,1836806143,2147483647,4898049901,4898908381,4898937727,6417809407,8182546303,9333216877,9796099801,12882804607,19592200063,21662494207,29012064127,29388898303,51342474751,58024128223,58562510263,58777796023,78368798407,137437872127,149331470047,151934205823,156765068191,173299953517,268173696877,313475201023,313532612461,346599907033],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h697 : PLift (OMA.SixtyOneDivision.header v697=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b697_0 : PLift (OMA.SixtyOneDivision.piece v697 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b697_1 : PLift (OMA.SixtyOneDivision.piece v697 1 1=true) := ⟨by decide +kernel⟩
lemma x697 : Dead s697 := OMA.SixtyOneDivision.close_halves v697 emptyKnown h697.down b697_0.down b697_1.down
def s698 : Node := ⟨[73,6143,12241,16381,131071,499423,3104887,4636663,16777183],[],365375423302815448490607988580435698047016030597,159,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v698 : OMA.SixtyOneDivision.WindowCase := ⟨s698,1232018849790,[33548287,38273023,63926143,67108351,100278271,100646911,153064063,536866807,593492863,1224512503,1604452351,1813254007,1836806143,2147483647,3208880221,3220676611,4294148101,4898049901,6417760441,6417809407,6441353221,8182546303,9333216877,9796099801,12882804607,19592200063,29012064127,29388898303,51342474751,51530825767,58024128223,58562510263,58777796023,68718952447,78368798407,86649957997,137412739231,149331470047,173299915993,205368334111,268173696877,274825478461,313475201023,313532612461,357623126911,410664593407,412249747423,464193025783,627065224921,782519928703,821329162333,821473336447,824348508163,1099503239167,1194433031797],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h698 : PLift (OMA.SixtyOneDivision.header v698=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b698_0 : PLift (OMA.SixtyOneDivision.piece v698 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b698_1 : PLift (OMA.SixtyOneDivision.piece v698 1 1=true) := ⟨by decide +kernel⟩
lemma x698 : Dead s698 := OMA.SixtyOneDivision.close_halves v698 emptyKnown h698.down b698_0.down b698_1.down
def s699 : Node := ⟨[73,6143,12241,16381,131071,499423,524287,3104887,4636663],[],11417982658779081270246345319644596522668668133,154,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v699 : OMA.SixtyOneDivision.WindowCase := ⟨s699,824348508162,[25161727,33548287,38273023,63926143,67108351,100278271,100646911,153064063,536866807,593492863,1224512503,1224734431,1604452351,1813254007,1836806143,2147483647,3208880221,3220676611,4294148101,4898049901,4898937727,6417760441,6417809407,6441353221,8182546303,9333216877,9796099801,12882804607,19592200063,29012064127,29388898303,51342474751,51530825767,58024128223,58562510263,58777796023,68718952447,78368798407,86649957997,137412739231,149331470047,173299915993,205368334111,268173696877,274825478461,313475201023,313532612461,357623126911,410664593407,412249747423,464193025783,627065224921,782519928703,821329162333,821473336447],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h699 : PLift (OMA.SixtyOneDivision.header v699=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b699_0 : PLift (OMA.SixtyOneDivision.piece v699 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b699_1 : PLift (OMA.SixtyOneDivision.piece v699 1 1=true) := ⟨by decide +kernel⟩
lemma x699 : Dead s699 := OMA.SixtyOneDivision.close_halves v699 emptyKnown h699.down b699_0.down b699_1.down
def s700 : Node := ⟨[73,6143,12241,16381,131071,499423,579583,6209773,16777183],[],91343860816353771874934371345814138310715972783,157,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v700 : OMA.SixtyOneDivision.WindowCase := ⟨s700,68718952446,[25161727,33548287,38273023,63926143,67108351,100278271,100646911,153064063,536866807,1186985983,1224512503,1604452351,1836806143,2147483647,3208880221,3220676611,4294148101,4898049901,6417760441,6417809407,6441353221,8182546303,9333216877,9796099801,12882804607,19592200063,21662494207,29388898303,51342474751,51530825767,58562510263,58777796023],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h700 : PLift (OMA.SixtyOneDivision.header v700=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b700_0 : PLift (OMA.SixtyOneDivision.piece v700 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b700_1 : PLift (OMA.SixtyOneDivision.piece v700 1 1=true) := ⟨by decide +kernel⟩
lemma x700 : Dead s700 := OMA.SixtyOneDivision.close_halves v700 emptyKnown h700.down b700_0.down b700_1.down
def s701 : Node := ⟨[73,6143,12241,16381,131071,499423,524287,579583,6209773],[],2854495820652589293148540893294354429614932687,152,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x701 : PLift (Dead s701) := ⟨endWheel 536866806 [25161727,33548287,38273023,63926143,67108351,100278271,100646911,153064063] emptyKnown (by decide +kernel)⟩
def s702 : Node := ⟨[73,6143,12241,16381,131071,499423,579583,3104887,16777183],[],45671937763023900180481533776643819743031506077,156,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x702 : PLift (Dead s702) := ⟨endWheel 100278270 [25161727,33548287,38273023,63926143,67108351] emptyKnown (by decide +kernel)⟩
def s703 : Node := ⟨[73,6143,12241,16381,388111,499423,4194271,4636663,16777183],[],1461501815469441433137138486908662620271414280941,161,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v703 : OMA.SixtyOneDivision.WindowCase := ⟨s703,313475201022,[25161727,33548287,33554167,38273023,63926143,100278271,100646911,153064063,198712831,226656823,397425661,593492863,794851327,1073733343,1224512503,1604452351,1836806143,2147483647,4898049901,4898908381,6417809407,8182546303,9333216877,9796099801,12715292581,12717621247,12882804607,19592200063,25430585161,25435242493,29388898303,51342474751,58562510263,58777796023,78368798407,86649957997,137437872127,149331470047,156765068191,173299915993,203444681311,268173696877],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h703 : PLift (OMA.SixtyOneDivision.header v703=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b703_0 : PLift (OMA.SixtyOneDivision.piece v703 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b703_1 : PLift (OMA.SixtyOneDivision.piece v703 1 1=true) := ⟨by decide +kernel⟩
lemma x703 : Dead s703 := OMA.SixtyOneDivision.close_halves v703 emptyKnown h703.down b703_0.down b703_1.down
def s704 : Node := ⟨[73,6143,12241,16381,388111,499423,524287,4194271,4636663],[],45671934455684666529248141710433867187014588749,156,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x704 : PLift (Dead s704) := ⟨endWheel 100278270 [25161727,33548287,33554167,38273023,63926143] emptyKnown (by decide +kernel)⟩
def s705 : Node := ⟨[73,6143,12241,16381,131071,388111,499423,524287,579583],[],178406074980405416293505954990200960974303109,148,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x705 : PLift (Dead s705) := ⟨endWheel 25161726 [3104887,4194271,4636663,6209773,16777183] (addKnown x696.down (addKnown x697 (addKnown x698 (addKnown x699 (addKnown x700 (addKnown x701.down (addKnown x702.down (addKnown x703 (addKnown x704.down emptyKnown))))))))) (by decide +kernel)⟩
def s706 : Node := ⟨[27815503,63926143,99356287,100278271,536866807,2147477503,9796099801],[],51422017417224934359219191882862349327039160301677117713080401,206,58562510263⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x706 : PLift (Dead s706) := ⟨endWheel 70368542818302 [78368798407,911458402303,2507801549023,52574694146047,70368206127103] emptyKnown (by decide +kernel)⟩
def s707 : Node := ⟨[1048573,27815503,63926143,99356287,100278271,536866807,2147483647,9796099801],[],53919893335284124606586660452693643219435696179464956112750859396877,226,58562510263⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x707 : PLift (Dead s707) := ⟨endWheel 70368206127102 [78368798407,911458402303,2507801549023,8796067856383,52574694146047] emptyKnown (by decide +kernel)⟩
def s708 : Node := ⟨[73,283,6143,12241,16381,131071,499423,776221,1048573],[],348449185190091795489732346982164387351921,139,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v708 : OMA.SixtyOneDivision.WindowCase := ⟨s708,58562510262,[10577407,21154813,25161727,27815503,33548287,38273023,63926143,67108351,99356287,100278271,100646911,153064063,169238527,222524023,338477053,397425151,505773637,536866807,612366631,676830157,1224512503,1604452351,1836806143,2023094551,2147477503,2147483647,2707320631,2707816063,3179401207,3208880221,3220676611,4294148101,4898049901,6417760441,6417809407,6441353221,8092378207,8182546303,9333216877,9796099801,12354410791,12717604831,12882804607,16184756383,19592200063,21662366311,21662531017,24708824941,29388898303,32369512831,43317130111,43325063167,51342474751,51530825767,58024071607],[s706,s707]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h708 : PLift (OMA.SixtyOneDivision.header v708=true) := ⟨by decide +kernel⟩
private def trees708 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass708 : PLift (trees708.Evidence v708 0 0) := ⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
lemma x708 : Dead s708 := OMA.SixtyOneDivision.end_tree v708 (addKnown x706.down (addKnown x707.down emptyKnown)) h708.down trees708 pass708.down
def s709 : Node := ⟨[73,283,6143,16381,131071,499423,524287,776221,1566847],[],22300754886991085670471128452089877117849333,145,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v709 : OMA.SixtyOneDivision.WindowCase := ⟨s709,4898937726,[4194271,10577407,16777183,21154813,25161727,27815503,33548287,33554167,38273023,63926143,67108351,99356287,100646911,153064063,169238527,222524023,338477053,397425151,536866807,676830157,1073733343,1224512503,1224734431,1836806143,2147483647,2707320631,2707816063,3179401207,3220676611,4294148101,4898049901,4898908381],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h709 : PLift (OMA.SixtyOneDivision.header v709=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b709_0 : PLift (OMA.SixtyOneDivision.piece v709 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b709_1 : PLift (OMA.SixtyOneDivision.piece v709 1 1=true) := ⟨by decide +kernel⟩
lemma x709 : Dead s709 := OMA.SixtyOneDivision.close_halves v709 emptyKnown h709.down b709_0.down b709_1.down
def s710 : Node := ⟨[12241,16381,524287,33554167,99356287,2147483647,2707816063,8182546303,12882796543],[],55213970774645573231584464397416082357880539820356335696948965748678539,236,19592200063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x710 : PLift (Dead s710) := ⟨endRun 2 (by decide +kernel)⟩
def s711 : Node := ⟨[73,283,6143,12241,16381,131071,499423,524287,776221],[],174224758749040512374365259264007389234299,138,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v711 : OMA.SixtyOneDivision.WindowCase := ⟨s711,19592200062,[1572607,4194271,10577407,16777183,21154813,25161727,27815503,33548287,33554167,38273023,63926143,67108351,99356287,100278271,100646911,153064063,169238527,222524023,229600621,338477053,397425151,459201241,505773637,536866807,676830157,1073733343,1224512503,1224734431,1604452351,1836806143,2023094551,2147483647,2707320631,2707816063,3179401207,3208880221,3220676611,4294148101,4898049901,4898908381,4898937727,6417760441,6417809407,6441353221,7347219871,8092378207,8182546303,9333216877,9796099801,12354410791,12717604831,12882796543,12882804607,14694439741,16184756383],[s710]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h711 : PLift (OMA.SixtyOneDivision.header v711=true) := ⟨by decide +kernel⟩
private def trees711 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass711 : PLift (trees711.Evidence v711 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩
lemma x711 : Dead s711 := OMA.SixtyOneDivision.end_tree v711 (addKnown x710.down emptyKnown) h711.down trees711 pass711.down
def s712 : Node := ⟨[16381,131071,388111,499423,1048573,1566847,1572607,10577407],[],2923003387586990615344590285243963923323141882649,162,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x712 : PLift (Dead s712) := ⟨endWheel 68718952446 [33548287,63926143,67108351,198712831,397425661,536866807,794851327,2147477503,2147483647,4294148101,8182546303,12715292581,12717621247,12882796543,25430585161,25435242493,51333041413] emptyKnown (by decide +kernel)⟩
def s713 : Node := ⟨[73,283,16381,131071,388111,499423,1048573,1566847,1572607],[],5708991531115294998330298787108697877649294213,153,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x713 : PLift (Dead s713) := ⟨endWheel 169238526 [33548287,38273023,63926143,67108351,153064063] emptyKnown (by decide +kernel)⟩
def s714 : Node := ⟨[73,283,6143,16381,499423,1048573,1566847,4194271,6209773],[],11417982084358254214223424540474871727067791791,154,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v714 : OMA.SixtyOneDivision.WindowCase := ⟨s714,58777796022,[25161727,27815503,33548287,33554167,38273023,63926143,100646911,153064063,169238527,222524023,338477053,612366631,676830157,1073733343,1224512503,1836806143,2147477503,2147483647,2707320631,4898049901,4898908381,8182546303,9333216877,9796099801,12882804607,19592200063,21662531017,24708824941,29388898303,43317130111,43325063167,51333041413],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h714 : PLift (OMA.SixtyOneDivision.header v714=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b714_0 : PLift (OMA.SixtyOneDivision.piece v714 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b714_1 : PLift (OMA.SixtyOneDivision.piece v714 1 1=true) := ⟨by decide +kernel⟩
lemma x714 : Dead s714 := OMA.SixtyOneDivision.close_halves v714 emptyKnown h714.down b714_0.down b714_1.down
def s715 : Node := ⟨[6143,16381,499423,1048573,1566847,3104887,4194271,10577407],[],2923003607961839390326835871216782119152829769617,162,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x715 : PLift (Dead s715) := ⟨endWheel 2147483646 [21154813,25161727,33548287,33554167,63926143,100646911,1073733343,2147477503] emptyKnown (by decide +kernel)⟩
def s716 : Node := ⟨[73,283,6143,16381,499423,1048573,1566847,3104887,4194271],[],5708991961534962204324944881431479548775830429,153,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x716 : PLift (Dead s716) := ⟨endWheel 63926142 [25161727,27815503,33548287,33554167,38273023] emptyKnown (by decide +kernel)⟩
def s717 : Node := ⟨[6143,16381,131071,499423,1048573,1566847,6209773,10577407],[],182687739634714632709116725253200876342517160843,158,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x717 : PLift (Dead s717) := ⟨endWheel 100646910 [21154813,25161727,33548287,63926143,67108351] emptyKnown (by decide +kernel)⟩
def s718 : Node := ⟨[73,283,6143,16381,131071,499423,1048573,1566847,6209773],[],356812025207460542752835588817361089004144591,149,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x718 : PLift (Dead s718) := ⟨endWheel 67108350 [25161727,27815503,33548287,38273023,63926143] emptyKnown (by decide +kernel)⟩
def s719 : Node := ⟨[73,283,6143,16381,131071,388111,499423,1048573,1566847],[],22300762349170045138259606786189258385852037,145,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x719 : PLift (Dead s719) := ⟨endWheel 21154812 [1572607,3104887,4194271,6209773,10577407] (addKnown x712.down (addKnown x713.down (addKnown x714 (addKnown x715.down (addKnown x716.down (addKnown x717.down (addKnown x718.down emptyKnown))))))) (by decide +kernel)⟩
def s720 : Node := ⟨[73,283,6143,12241,16381,131071,388111,499423,1048573],[],174224817047350840597349866751343757176811,138,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v720 : OMA.SixtyOneDivision.WindowCase := ⟨s720,4294148100,[1572607,3104887,4194271,6209773,10577407,21154813,25161727,27815503,33548287,33554167,38273023,63926143,67108351,100278271,100646911,153064063,169238527,198712831,222524023,226656823,229600621,338477053,397425661,459201241,505773637,536866807,612366631,676830157,794851327,878683303,1073733343,1224512503,1604452351,1813254007,1836806143,2023094551,2147477503,2147483647,2707320631,2707816063,3208880221,3220676611],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h720 : PLift (OMA.SixtyOneDivision.header v720=true) := ⟨by decide +kernel⟩
private def trees720 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass720 : PLift (trees720.Evidence v720 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩⟩⟩
lemma x720 : Dead s720 := OMA.SixtyOneDivision.end_tree v720 emptyKnown h720.down trees720 pass720.down
def s721 : Node := ⟨[73,283,6143,16381,131071,388111,499423,524287,1566847],[],11150391808447590635466214048150016938585303,144,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x721 : PLift (Dead s721) := ⟨endWheel 27815502 [1572607,3104887,4194271,6209773,10577407,16777183,21154813,25161727] emptyKnown (by decide +kernel)⟩
def s722 : Node := ⟨[73,283,6143,12241,16381,131071,388111,499423,524287],[],87112491600779755118873716555224828809209,137,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x722 : PLift (Dead s722) := ⟨endWheel 16777182 [1572607,3104887,4194271,6209773,10577407] emptyKnown (by decide +kernel)⟩
def s723 : Node := ⟨[73,6143,16381,131071,499423,579583,776221,1566847],[],87112339629446707274412193569940813306159,137,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x723 : PLift (Dead s723) := ⟨endWheel 536866806 [4194271,4636663,25161727,33548287,33554167,38273023,63926143,67108351,99356287,100646911,153064063,397425151] emptyKnown (by decide +kernel)⟩
def s724 : Node := ⟨[73,6143,12241,16381,131071,499423,579583,776221],[],680565587708344939707629182357719353377,130,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x724 : PLift (Dead s724) := ⟨endWheel 67108350 [1572607,4194271,4636663,25161727,33548287,33554167,38273023,63926143] emptyKnown (by decide +kernel)⟩
def s725 : Node := ⟨[73,6143,16381,131071,388111,499423,579583,1566847],[],43556225927827501455100275383715847668469,136,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x725 : PLift (Dead s725) := ⟨endWheel 25161726 [1572607,3104887,4194271,4636663,6209773] emptyKnown (by decide +kernel)⟩
def s726 : Node := ⟨[73,6143,12241,16381,131071,388111,499423,579583],[],340283232238078411811671765636380381307,129,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x726 : PLift (Dead s726) := ⟨endWheel 25161726 [1572607,3104887,4194271,4636663,6209773] emptyKnown (by decide +kernel)⟩
def s727 : Node := ⟨[12241,16381,579583,776221,1048573,4194271,9114487,25161727],[],23384026385444186418013783139071502389604798651357,165,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x727 : PLift (Dead s727) := ⟨endWheel 4861880680470 [291663583,397425151,1186985983,1604452351,2147477503,2147483647,3179401207,4666617343,6417809407,12717604831,37332938623,37332938743,137437872127,151934205823,410664593407,813926709247,3599075966743] emptyKnown (by decide +kernel)⟩
def s728 : Node := ⟨[6143,12241,579583,776221,1048573,4194271,9114487,33548287],[],11692013308883629320753493062316842678938187361951,164,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v728 : OMA.SixtyOneDivision.WindowCase := ⟨s728,824348508162,[99356287,100278271,100646911,291663583,397425151,1186985983,1604452351,2147477503,2147483647,3179401207,4666617343,6417809407,12717604831,12882804607,37332938623,37332938743,51342474751,76293209647,137437872127,151934205823,305172838591,412249747423,813926709247,821329162333],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h728 : PLift (OMA.SixtyOneDivision.header v728=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b728_0 : PLift (OMA.SixtyOneDivision.piece v728 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b728_1 : PLift (OMA.SixtyOneDivision.piece v728 1 1=true) := ⟨by decide +kernel⟩
lemma x728 : Dead s728 := OMA.SixtyOneDivision.close_halves v728 emptyKnown h728.down b728_0.down b728_1.down
def s729 : Node := ⟨[6143,12241,16381,579583,776221,1048573,9114487,33554167],[],45671926988065243742054411980774793429921950501,156,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v729 : OMA.SixtyOneDivision.WindowCase := ⟨s729,1232018849790,[99356287,100278271,100646911,291663583,397425151,1073733343,1186985983,1604452351,2147477503,2147483647,3179401207,4666617343,6417809407,12717604831,12882804607,37332938623,37332938743,51342474751,76293209647,151934205823,305172838591,410664593407,412249747423,813926709247],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h729 : PLift (OMA.SixtyOneDivision.header v729=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b729_0 : PLift (OMA.SixtyOneDivision.piece v729 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b729_1 : PLift (OMA.SixtyOneDivision.piece v729 1 1=true) := ⟨by decide +kernel⟩
lemma x729 : Dead s729 := OMA.SixtyOneDivision.close_halves v729 emptyKnown h729.down b729_0.down b729_1.down
def s730 : Node := ⟨[6143,12241,16381,579583,776221,1048573,4194271,9114487],[],5708991043650685708729717551713212657435726813,153,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x730 : PLift (Dead s730) := ⟨endWheel 1186985982 [99356287,100278271,100646911,291663583,397425151] emptyKnown (by decide +kernel)⟩
def s731 : Node := ⟨[12241,579583,776221,1048573,25161727,33548287,33554167,36457951],[],1532495587947711368953832102621557734952817627851199519,181,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x731 : PLift (Dead s731) := ⟨endWheel 1186985982 [99356287,100278271,397425151,1073733343,1166654431] emptyKnown (by decide +kernel)⟩
def s732 : Node := ⟨[12241,15607,579583,776221,1048573,25161727,33548287,33554167,38273023],[],25108407745596191549352862747050017941297973389276526187209,195,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x732 : PLift (Dead s732) := ⟨endWheel 1604452350 [99356287,100278271,397425151,1073733343,1186985983] emptyKnown (by decide +kernel)⟩
def s733 : Node := ⟨[12241,131071,776221,1048573,4636663,9114487,25161727,33548287],[],11972621424824548832976715334026506763145144273079479,174,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x733 : PLift (Dead s733) := ⟨endWheel 68718952446 [1604452351,2147477503,2147483647,3208880221,4666617343,6417760441,6417809407,37332938743] emptyKnown (by decide +kernel)⟩
def s734 : Node := ⟨[12241,16381,131071,776221,1048573,4636663,9114487,25161727],[],5846006729346596278760569023589437138387441610277,163,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v734 : OMA.SixtyOneDivision.WindowCase := ⟨s734,410664593406,[67108351,99356287,100278271,291663583,397425151,536866807,593492863,1604452351,2147477503,2147483647,3179401207,3208880221,4294148101,4666617343,6417760441,6417809407,12717604831,37332938623,37332938743,51342474751,68718952447,137412739231,205368334111,274825478461],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h734 : PLift (OMA.SixtyOneDivision.header v734=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b734_0 : PLift (OMA.SixtyOneDivision.piece v734 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b734_1 : PLift (OMA.SixtyOneDivision.piece v734 1 1=true) := ⟨by decide +kernel⟩
lemma x734 : Dead s734 := OMA.SixtyOneDivision.close_halves v734 emptyKnown h734.down b734_0.down b734_1.down
def s735 : Node := ⟨[6143,12241,131071,776221,1048573,4636663,9114487,33548287],[],2923003393713682827930529661057241064812467811511,162,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v735 : OMA.SixtyOneDivision.WindowCase := ⟨s735,824348508162,[67108351,99356287,100278271,100646911,291663583,397425151,536866807,593492863,1604452351,2147477503,2147483647,3179401207,3208880221,3220676611,4666617343,6417760441,6417809407,6441353221,12717604831,12882804607,37332938623,37332938743,51342474751,51530825767,68718952447,76293209647,205368334111,305172838591,412249747423,813926709247,821329162333,821473336447],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h735 : PLift (OMA.SixtyOneDivision.header v735=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b735_0 : PLift (OMA.SixtyOneDivision.piece v735 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b735_1 : PLift (OMA.SixtyOneDivision.piece v735 1 1=true) := ⟨by decide +kernel⟩
lemma x735 : Dead s735 := OMA.SixtyOneDivision.close_halves v735 emptyKnown h735.down b735_0.down b735_1.down
def s736 : Node := ⟨[6143,12241,16381,131071,776221,1048573,4636663,9114487],[],1427247793379847930963807671544561004938733093,151,67108351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x736 : PLift (Dead s736) := ⟨endWheel 397425150 [67108351,99356287,100278271,100646911,291663583] emptyKnown (by decide +kernel)⟩
def s737 : Node := ⟨[73,6143,12241,15607,16381,131071,579583,776221,1048573],[],22300754027951451616542279525067063415650789,145,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x737 : PLift (Dead s737) := ⟨endWheel 67108350 [4194271,4636663,9114487,25161727,33548287,33554167,36457951,38273023] (addKnown x727.down (addKnown x728 (addKnown x729 (addKnown x730.down (addKnown x731.down (addKnown x732.down (addKnown x733.down (addKnown x734 (addKnown x735 (addKnown x736.down emptyKnown)))))))))) (by decide +kernel)⟩
def s738 : Node := ⟨[73,15607,16381,776221,1566847,16777183,67108351,1186985983,12882796543],[],100433627772667367686202628805609173475190039166196283015513,197,12882804607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x738 : PLift (Dead s738) := ⟨endWheel 234249893886 [37332942847,51333041413,116048144383,151934205823,173299953517] emptyKnown (by decide +kernel)⟩
def s739 : Node := ⟨[73,15607,16381,776221,1566847,1572607,16777183,67108351,1186985983],[],12259964328669838490586496680505918742840009619100482137,184,12882804607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x739 : PLift (Dead s739) := ⟨endWheel 234249893886 [37332942847,51333041413,116048144383,151934205823,173299953517] emptyKnown (by decide +kernel)⟩
def s740 : Node := ⟨[15607,16381,131071,1566847,16777183,99356287,1186985983,2147483647,7347219871],[],421249166683276525167761736416151454713499223959901400903342627173,219,12882804607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x740 : PLift (Dead s740) := ⟨endWheel 210298230816006 [51333041413,68718952447,151934205823,410736406273,1099503239167,3255110674693,13141258601983,19447578345343] emptyKnown (by decide +kernel)⟩
def s741 : Node := ⟨[73,6143,15607,16381,131071,524287,579583,776221,1566847],[],1427248708017831074705172752579050120265789497,151,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v741 : OMA.SixtyOneDivision.WindowCase := ⟨s741,12882804606,[1572607,4194271,4636663,9114487,16777183,25161727,33548287,33554167,36457951,38273023,67108351,99356287,100646911,153064063,229600621,291663583,397425151,459201241,536866807,593492863,1073733343,1166654431,1186985983,1224512503,1224734431,1836806143,2147483647,3179401207,3220676611,4294148101,4666617343,4666617727,4898049901,4898908381,4898937727,6441353221,7347219871,9333235447,9333235453,9796099801,12717604831,12882796543],[s738,s739,s740]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h741 : PLift (OMA.SixtyOneDivision.header v741=true) := ⟨by decide +kernel⟩
private def trees741 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass741 : PLift (trees741.Evidence v741 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩
lemma x741 : Dead s741 := OMA.SixtyOneDivision.end_tree v741 (addKnown x738.down (addKnown x739.down (addKnown x740.down emptyKnown))) h741.down trees741 pass741.down
def s742 : Node := ⟨[73,6143,12241,15607,16381,131071,524287,579583,776221],[],11150387647834325997028439703634210948595191,144,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x742 : PLift (Dead s742) := ⟨endWheel 397425150 [1572607,4194271,4636663,9114487,16777183,25161727,33548287,33554167,36457951,38273023,67108351,99356287,100278271,100646911,153064063,229600621,291663583] emptyKnown (by decide +kernel)⟩
def s743 : Node := ⟨[1048573,1566847,1572607,33548287,33554167,794851327,1186985983,4666617343],[],3291009114790738627822902230649542476734207059391087313157476763,212,37332938743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x743 : PLift (Dead s743) := ⟨endWheel 19447578345342 [37332938743,151934205823,406963879423,8796067856383,9557232318463] emptyKnown (by decide +kernel)⟩
def s744 : Node := ⟨[73,6143,15607,16381,131071,388111,579583,1048573,1566847],[],1427249185597416737567018708714482739329517833,151,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v744 : OMA.SixtyOneDivision.WindowCase := ⟨s744,37332938742,[1572607,3104887,4194271,4636663,6209773,9114487,25161727,33548287,33554167,36457951,38273023,67108351,100646911,153064063,198712831,226656823,229600621,291663583,397425661,459201241,536866807,593492863,612366631,794851327,1073733343,1166654431,1186985983,1224512503,1813254007,1836806143,2147477503,2147483647,3220676611,4294148101,4666617343,4666617727,4898049901,4898908381,6441353221,7347219871,9333235447,9333235453,9796099801,12715292581,12717621247,12882796543,12882804607,14694439741,19592200063,21662494207,25430585161,25435242493,29012064127,29388898303,37332938623],[s743]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h744 : PLift (OMA.SixtyOneDivision.header v744=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b744_0 : PLift (OMA.SixtyOneDivision.piece v744 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b744_1 : PLift (OMA.SixtyOneDivision.piece v744 1 1=true) := ⟨by decide +kernel⟩
lemma x744 : Dead s744 := OMA.SixtyOneDivision.close_halves v744 (addKnown x743.down emptyKnown) h744.down b744_0.down b744_1.down
def s745 : Node := ⟨[12241,16381,1048573,1572607,4194271,4636663,6209773,9114487],[],93536104921326741922874662880997652277983130059541,167,229600621⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x745 : PLift (Dead s745) := ⟨endWheel 70368542818302 [1604452351,2147477503,2147483647,4666617343,6417809407,12882796543,37332938743,137437872127,203481841663,410664593407,616009033183,6570633494527,8796067856383,9557232318463,26383967320063,35177828993023,52091202431431] emptyKnown (by decide +kernel)⟩
def s746 : Node := ⟨[73,6143,12241,15607,16381,131071,388111,579583,1048573],[],11150391378927220261172836922414239049589799,144,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x746 : PLift (Dead s746) := ⟨endWheel 229600620 [1572607,3104887,4194271,4636663,6209773,9114487,25161727,33548287,33554167,36457951,38273023,67108351,100278271,100646911,153064063,198712831,226656823] (addKnown x745.down emptyKnown) (by decide +kernel)⟩
def s747 : Node := ⟨[73,6143,15607,16381,131071,388111,524287,579583,1566847],[],713625273366101195709597269561384864911508227,150,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x747 : PLift (Dead s747) := ⟨endWheel 33548286 [1572607,3104887,4194271,4636663,6209773,9114487,16777183,25161727] emptyKnown (by decide +kernel)⟩
def s748 : Node := ⟨[73,6143,12241,15607,16381,131071,388111,524287,579583],[],5575201006399759987210736068487166986554381,143,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x748 : PLift (Dead s748) := ⟨endWheel 9114486 [1572607,3104887,4194271,4636663,6209773] emptyKnown (by decide +kernel)⟩
def s749 : Node := ⟨[73,283,6143,15607,16381,131071,776221,1048573,1566847],[],1393798642018134090750945393351926095919863,141,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x749 : PLift (Dead s749) := ⟨endWheel 25161726 [1572607,4194271,9114487,10577407,21154813] emptyKnown (by decide +kernel)⟩
def s750 : Node := ⟨[73,283,6143,12241,15607,16381,131071,776221,1048573],[],10889058840425376188538078421199343228889,134,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x750 : PLift (Dead s750) := ⟨endWheel 25161726 [1572607,4194271,9114487,10577407,21154813] emptyKnown (by decide +kernel)⟩
def s751 : Node := ⟨[73,283,6143,15607,16381,131071,524287,776221,1566847],[],696899985625952096837836667017271355500797,140,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x751 : PLift (Dead s751) := ⟨endWheel 21154812 [1572607,4194271,9114487,10577407,16777183] emptyKnown (by decide +kernel)⟩
def s752 : Node := ⟨[73,283,6143,15607,16381,131071,388111,1048573,1566847],[],696900218819511505222662318539706332363533,140,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x752 : PLift (Dead s752) := ⟨endWheel 10577406 [1572607,3104887,4194271,6209773,9114487] emptyKnown (by decide +kernel)⟩
def s753 : Node := ⟨[73,6143,15607,16381,131071,579583,776221,1566847],[],2722266064231672871357048243765437861831,132,1572607⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x753 : PLift (Dead s753) := ⟨endWheel 33548286 [1572607,4194271,4636663,9114487,25161727] emptyKnown (by decide +kernel)⟩
def s754 : Node := ⟨[73,283,6143,12241,15607,16381,131071,388111],[],5192329417562021942958507248941663,113,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x754 : PLift (Dead s754) := ⟨endWheel 1572606 [391711,499423,524287,579583,776221,783421,1048573,1566847] (addKnown x615 (addKnown x624.down (addKnown x625.down (addKnown x646.down (addKnown x647 (addKnown x676.down (addKnown x677 (addKnown x678.down (addKnown x681 (addKnown x691 (addKnown x692.down (addKnown x693 (addKnown x694.down (addKnown x695.down (addKnown x705.down (addKnown x708 (addKnown x709 (addKnown x711 (addKnown x719.down (addKnown x720 (addKnown x721.down (addKnown x722.down (addKnown x723.down (addKnown x724.down (addKnown x725.down (addKnown x726.down (addKnown x737.down (addKnown x741 (addKnown x742.down (addKnown x744 (addKnown x746.down (addKnown x747.down (addKnown x748.down (addKnown x749.down (addKnown x750.down (addKnown x751.down (addKnown x752.down (addKnown x753.down emptyKnown)))))))))))))))))))))))))))))))))))))) (by decide +kernel)⟩
def s755 : Node := ⟨[127,16381,131071,391711,499423,524287,579583,1572607,57110527],[],374144421352282250135217416392116798985704955611773,169,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x755 : PLift (Dead s755) := ⟨endWheel 6391074846 [802224127,1186985983,2147483647,4261412863,4294148101] emptyKnown (by decide +kernel)⟩
def s756 : Node := ⟨[127,191,131071,391711,524287,579583,1572607,63926143,153064063],[],1496577678425562060446156148423125583739414889499487,171,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v756 : OMA.SixtyOneDivision.WindowCase := ⟨s756,39225550961922,[1186985983,1224512503,2147483647,4261412863,6391074847,8182546303,8522760703,12717556987,12882796543,19592200063,51342344191,68718952447,113357161471,151934205823,313475201023,407529857023,410168594431,607732187143,781433172031,1099503239167,1225798467583,1642955014111,1816232292103,2430942658567,2507801608063,3260238856183,3285910028221,5015603216383,6562659958783,6562697510911,9647822077951,9729775336447,13040855930173,19295644155901,19447578345343,19459550672893,19684913119231,25973328178207,26383967320063,33253868175391,35184036545023,38919101345791],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h756 : PLift (OMA.SixtyOneDivision.header v756=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b756_0 : PLift (OMA.SixtyOneDivision.piece v756 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b756_1 : PLift (OMA.SixtyOneDivision.piece v756 1 1=true) := ⟨by decide +kernel⟩
lemma x756 : Dead s756 := OMA.SixtyOneDivision.close_halves v756 emptyKnown h756.down b756_0.down b756_1.down
def s757 : Node := ⟨[127,191,16381,131071,391711,524287,579583,63926143,229600621],[],23384026276325683164232421796975911630219675700007,165,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v757 : OMA.SixtyOneDivision.WindowCase := ⟨s757,19459550672892,[459201241,802224127,1186985983,2147483647,4261412863,4294148101,6357662671,7347219871,8182546303,8522760703,12717556987,14694439741,17042530303,51342344191,68718952447,113357161471,116637115213,137412739231,151934205823,175414874443,274825478461,406890411007,407529857023,410168594431,607732187143,612899233027,781433172031,813780822013,815059713031,1099503239167,1225798467583,1640364574963,1642955014111,1816232292103,2181439718137,2430942658567,3255123287551,3260238856183,3285910028221,4328802696961,4397207655391,4857254280643,6562659958783,6562697510911,7523553148927,9647822077951,9729775336447,13020493150207,13020493152223,13040855930173,14929550779903,15044351057641,19295644155901,19444017403903,19447578345343],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h757 : PLift (OMA.SixtyOneDivision.header v757=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b757_0 : PLift (OMA.SixtyOneDivision.piece v757 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b757_1 : PLift (OMA.SixtyOneDivision.piece v757 1 1=true) := ⟨by decide +kernel⟩
lemma x757 : Dead s757 := OMA.SixtyOneDivision.close_halves v757 emptyKnown h757.down b757_0.down b757_1.down
def s758 : Node := ⟨[191,16381,131071,391711,524287,579583,1572607,63926143,303792127],[],383123886918835220990317217567065453479748348084701469,179,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x758 : PLift (Dead s758) := ⟨endWheel 12882796542 [802224127,1186985983,2147483647,4294148101,8182546303] emptyKnown (by decide +kernel)⟩
def s759 : Node := ⟨[73,127,191,16381,131071,391711,524287,579583,1572607,63926143],[],11692013189086106019466498300873556934577000855237,164,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x759 : PLift (Dead s759) := ⟨endWheel 4261412862 [802224127,1186985983,1224734431,2147483647,3655073791] emptyKnown (by decide +kernel)⟩
def s760 : Node := ⟨[191,131071,391711,499423,524287,579583,66572383,229600621],[],5846006572716517064057807312988866209419567323443,163,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x760 : PLift (Dead s760) := ⟨endWheel 7347219870 [459201241,802224127,1186985983,2147483647,6104946751] emptyKnown (by decide +kernel)⟩
def s761 : Node := ⟨[73,191,131071,391711,499423,524287,579583,1572607,66572383],[],2923003299089074649282604516601878791864232188713,162,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x761 : PLift (Dead s761) := ⟨endWheel 4898937726 [802224127,1186985983,1224734431,2147483647,3655073791] emptyKnown (by decide +kernel)⟩
def s762 : Node := ⟨[127,391711,499423,579583,536866807,313475201023,6562697510911,26383967320063],[],107839786668602747492336756032444411943365159863654969980160865871753,227,420012640698367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x762 : PLift (Dead s762) := ⟨endRun 2 (by decide +kernel)⟩
def s763 : Node := ⟨[191,499423,524287,12882796543,313475201023,19295644155901,52574560452607,70368206127103],[],3705346855594130545427713270212149994688261174201111891258401789352071461024803,262,420012640698367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x763 : PLift (Dead s763) := ⟨endRun 2 (by decide +kernel)⟩
def s764 : Node := ⟨[127,191,391711,499423,524287,579583,1572607,67108351,153064063],[],5986310718142757114080264464486756673204439917208767,173,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v764 : OMA.SixtyOneDivision.WindowCase := ⟨s764,420012640698366,[536866807,802224127,1186985983,1224512503,2147483647,4261412863,6104946751,6391074847,12882796543,19592200063,51342344191,113357161471,151934205823,313475201023,407529857023,410168594431,612899233027,815059713031,1225798467583,1642955014111,1816232292103,2199006445567,2315656644871,2430942658567,2507801608063,3260238856183,3285910028221,5015603216383,6562697510911,9647822077951,9729775336447,19295644155901,19447578345343,19459550672893,19684913119231,25973328178207,26383967320063,38919101345791,39225550961923,39369826238461,52355685146623,52574560452607,70368206127103,77790313447423,77838202691581,104182225293247,116077733347327,118811999141083,155676405383167,159245402120191,281474439839743,315395819815423,416732086796287,417310573584193,417310573591423],[s762,s763]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h764 : PLift (OMA.SixtyOneDivision.header v764=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b764_0 : PLift (OMA.SixtyOneDivision.piece v764 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b764_1 : PLift (OMA.SixtyOneDivision.piece v764 1 1=true) := ⟨by decide +kernel⟩
lemma x764 : Dead s764 := OMA.SixtyOneDivision.close_halves v764 (addKnown x762.down (addKnown x763.down emptyKnown)) h764.down b764_0.down b764_1.down
def s765 : Node := ⟨[127,191,16381,391711,499423,524287,579583,67108351,229600621],[],93536105174685683937652864225933510550305614238087,167,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v765 : OMA.SixtyOneDivision.WindowCase := ⟨s765,4328802696960,[459201241,536866807,802224127,1186985983,2147483647,4261412863,6104946751,6357662671,7347219871,14694439741,17042530303,51342344191,113357161471,116637115213,151934205823,175414874443,406890411007,407529857023,410168594431,612899233027,813780822013,815059713031,1225798467583,1642955014111,1816232292103,2181439718137,2199006445567,2315656644871,2430942658567,3255123287551,3260238856183,3285910028221],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h765 : PLift (OMA.SixtyOneDivision.header v765=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b765_0 : PLift (OMA.SixtyOneDivision.piece v765 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b765_1 : PLift (OMA.SixtyOneDivision.piece v765 1 1=true) := ⟨by decide +kernel⟩
lemma x765 : Dead s765 := OMA.SixtyOneDivision.close_halves v765 emptyKnown h765.down b765_0.down b765_1.down
def s766 : Node := ⟨[191,16381,391711,499423,524287,579583,1572607,67108351,303792127],[],1532495548812111158953779441885049522211664649104192829,181,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x766 : PLift (Dead s766) := ⟨endWheel 12882796542 [536866807,802224127,1186985983,2147483647,6104946751] emptyKnown (by decide +kernel)⟩
def s767 : Node := ⟨[73,127,191,16381,391711,499423,524287,579583,1572607,67108351],[],46768052791035899869322450234914396318191428844517,166,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x767 : PLift (Dead s767) := ⟨endWheel 3655073790 [536866807,802224127,1186985983,1224734431,2147483647] emptyKnown (by decide +kernel)⟩
def s768 : Node := ⟨[131071,391711,499423,524287,579583,1572607,99356671,153064063],[],47890485976765617355309123302369525820649613914081921,176,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x768 : PLift (Dead s768) := ⟨endWheel 12882796542 [802224127,1186985983,1224512503,2147483647,12717653887] emptyKnown (by decide +kernel)⟩
def s769 : Node := ⟨[16381,131071,391711,499423,524287,579583,99356671,229600621],[],748288845016603611299694516044932310150888173745081,170,459201241⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x769 : PLift (Dead s769) := ⟨endWheel 7347219870 [459201241,802224127,1186985983,2147483647,4294148101] emptyKnown (by decide +kernel)⟩
def s770 : Node := ⟨[73,127,191,16381,131071,391711,499423,524287,579583,1572607],[],91343854468631876109904158943504137656752566757,157,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x770 : PLift (Dead s770) := ⟨endWheel 459201240 [57110527,63926143,66572383,67108351,99356671,153064063,229600621,303792127] (addKnown x755.down (addKnown x756 (addKnown x757 (addKnown x758.down (addKnown x759.down (addKnown x760.down (addKnown x761.down (addKnown x764 (addKnown x765 (addKnown x766.down (addKnown x767.down (addKnown x768.down (addKnown x769.down emptyKnown))))))))))))) (by decide +kernel)⟩
def s771 : Node := ⟨[73,191,16381,391711,499423,579583,3120643,4194271,16777183],[],1461501696949667525389514721213635745730507496431,161,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x771 : PLift (Dead s771) := ⟨endWheel 9333216876 [33548287,33554167,38273023,57110527,63926143,153064063,802224127,1073733343,1186985983,1224512503,2147483647,3655073791,4898049901,4898908381,6104946751,7289822047,8182546303] emptyKnown (by decide +kernel)⟩
def s772 : Node := ⟨[73,191,16381,391711,499423,524287,579583,3120643,4194271],[],45671930751941511151418715802344973183031417359,156,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x772 : PLift (Dead s772) := ⟨endWheel 153064062 [33548287,33554167,38273023,57110527,63926143] emptyKnown (by decide +kernel)⟩
def s773 : Node := ⟨[73,191,16381,131071,391711,499423,3120643,4636663,16777183],[],365375432549014008166100941576619225982372614791,159,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v773 : OMA.SixtyOneDivision.WindowCase := ⟨s773,78368798406,[33548287,38273023,57110527,63926143,67108351,153064063,536866807,593492863,802224127,1224512503,2147483647,3655073791,4294148101,4898049901,6104946751,7289822047,8182546303,9333216877,9796099801,19592200063,43632442627,51342344191,58562361343,68718952447],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h773 : PLift (OMA.SixtyOneDivision.header v773=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b773_0 : PLift (OMA.SixtyOneDivision.piece v773 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b773_1 : PLift (OMA.SixtyOneDivision.piece v773 1 1=true) := ⟨by decide +kernel⟩
lemma x773 : Dead s773 := OMA.SixtyOneDivision.close_halves v773 emptyKnown h773.down b773_0.down b773_1.down
def s774 : Node := ⟨[73,191,16381,131071,391711,499423,524287,3120643,4636663],[],11417982947722803482526271803578763141143551399,154,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x774 : PLift (Dead s774) := ⟨endWheel 153064062 [33548287,38273023,57110527,63926143,67108351] emptyKnown (by decide +kernel)⟩
def s775 : Node := ⟨[73,127,191,6143,16381,391711,499423,4194271,4636663,16777183],[],2923003700155286043948733803864537725380858817357,162,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v775 : OMA.SixtyOneDivision.WindowCase := ⟨s775,9333216876,[25161727,33548287,33554167,38273023,49930303,57110527,63926143,66572383,99356671,100646911,150184063,153064063,227807011,303792127,455614021,593492863,685214791,802224127,911228047,1073733343,1224512503,1836806143,2147483647,3655073791,4261412863,4898049901,4898908381,6104946751,6357662671,7289824351,8182546303,8522758417],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h775 : PLift (OMA.SixtyOneDivision.header v775=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b775_0 : PLift (OMA.SixtyOneDivision.piece v775 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b775_1 : PLift (OMA.SixtyOneDivision.piece v775 1 1=true) := ⟨by decide +kernel⟩
lemma x775 : Dead s775 := OMA.SixtyOneDivision.close_halves v775 emptyKnown h775.down b775_0.down b775_1.down
def s776 : Node := ⟨[73,127,191,6143,16381,391711,499423,524287,4194271,4636663],[],91343871074382061286674276594987781347247289773,157,25161727⟩
def v776 : OMA.SixtyOneDivision.WindowCase := ⟨s776,99356670,[25161727,33548287,33554167,38273023,49930303,57110527,63926143,66572383],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h776 : PLift (OMA.SixtyOneDivision.header v776=true) := ⟨by decide +kernel⟩
private def trees776 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass776 : PLift (trees776.Evidence v776 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x776 : PLift (Dead s776) := ⟨OMA.SixtyOneDivision.end_tree v776 emptyKnown h776.down trees776 pass776.down⟩
def s777 : Node := ⟨[73,127,191,6143,16381,391711,499423,579583,4194271,16777183],[],365375541320794966382059464801565343111935091237,159,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x777 : PLift (Dead s777) := ⟨endWheel 57110526 [25161727,33548287,33554167,38273023,49930303] emptyKnown (by decide +kernel)⟩
def s778 : Node := ⟨[73,127,191,6143,16381,131071,391711,499423,4636663,16777183],[],91343887408098689156328832449388421540571542957,157,25161727⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x778 : PLift (Dead s778) := ⟨endWheel 57110526 [25161727,33292033,33548287,38273023,49930303] emptyKnown (by decide +kernel)⟩
def s779 : Node := ⟨[73,127,191,6143,16381,131071,391711,499423,524287,579583],[],356812158410083138980776028842518135570699493,149,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x779 : PLift (Dead s779) := ⟨endWheel 25161726 [1572607,3120643,4194271,4636663,16777183] (addKnown x770.down (addKnown x771.down (addKnown x772.down (addKnown x773 (addKnown x774.down (addKnown x775 (addKnown x776.down (addKnown x777.down (addKnown x778.down emptyKnown))))))))) (by decide +kernel)⟩
def s780 : Node := ⟨[73,127,191,283,6143,16381,131071,499423,783421,1048573],[],696898395133930153584713692077338586870017,140,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v780 : OMA.SixtyOneDivision.WindowCase := ⟨s780,8522760702,[10577407,21154813,25161727,27815503,33292033,33548287,38273023,49930303,55350271,57110527,63926143,66572383,67108351,99356671,100646911,150184063,153064063,169238527,222524023,227807011,294428671,303792127,338477053,442802167,455614021,536866807,612366631,676830157,685214791,911228047,1177499041,1177714687,1224512503,1836806143,2147477503,2147483647,2354998081,2656380631,2707320631,2707816063,3204439087,3220676611,3541768771,3655073791,4261412863,4294148101,4709996167,4710858751,4898049901,6104946751,6357662671,6441353221,7289824351,7320285823,8182546303],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h780 : PLift (OMA.SixtyOneDivision.header v780=true) := ⟨by decide +kernel⟩
private def trees780 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass780 : PLift (trees780.Evidence v780 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩
lemma x780 : Dead s780 := OMA.SixtyOneDivision.end_tree v780 emptyKnown h780.down trees780 pass780.down
def s781 : Node := ⟨[73,191,16381,499423,524287,783421,1572607,4194271,4600447],[],365375415365958433169272911343187602264812205009,159,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v781 : OMA.SixtyOneDivision.WindowCase := ⟨s781,410168594430,[63926143,147214303,153064063,229600621,459201241,671665261,1224512503,1224734431,2147483647,3655073791,4898937727,6104946751,7320285823,7347219871,8182546303,9333216877,12882796543,14694439741,19592200063,21493288237,21493288351,42986576473,56235864127,117124573183,137437872127,149331470047,174771824047,175414874443,313475201023,313532612461,349543648093,392252512423],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h781 : PLift (OMA.SixtyOneDivision.header v781=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b781_0 : PLift (OMA.SixtyOneDivision.piece v781 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b781_1 : PLift (OMA.SixtyOneDivision.piece v781 1 1=true) := ⟨by decide +kernel⟩
lemma x781 : Dead s781 := OMA.SixtyOneDivision.close_halves v781 emptyKnown h781.down b781_0.down b781_1.down
def s782 : Node := ⟨[73,127,191,283,16381,499423,1572607,4194271,6267367,16777183],[],730750829422976775308037759505952470352366409361,160,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v782 : OMA.SixtyOneDivision.WindowCase := ⟨s782,313532612460,[99356671,153064063,169238527,200555743,229600621,294428671,303792127,338477053,459201241,676830157,1177499041,1177714687,1224512503,1604445943,2147483647,2354998081,2707320631,3541768771,3655073791,4261412863,4709996167,4710858751,6104946751,6357662671,6391074847,7347219871,9421717471,12717653887,12882796543,14694439741,17042530303,18843434941,19592200063,24708824941,25435307773,37686869881,43317130111,43325063167,58024295863,58562277247,85973172223,113514550537,116027343763,116637115213,117124553911,137437872127,153224587651,175414874443,197670599527,226714714111,234249107821,301439754751,301492588021,301494960127,313475201023],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h782 : PLift (OMA.SixtyOneDivision.header v782=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b782_0 : PLift (OMA.SixtyOneDivision.piece v782 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b782_1 : PLift (OMA.SixtyOneDivision.piece v782 1 1=true) := ⟨by decide +kernel⟩
lemma x782 : Dead s782 := OMA.SixtyOneDivision.close_halves v782 emptyKnown h782.down b782_0.down b782_1.down
def s783 : Node := ⟨[191,499423,524287,1572607,33548287,33554167,338477053,1604445943,4261412863],[],52656145834716166535449821848501586356564524059108812017768226797,216,153224587651⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x783 : PLift (Dead s783) := ⟨endRun 2 (by decide +kernel)⟩
def s784 : Node := ⟨[73,127,191,283,499423,524287,1572607,4194271,6267367,33548287],[],46768054476617250512270511491312340476789722543483,166,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v784 : OMA.SixtyOneDivision.WindowCase := ⟨s784,153224587650,[33554167,38273023,55350271,57110527,63926143,99356671,169238527,200555743,229600621,294428671,303792127,338477053,442802167,459201241,1073733343,1177714687,1224734431,1604445943,2147483647,3655073791,4261412863,4710858751,4898049901,4898908381,4898937727,6104946751,6391074847,7347219871,8182546303,8522758417,9333216877,9421717471,9796099801,12717653887,12882796543,14694439741,18843434941,21662531017,24708824941,25435307773,37686798133,37686869881,43325063167,43632442627,58024295863,58562277247,78368798407,85973172223,86649961063,113514550537,116637115213,117124553911,125313013543,137437872127,149331470047],[s783]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h784 : PLift (OMA.SixtyOneDivision.header v784=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b784_0 : PLift (OMA.SixtyOneDivision.piece v784 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b784_1 : PLift (OMA.SixtyOneDivision.piece v784 1 1=true) := ⟨by decide +kernel⟩
lemma x784 : Dead s784 := OMA.SixtyOneDivision.close_halves v784 (addKnown x783.down emptyKnown) h784.down b784_0.down b784_1.down
def s785 : Node := ⟨[191,524287,6267367,38273023,63926143,1073733343,2147483647,2354998081,12882796543],[],27606985387266646286452531241193519485782812082919034799912894629144121,235,58024295863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x785 : PLift (Dead s785) := ⟨endWheel 20066086682622 [410168594431,781433172031,1205759017471,3281329096207,6562697510911] emptyKnown (by decide +kernel)⟩
def s786 : Node := ⟨[191,524287,1572607,33554167,63926143,66572383,200555743,338477053],[],392318858465483602634983406645606651162231446190452730011,189,58024295863⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x786 : PLift (Dead s786) := ⟨endWheel 6562697510910 [153224587651,203445202447,410168594431,781433172031,6562658198527] emptyKnown (by decide +kernel)⟩
def s787 : Node := ⟨[73,127,191,283,16381,499423,524287,1572607,4194271,6267367],[],22835964780600189232955567857732570648101718129,155,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v787 : OMA.SixtyOneDivision.WindowCase := ⟨s787,58024295862,[33554167,38273023,55350271,57110527,63926143,66572383,99356671,153064063,169238527,200555743,229600621,294428671,303792127,338477053,442802167,459201241,676830157,1073733343,1177499041,1177714687,1224512503,1224734431,1604445943,2147483647,2354998081,2707320631,3541768771,3655073791,4261412863,4709996167,4710858751,4898908381,4898937727,6104946751,6357662671,6391074847,7347219871,8182546303,8522758417,9333216877,9421717471,12717653887,12882796543,14694439741,17042530303,18843434941,19592200063,21662531017,24708824941,25435307773,37686798133,37686869881,43317130111,43325063167,43632442627],[s785,s786]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h787 : PLift (OMA.SixtyOneDivision.header v787=true) := ⟨by decide +kernel⟩
private def trees787 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass787 : PLift (trees787.Evidence v787 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩
lemma x787 : Dead s787 := OMA.SixtyOneDivision.end_tree v787 (addKnown x785.down (addKnown x786.down emptyKnown)) h787.down trees787 pass787.down
def s788 : Node := ⟨[127,191,499423,783421,1572607,4194271,16777183,21154813,33548287],[],191561943117474410274865877122106066756329986435922327,178,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x788 : PLift (Dead s788) := ⟨endWheel 12882796542 [2147483647,2707816063,4261412863,6104946751,6391074847] emptyKnown (by decide +kernel)⟩
def s789 : Node := ⟨[127,191,16381,499423,783421,1572607,4194271,16777183,21154813],[],93536107825933059256127680472544529010838660936901,167,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x789 : PLift (Dead s789) := ⟨endWheel 8522758416 [33554167,63926143,66572383,99356671,1073733343,2147483647,2707816063,4261412863,6104946751,6357662671,6391074847,8182546303] emptyKnown (by decide +kernel)⟩
def s790 : Node := ⟨[127,191,499423,783421,1572607,4194271,10577407,16777183,33548287],[],95780976086358014583359269246790532502030251595097053,177,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x790 : PLift (Dead s790) := ⟨endWheel 4261412862 [33554167,63926143,99356671,1073733343,2147483647] emptyKnown (by decide +kernel)⟩
def s791 : Node := ⟨[127,191,16381,499423,783421,1572607,4194271,10577407,16777183],[],46768056123718943887954940576598611813347058566039,166,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x791 : PLift (Dead s791) := ⟨endWheel 2147483646 [33554167,63926143,66572383,99356671,1073733343] emptyKnown (by decide +kernel)⟩
def s792 : Node := ⟨[127,191,499423,524287,783421,1572607,4194271,21154813,33548287],[],5986311079233701279873898145994927957898294344082103,173,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x792 : PLift (Dead s792) := ⟨endWheel 2707816062 [33554167,63926143,99356671,1073733343,2147483647] emptyKnown (by decide +kernel)⟩
def s793 : Node := ⟨[127,191,16381,499423,524287,783421,1572607,4194271,21154813],[],2923003543785328313949809882380668642733739569189,162,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x793 : PLift (Dead s793) := ⟨endWheel 2147483646 [33554167,63926143,66572383,99356671,1073733343] emptyKnown (by decide +kernel)⟩
def s794 : Node := ⟨[127,191,499423,524287,783421,1572607,4194271,10577407,33548287],[],2993155681105009368489673218417660933536454511942717,172,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x794 : PLift (Dead s794) := ⟨endWheel 4261412862 [33554167,63926143,99356671,1073733343,2147483647] emptyKnown (by decide +kernel)⟩
def s795 : Node := ⟨[127,191,16381,499423,524287,783421,1572607,4194271,10577407],[],1461501840978681220451862027736310463549470092471,161,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x795 : PLift (Dead s795) := ⟨endWheel 2147483646 [33554167,63926143,66572383,99356671,1073733343] emptyKnown (by decide +kernel)⟩
def s796 : Node := ⟨[73,127,191,283,499423,783421,1572607,4194271,16777183,33548287],[],187072236604686784131273301988799864745626500682361,168,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x796 : PLift (Dead s796) := ⟨endWheel 99356670 [33554167,38273023,55350271,57110527,63926143] emptyKnown (by decide +kernel)⟩
def s797 : Node := ⟨[73,127,191,283,16381,499423,783421,1572607,4194271,16777183],[],91343868252390180483861604018068957869536161643,157,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x797 : PLift (Dead s797) := ⟨endWheel 66572382 [33554167,38273023,55350271,57110527,63926143] emptyKnown (by decide +kernel)⟩
def s798 : Node := ⟨[73,127,191,283,499423,524287,783421,1572607,4194271,33548287],[],5846007742346341456240471697769638364670057015129,163,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x798 : PLift (Dead s798) := ⟨endWheel 99356670 [33554167,38273023,55350271,57110527,63926143] emptyKnown (by decide +kernel)⟩
def s799 : Node := ⟨[73,127,191,283,16381,499423,524287,783421,1572607,4194271],[],2854496053028740912901906642242700679520841227,152,33554167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x799 : PLift (Dead s799) := ⟨endWheel 66572382 [33554167,38273023,55350271,57110527,63926143] emptyKnown (by decide +kernel)⟩
def s800 : Node := ⟨[73,127,191,283,16381,499423,524287,783421,1572607,4194271],[],2854496053028740912901906642242700679520841227,152,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x800 : PLift (Dead s800) := ⟨endWheel 33554166 [6267367,10577407,16777183,21154813,33548287] (addKnown x782 (addKnown x784 (addKnown x787 (addKnown x788.down (addKnown x789.down (addKnown x790.down (addKnown x791.down (addKnown x792.down (addKnown x793.down (addKnown x794.down (addKnown x795.down (addKnown x796.down (addKnown x797.down (addKnown x798.down (addKnown x799.down emptyKnown))))))))))))))) (by decide +kernel)⟩
def s801 : Node := ⟨[73,191,16381,131071,499423,524287,783421,1572607,4600447],[],11417984452466599748545043885495940108889292209,154,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v801 : OMA.SixtyOneDivision.WindowCase := ⟨s801,149331470046,[6267367,16777183,33548287,38273023,57110527,63926143,67108351,147214303,153064063,200555743,229600621,459201241,536866807,671665261,1224512503,1224734431,1604445943,2147483647,3655073791,4294148101,4898049901,4898937727,6104946751,7320285823,7347219871,8182546303,9333216877,9796099801,12882796543,14694439741,19592200063,21493288237,21493288351,42986576473,43632442627,56235864127,58562277247,68718952447,78368798407,117124553911,117124573183,137412739231],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h801 : PLift (OMA.SixtyOneDivision.header v801=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b801_0 : PLift (OMA.SixtyOneDivision.piece v801 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b801_1 : PLift (OMA.SixtyOneDivision.piece v801 1 1=true) := ⟨by decide +kernel⟩
lemma x801 : Dead s801 := OMA.SixtyOneDivision.close_halves v801 emptyKnown h801.down b801_0.down b801_1.down
def s802 : Node := ⟨[73,127,191,283,16381,131071,499423,524287,783421,1572607],[],89203022924968391454668953318799147877062827,147,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x802 : PLift (Dead s802) := ⟨endWheel 294428670 [6267367,10577407,16777183,21154813,33292033,33548287,38273023,55350271,57110527,63926143,66572383,67108351,99356671,153064063,169238527,200555743,229600621] emptyKnown (by decide +kernel)⟩
def s803 : Node := ⟨[73,191,283,16381,499423,524287,783421,3120643,4194271],[],44601514897666961592928950281100200573420449,146,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x803 : PLift (Dead s803) := ⟨endWheel 33554166 [6267367,10577407,16777183,21154813,33548287] emptyKnown (by decide +kernel)⟩
def s804 : Node := ⟨[73,191,283,16381,131071,499423,524287,783421,3120643],[],1393797672861888591115545572113505395659649,141,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x804 : PLift (Dead s804) := ⟨endWheel 38273022 [6267367,10577407,16777183,21154813,33548287] emptyKnown (by decide +kernel)⟩
def s805 : Node := ⟨[73,191,6143,16381,499423,524287,783421,4194271,4600447],[],1427248623841228390156500317231960331292396241,151,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x805 : PLift (Dead s805) := ⟨endWheel 38273022 [6267367,16777183,25161727,33548287,33554167] emptyKnown (by decide +kernel)⟩
def s806 : Node := ⟨[73,127,191,283,6143,16381,499423,524287,783421,4194271],[],11150382297519695275397103347051685687712523,144,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x806 : PLift (Dead s806) := ⟨endWheel 27815502 [6267367,10577407,16777183,21154813,25161727] emptyKnown (by decide +kernel)⟩
def s807 : Node := ⟨[73,127,191,283,6143,16381,131071,499423,524287,783421],[],348449529874966109591291009284190624490923,139,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x807 : PLift (Dead s807) := ⟨endWheel 27815502 [6267367,10577407,16777183,21154813,25161727] emptyKnown (by decide +kernel)⟩
def s808 : Node := ⟨[73,127,191,283,6143,16381,131071,499423,524287,783421],[],348449529874966109591291009284190624490923,139,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x808 : PLift (Dead s808) := ⟨endWheel 6267366 [1048573,1572607,3120643,4194271,4600447] (addKnown x780 (addKnown x781 (addKnown x800.down (addKnown x801 (addKnown x802.down (addKnown x803.down (addKnown x804.down (addKnown x805.down (addKnown x806.down (addKnown x807.down emptyKnown)))))))))) (by decide +kernel)⟩
def s809 : Node := ⟨[127,283,6143,16381,391711,499423,892351,1048573,4194271],[],713623897669675494989667287634846548739480979,150,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v809 : OMA.SixtyOneDivision.WindowCase := ⟨s809,2411518001790,[25161727,27815503,33548287,33554167,49930303,63926143,66572383,100646911,114220927,222524023,294428671,802224127,1073733343,1177499041,1177714687,2147477503,2147483647,2354998081,4261412863,4709996167,4710858751,8182546303,8522758417,9421717471,12682296961,12882804607,17042530303,18843434941,32324522623,37686869881,51342344191,58481114623,64143974581,128287949161,137437872127,227864606503,256575898321,272729643007,301439754751,301492588021,301494960127,407529857023,412249747423,467763255391,616007852287,815059713031,824348508163,904337629471,911458398847,911458402303,1082200658047,1205759017471,1642955014111,1648697065471,1856775389311],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h809 : PLift (OMA.SixtyOneDivision.header v809=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b809_0 : PLift (OMA.SixtyOneDivision.piece v809 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b809_1 : PLift (OMA.SixtyOneDivision.piece v809 1 1=true) := ⟨by decide +kernel⟩
lemma x809 : Dead s809 := OMA.SixtyOneDivision.close_halves v809 emptyKnown h809.down b809_0.down b809_1.down
def s810 : Node := ⟨[6143,16381,131071,391711,499423,892351,1048573,4600447],[],2854495650766601271600453496466903684335835593,152,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v810 : OMA.SixtyOneDivision.WindowCase := ⟨s810,616007852286,[25161727,33548287,63926143,67108351,100646911,114220927,147214303,536866807,802224127,2147477503,2147483647,3220676611,4294148101,6441353221,8182546303,12882804607,51342344191,51530825767,58481114623,68718952447,137412739231,274825478461,412249747423,467763255391],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h810 : PLift (OMA.SixtyOneDivision.header v810=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b810_0 : PLift (OMA.SixtyOneDivision.piece v810 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b810_1 : PLift (OMA.SixtyOneDivision.piece v810 1 1=true) := ⟨by decide +kernel⟩
lemma x810 : Dead s810 := OMA.SixtyOneDivision.close_halves v810 emptyKnown h810.down b810_0.down b810_1.down
def s811 : Node := ⟨[127,283,6143,16381,131071,391711,499423,892351,1048573],[],22300752119131557499215163030139676713744179,145,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x811 : PLift (Dead s811) := ⟨endWheel 63926142 [25161727,27815503,33292033,33548287,49930303] emptyKnown (by decide +kernel)⟩
def s812 : Node := ⟨[16381,391711,499423,892351,1572607,4194271,4600447,16777183],[],374144461332180242257546850953002235262380629580547,169,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x812 : PLift (Dead s812) := ⟨endWheel 802224126 [33548287,33554167,63926143,114220927,147214303] emptyKnown (by decide +kernel)⟩
def s813 : Node := ⟨[16381,391711,499423,524287,892351,1572607,4194271,4600447],[],11692015113530369351784650965874109075344040363683,164,21154813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x813 : PLift (Dead s813) := ⟨endWheel 802224126 [33548287,33554167,63926143,114220927,147214303] emptyKnown (by decide +kernel)⟩
def s814 : Node := ⟨[73,127,191,283,6143,16381,131071,391711,499423,524287],[],174224987327187871851934263362508272959193,138,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x814 : PLift (Dead s814) := ⟨endWheel 21154812 [892351,1048573,1572607,3120643,4194271,4600447,10577407,16777183] (addKnown x809 (addKnown x810 (addKnown x811.down (addKnown x812.down (addKnown x813.down emptyKnown))))) (by decide +kernel)⟩
def s815 : Node := ⟨[127,6143,16381,131071,499423,579583,783421,892351],[],87112300699773744437681515686513697613353,137,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v815 : OMA.SixtyOneDivision.WindowCase := ⟨s815,412249747422,[6267367,25161727,33292033,33548287,49930303,63926143,66572383,67108351,100646911,114220927,200555743,536866807,1186985983,1604445943,2147483647,3220676611,4261412863,4294148101,6441353221,8182546303,8522760703,12682296961,12882804607,17042530303,51530825767,58481114623,68718952447,137412739231,151934205823,274825478461,409025929723,410738229247],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h815 : PLift (OMA.SixtyOneDivision.header v815=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b815_0 : PLift (OMA.SixtyOneDivision.piece v815 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b815_1 : PLift (OMA.SixtyOneDivision.piece v815 1 1=true) := ⟨by decide +kernel⟩
lemma x815 : Dead s815 := OMA.SixtyOneDivision.close_halves v815 emptyKnown h815.down b815_0.down b815_1.down
def s816 : Node := ⟨[191,4636663,63926143,66572383,200555743,2147483647,7347219871,137437872127],[],421249166679400941179379461232818206859655583117366265901572618473,219,203445202447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x816 : PLift (Dead s816) := ⟨endRun 2 (by decide +kernel)⟩
def s817 : Node := ⟨[191,4194271,4636663,63926143,66572383,200555743,2147483647,7347219871],[],12855504354323301891361630890512525762974296563319339387819529,204,203445202447⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x817 : PLift (Dead s817) := ⟨endWheel 156901977755646 [203445202447,781433172031,820332299263,906857096191,155432134669507] emptyKnown (by decide +kernel)⟩
def s818 : Node := ⟨[73,127,191,16381,499423,783421,1572607,4194271,4636663],[],89202998651113740581519714784253199307502681,147,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v818 : OMA.SixtyOneDivision.WindowCase := ⟨s818,203445202446,[6267367,33548287,33554167,38273023,57110527,63926143,66572383,99356671,153064063,200555743,229600621,303792127,459201241,593492863,1073733343,1224512503,1604445943,2147483647,3655073791,4261412863,4898049901,4898908381,6104946751,6357662671,6391074847,7320285823,7347219871,8182546303,8522758417,9333216877,9796099801,12717653887,12882796543,14694439741,17042530303,19592200063,25435307773,43632442627,58024295863,58104768727,58562277247,75373593727,78368798407,86649957997,116027343763,116637115213,117124553911,117124573183,137437872127,149331470047,153224587651,156765068191,173299915993,174771824047,175414874443],[s816,s817]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h818 : PLift (OMA.SixtyOneDivision.header v818=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b818_0 : PLift (OMA.SixtyOneDivision.piece v818 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b818_1 : PLift (OMA.SixtyOneDivision.piece v818 1 1=true) := ⟨by decide +kernel⟩
lemma x818 : Dead s818 := OMA.SixtyOneDivision.close_halves v818 (addKnown x816.down (addKnown x817.down emptyKnown)) h818.down b818_0.down b818_1.down
def s819 : Node := ⟨[73,127,191,16381,499423,579583,783421,1572607,4194271],[],11150377236216747930021858576696607455456721,144,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x819 : PLift (Dead s819) := ⟨endWheel 63926142 [6267367,33548287,33554167,38273023,57110527] emptyKnown (by decide +kernel)⟩
def s820 : Node := ⟨[73,127,191,16381,131071,499423,783421,1572607,4636663],[],2787594372466664431497242437717269839367481,142,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x820 : PLift (Dead s820) := ⟨endWheel 63926142 [6267367,33292033,33548287,38273023,57110527] emptyKnown (by decide +kernel)⟩
def s821 : Node := ⟨[73,191,16381,499423,783421,3120643,4194271,4636663],[],1393797293582790031500055696689478078334347,141,6267367⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x821 : PLift (Dead s821) := ⟨endWheel 63926142 [6267367,33548287,33554167,38273023,57110527] emptyKnown (by decide +kernel)⟩
def s822 : Node := ⟨[73,127,191,6143,16381,131071,499423,579583,783421],[],1361131223763906039993896317947826007729,131,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x822 : PLift (Dead s822) := ⟨endWheel 6267366 [892351,1572607,3120643,4194271,4636663] (addKnown x815 (addKnown x818 (addKnown x819.down (addKnown x820.down (addKnown x821.down emptyKnown))))) (by decide +kernel)⟩
def s823 : Node := ⟨[73,127,191,6143,16381,131071,391711,499423,579583],[],680566480591895543816222849016889862939,130,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x823 : PLift (Dead s823) := ⟨endWheel 25161726 [892351,1572607,3120643,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s824 : Node := ⟨[73,127,191,283,6143,16381,131071,499423,783421],[],664616002065597868326491042662111829,120,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x824 : PLift (Dead s824) := ⟨endWheel 6267366 [892351,1572607,3120643,4194271,4600447] emptyKnown (by decide +kernel)⟩
def s825 : Node := ⟨[73,127,191,283,6143,16381,131071,391711,499423],[],332308425208307419127184659094176039,119,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x825 : PLift (Dead s825) := ⟨endWheel 10577406 [892351,1572607,3120643,4194271,4600447] emptyKnown (by decide +kernel)⟩
def s826 : Node := ⟨[127,6143,15607,16381,524287,579583,783421,892351,4194271],[],45671927357086579038615420352550512269293805199,156,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x826 : PLift (Dead s826) := ⟨endWheel 12882804606 [49930303,66572383,100646911,114220927,1186985983,2147483647,4261412863,12682296961] emptyKnown (by decide +kernel)⟩
def s827 : Node := ⟨[15607,524287,4636663,33548287,114220927,4261412863,12882804607,410738229247,1099503239167],[],926336713898762564920737304605655670498031551206488065146640310729346171554479,260,4328802696961⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x827 : PLift (Dead s827) := ⟨endWheel 281474439839742 [9262643128447,13143623335903,37050572513791,140711445970951,268077114987007] emptyKnown (by decide +kernel)⟩
def s828 : Node := ⟨[15607,524287,783421,4636663,33548287,114220927,4261412863,412249747423,1099503239167],[],56539106072923024535634672375725499501829480447882987277959345735833389933,246,4328802696961⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x828 : PLift (Dead s828) := ⟨endWheel 268077114987006 [9262643128447,26287246671871,37050572513791,100162367873023,140711445970951] emptyKnown (by decide +kernel)⟩
def s829 : Node := ⟨[127,6143,15607,16381,131071,524287,579583,783421,892351],[],1427248070194008684982530161028972184593844399,151,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v829 : OMA.SixtyOneDivision.WindowCase := ⟨s829,4328802696960,[4636663,6267367,16777183,25161727,33292033,33548287,49930303,66572383,67108351,100646911,114220927,200555743,536866807,593492863,1186985983,1604445943,2147483647,3220676611,4261412863,4294148101,6441353221,8522760703,12682296961,12882804607,17042530303,51530825767,58481114623,68718952447,75373593727,137412739231,151934205823,274825478461,409025929723,410738229247,412249747423,467763255391,607732187143,779262254527,824348508163,935696057473,1082200658047,1099503239167,1558524477841,1648697065471,1648986424831,1856775389311,2078355098551,2094720068113,2181439718137,2199006445567,2430942658567,3221303428093,3297972849151,3742106010373,4188704921671],[s827,s828]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h829 : PLift (OMA.SixtyOneDivision.header v829=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b829_0 : PLift (OMA.SixtyOneDivision.piece v829 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b829_1 : PLift (OMA.SixtyOneDivision.piece v829 1 1=true) := ⟨by decide +kernel⟩
lemma x829 : Dead s829 := OMA.SixtyOneDivision.close_halves v829 (addKnown x827.down (addKnown x828.down emptyKnown)) h829.down b829_0.down b829_1.down
def s830 : Node := ⟨[73,191,15607,16381,131071,579583,783421,1048573,3120643],[],178405981390950268677622772935769248455604639,148,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v830 : OMA.SixtyOneDivision.WindowCase := ⟨s830,137412739230,[9114487,33548287,36457951,38273023,47694991,57110527,67108351,153064063,291663583,536866807,612366631,1166654431,1186985983,1224512503,1526239711,2147477503,2147483647,3052479487,3204439087,3655073791,4294148101,4666617343,4666617727,4898049901,6963468067,7289822047,7320285823,9333235447,9333235453,9796099801,19592200063,21662494207,27853874743,37332938623,37332938743,37332942847,43632442627,68718952447,78368798407,97679341567,113357161471,117124573183],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h830 : PLift (OMA.SixtyOneDivision.header v830=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b830_0 : PLift (OMA.SixtyOneDivision.piece v830 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b830_1 : PLift (OMA.SixtyOneDivision.piece v830 1 1=true) := ⟨by decide +kernel⟩
lemma x830 : Dead s830 := OMA.SixtyOneDivision.close_halves v830 emptyKnown h830.down b830_0.down b830_1.down
def s831 : Node := ⟨[73,127,191,6143,15607,579583,1048573,4194271,6267367,33548287],[],23384026282877477095069826715198489102160320318437,165,100646911⟩
def v831 : OMA.SixtyOneDivision.WindowCase := ⟨s831,4898049900,[303792127,612366631,685214791,911228047,1186985983,1836806143,2147477503,2147483647,3052479487,3204439087,3655073791,4261412863],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h831 : PLift (OMA.SixtyOneDivision.header v831=true) := ⟨by decide +kernel⟩
private def trees831 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass831 : PLift (trees831.Evidence v831 0 0) := ⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x831 : PLift (Dead s831) := ⟨OMA.SixtyOneDivision.end_tree v831 emptyKnown h831.down trees831 pass831.down⟩
def s832 : Node := ⟨[73,127,191,6143,15607,16381,579583,1048573,6267367,33554167],[],91343852667967278311505496759980987518247657287,157,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v832 : OMA.SixtyOneDivision.WindowCase := ⟨s832,346599907032,[303792127,612366631,685214791,911228047,1073733343,1186985983,1836806143,2147477503,2147483647,3052479487,3204439087,3655073791,4261412863,4898908381,6357662671,8522758417,17042530303,21662494207,29388898303,37332942847,58562277247,74082558463,113357161471,116027343763,151934205823,156765068191,173299953517,195358687231,268173696877,272729643007,305174018047,313532612461],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h832 : PLift (OMA.SixtyOneDivision.header v832=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b832_0 : PLift (OMA.SixtyOneDivision.piece v832 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b832_1 : PLift (OMA.SixtyOneDivision.piece v832 1 1=true) := ⟨by decide +kernel⟩
lemma x832 : Dead s832 := OMA.SixtyOneDivision.close_halves v832 emptyKnown h832.down b832_0.down b832_1.down
def s833 : Node := ⟨[127,191,6143,16381,579583,1048573,4194271,6267367,36457951],[],365375411539160221569754445505936911349126634271,159,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v833 : OMA.SixtyOneDivision.WindowCase := ⟨s833,3255123287550,[200555743,1166654431,1186985983,1604445943,2147477503,2147483647,3204439087,4261412863,4666617727,6357662671,9260319553,9333235447,9333235453,17042530303,113357161471,137437872127,151934205823,153224587651,272729643007,298663534591,305174018047,406890411007,813780822013,820332299263,891323985283,895844771971,1185320902783,1194654137983,1220696072191,1640672812291,1648697065471,2389308274687],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h833 : PLift (OMA.SixtyOneDivision.header v833=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b833_0 : PLift (OMA.SixtyOneDivision.piece v833 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b833_1 : PLift (OMA.SixtyOneDivision.piece v833 1 1=true) := ⟨by decide +kernel⟩
lemma x833 : Dead s833 := OMA.SixtyOneDivision.close_halves v833 emptyKnown h833.down b833_0.down b833_1.down
def s834 : Node := ⟨[127,191,6143,15607,16381,579583,1048573,4194271,6267367,38273023],[],5986310750444563501684035257832112931587735689409481,173,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x834 : PLift (Dead s834) := ⟨endWheel 272729643006 [150184063,200555743,1186985983,1604445943,2147477503,2147483647,3052479487,3204439087,4261412863,6357662671,17042530303,19223560063,113357161471,137437872127,151934205823,153224587651,195358687231] emptyKnown (by decide +kernel)⟩
def s835 : Node := ⟨[73,127,6143,16381,579583,1048573,4194271,6267367,47694991],[],182687706950162257910124108074509609130815451833,158,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v835 : OMA.SixtyOneDivision.WindowCase := ⟨s835,233274378750,[100646911,153064063,200555743,227807011,303792127,455614021,612366631,911228047,1186985983,1224512503,1526239711,1604445943,1836806143,2147477503,2147483647,4261412863,7289824351,12882804607,17042530303,19592200063,21662494207,27853874743,29388898303,58318594687,58562277247,58777796023,97679341567,117124553911,137437872127,151934205823,173299953517,222830997943],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h835 : PLift (OMA.SixtyOneDivision.header v835=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b835_0 : PLift (OMA.SixtyOneDivision.piece v835 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b835_1 : PLift (OMA.SixtyOneDivision.piece v835 1 1=true) := ⟨by decide +kernel⟩
lemma x835 : Dead s835 := OMA.SixtyOneDivision.close_halves v835 emptyKnown h835.down b835_0.down b835_1.down
def s836 : Node := ⟨[73,191,15607,16381,579583,1048573,4194271,6267367,49930303],[],730750828486564321893272533775440502369876717713,160,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v836 : OMA.SixtyOneDivision.WindowCase := ⟨s836,627065224920,[153064063,200555743,612366631,1186985983,1224512503,1604445943,2147477503,2147483647,3052479487,3204439087,3655073791,19592200063,21662494207,29159296951,37332942847,58562277247,113357161471,117124553911,137437872127,151934205823,153224587651,173299953517,195358687231,234249107821,313475201023,313532612461,346599907033,346599907327,357622112503,445662005101,597327085567,610348023871],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h836 : PLift (OMA.SixtyOneDivision.header v836=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b836_0 : PLift (OMA.SixtyOneDivision.piece v836 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b836_1 : PLift (OMA.SixtyOneDivision.piece v836 1 1=true) := ⟨by decide +kernel⟩
lemma x836 : Dead s836 := OMA.SixtyOneDivision.close_halves v836 emptyKnown h836.down b836_0.down b836_1.down
def s837 : Node := ⟨[6143,15607,579583,1048573,4194271,6267367,57110527,66572383],[],1496577678028424503611285064969057514703844984181731,171,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x837 : PLift (Dead s837) := ⟨endWheel 8311961451846 [1186985983,2147477503,2147483647,137437872127,151934205823,467849437183,1782647989777,4861880680471] emptyKnown (by decide +kernel)⟩
def s838 : Node := ⟨[127,6143,15607,16381,579583,1048573,4194271,6267367,57110527],[],46768053140902586704675578497104161884098214647159,166,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x838 : PLift (Dead s838) := ⟨endWheel 412249747422 [100646911,200555743,1186985983,1604445943,2147477503,2147483647,4261412863,12882804607,17042530303,137437872127,151934205823,272729643007] emptyKnown (by decide +kernel)⟩
def s839 : Node := ⟨[73,191,6143,15607,579583,1048573,4194271,6267367,66572383],[],365375416072597664067294417732541129020149133179,159,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v839 : OMA.SixtyOneDivision.WindowCase := ⟨s839,346599907032,[100646911,150184063,200555743,612366631,685214791,1186985983,1604445943,1836806143,2147477503,2147483647,3052479487,3204439087,3655073791,12882804607,19223560063,21662494207,21926873197,29388898303,37332942847,58562277247,58777796023,113357161471,117124553911,137437872127,151934205823,153224587651,173299953517,195358687231,203445202447,234249107821,268173696877,313532612461],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h839 : PLift (OMA.SixtyOneDivision.header v839=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b839_0 : PLift (OMA.SixtyOneDivision.piece v839 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b839_1 : PLift (OMA.SixtyOneDivision.piece v839 1 1=true) := ⟨by decide +kernel⟩
lemma x839 : Dead s839 := OMA.SixtyOneDivision.close_halves v839 emptyKnown h839.down b839_0.down b839_1.down
def s840 : Node := ⟨[73,6143,15607,16381,579583,1048573,4194271,6267367,99356671],[],46768053489098093542793275616095521543784395426193,166,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v840 : OMA.SixtyOneDivision.WindowCase := ⟨s840,8796067856382,[100646911,153064063,200555743,612366631,1186985983,1224512503,1604445943,1836806143,2147477503,2147483647,12717653887,12882804607,19592200063,21662494207,25435307773,29388898303,37332942847,58024295863,58562277247,58777796023,117124553911,137437872127,151934205823,173299953517,234249107821,268173696877,313475201023,313532612461,346599907033,346599907327,357622112503,412249747423,597327085567,627065224921,693199814071,693199814623,693199814653,928388733823,1648697065471,2389308342271,2507801608063,2508253724671,2860461207007,2860461209197,3162724154221,3255719394943,3713554934857,4158521934991,4861880680471,5015603216383,6260146962001,7427109869713,7427109870463,7495971450271,8378920351231],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h840 : PLift (OMA.SixtyOneDivision.header v840=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b840_0 : PLift (OMA.SixtyOneDivision.piece v840 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b840_1 : PLift (OMA.SixtyOneDivision.piece v840 1 1=true) := ⟨by decide +kernel⟩
lemma x840 : Dead s840 := OMA.SixtyOneDivision.close_halves v840 emptyKnown h840.down b840_0.down b840_1.down
def s841 : Node := ⟨[73,127,191,6143,15607,16381,579583,1048573,4194271,6267367],[],11417981923780965397557819611524917799304870831,154,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x841 : PLift (Dead s841) := ⟨endWheel 685214790 [100646911,150184063,153064063,200555743,227807011,303792127,455614021,612366631] emptyKnown (by decide +kernel)⟩
def s842 : Node := ⟨[579583,783421,1048573,4194271,9114487,25161727,33548287,99356671],[],392318859910669397814270744828299047716748743814101295409,189,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x842 : PLift (Dead s842) := ⟨endWheel 12717653886 [291663583,1186985983,2147477503,2147483647,4666617343] emptyKnown (by decide +kernel)⟩
def s843 : Node := ⟨[16381,579583,783421,1048573,9114487,25161727,33554167,99356671],[],1532495546534057305474010393569241408320200493791334859,181,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x843 : PLift (Dead s843) := ⟨endWheel 4666617342 [291663583,1073733343,1186985983,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s844 : Node := ⟨[191,579583,783421,1048573,9114487,33548287,33554167,49930303],[],11972621456961494228580425059237460342211432714321817,174,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x844 : PLift (Dead s844) := ⟨endWheel 37332938622 [291663583,1073733343,1186985983,2147477503,2147483647,3204439087,4666617343,6963468067] emptyKnown (by decide +kernel)⟩
def s845 : Node := ⟨[6143,579583,783421,1048573,9114487,33548287,33554167,99356671],[],766247780879791050260499796764706094338557279589802137,180,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x845 : PLift (Dead s845) := ⟨endWheel 151934205822 [100646911,291663583,1073733343,1186985983,2147477503,2147483647,4666617343,12717653887,12882804607,25435307773,37332938623,37332938743] emptyKnown (by decide +kernel)⟩
def s846 : Node := ⟨[127,191,6143,579583,783421,1048573,9114487,33548287,33554167],[],187072214011690181388715646180632156348821146906279,168,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x846 : PLift (Dead s846) := ⟨endWheel 2147477502 [100646911,150184063,291663583,1073733343,1186985983] emptyKnown (by decide +kernel)⟩
def s847 : Node := ⟨[191,6143,579583,783421,1048573,9114487,33554167,66572383],[],2923003387153756625944771767762859446449660879993,162,100646911⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x847 : PLift (Dead s847) := ⟨endRun 2 (by decide +kernel)⟩
def s848 : Node := ⟨[73,127,191,6143,15607,16381,579583,783421,1048573,4194271],[],1427247968199469999558051187664686402958247253,151,4636663⟩
def v848 : OMA.SixtyOneDivision.WindowCase := ⟨s848,100646910,[6267367,9114487,25161727,33548287,33554167,36457951,38273023,47694991,49930303,57110527,66572383,99356671],[s831,s832,s833,s834,s835,s836,s837,s838,s839,s840,s841,s842,s843,s844,s845,s846,s847]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h848 : PLift (OMA.SixtyOneDivision.header v848=true) := ⟨by decide +kernel⟩
private def trees848 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass848 : PLift (trees848.Evidence v848 0 0) := ⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x848 : PLift (Dead s848) := ⟨OMA.SixtyOneDivision.end_tree v848 (addKnown x831.down (addKnown x832 (addKnown x833 (addKnown x834.down (addKnown x835 (addKnown x836 (addKnown x837.down (addKnown x838.down (addKnown x839 (addKnown x840 (addKnown x841.down (addKnown x842.down (addKnown x843.down (addKnown x844.down (addKnown x845.down (addKnown x846.down (addKnown x847.down emptyKnown))))))))))))))))) h848.down trees848 pass848.down⟩
def s849 : Node := ⟨[73,127,191,15607,16381,131071,1048573,4636663,6267367,25161727],[],11692013291248299638834084242744562783364190588999,164,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v849 : OMA.SixtyOneDivision.WindowCase := ⟨s849,1082200658046,[66572383,67108351,99356671,153064063,200555743,303792127,536866807,593492863,612366631,1224512503,1604445943,2147477503,2147483647,3052479487,3204439087,3655073791,4261412863,4294148101,6357662671,8522760703,12717556987,12717653887,17042530303,19592200063,25435307773,37332942847,58024295863,58562277247,68718952447,74082558463,75373593727,86649957997,116027343763,117124553911,137412739231,153224587651,173299915993,195358687231,203445202447,234249107821,272729643007,274825478461,313475201023,313532612461,357622112503,406890411007,445662005101,467845875967,597327085567,622161531391,627065224921,813780822013,906857096191,928388733823,928388742913],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h849 : PLift (OMA.SixtyOneDivision.header v849=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b849_0 : PLift (OMA.SixtyOneDivision.piece v849 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b849_1 : PLift (OMA.SixtyOneDivision.piece v849 1 1=true) := ⟨by decide +kernel⟩
lemma x849 : Dead s849 := OMA.SixtyOneDivision.close_halves v849 emptyKnown h849.down b849_0.down b849_1.down
def s850 : Node := ⟨[73,191,6143,15607,16381,1048573,4636663,6267367,33292033],[],5708990920276991090332157224445421773063541959,153,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v850 : OMA.SixtyOneDivision.WindowCase := ⟨s850,29388898302,[38273023,47694991,57110527,100646911,150184063,153064063,200555743,593492863,612366631,685214791,1224512503,1526239711,1604445943,1836806143,2147477503,2147483647,3052479487,3204439087,3655073791,12882804607,19223560063,19592200063,21926873197,27853874743],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h850 : PLift (OMA.SixtyOneDivision.header v850=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b850_0 : PLift (OMA.SixtyOneDivision.piece v850 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b850_1 : PLift (OMA.SixtyOneDivision.piece v850 1 1=true) := ⟨by decide +kernel⟩
lemma x850 : Dead s850 := OMA.SixtyOneDivision.close_halves v850 emptyKnown h850.down b850_0.down b850_1.down
def s851 : Node := ⟨[127,191,6143,15607,131071,1048573,4636663,6267367,33548287,38273023],[],3064991082589760627208855986421299369368779818740083707,182,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x851 : PLift (Dead s851) := ⟨endWheel 195358687230 [4261412863,8522760703,12717556987,68718952447,75373593727] emptyKnown (by decide +kernel)⟩
def s852 : Node := ⟨[73,127,6143,131071,1048573,4636663,6267367,33548287,47694991],[],93536105298148115193745722633793234331013651189451,167,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v852 : OMA.SixtyOneDivision.WindowCase := ⟨s852,233274378750,[200555743,227807011,303792127,455614021,593492863,612366631,911228047,1526239711,1604445943,1836806143,2147477503,2147483647,3220676611,4261412863,4898049901,6441353221,7289824351,8522760703,9796099801,27853874743,29388898303,51530825767,58318594687,58562277247,68718952447,75373593727,78368798407,86649957997,97679341567,117124553911,173299915993,222830997943],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h852 : PLift (OMA.SixtyOneDivision.header v852=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b852_0 : PLift (OMA.SixtyOneDivision.piece v852 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b852_1 : PLift (OMA.SixtyOneDivision.piece v852 1 1=true) := ⟨by decide +kernel⟩
lemma x852 : Dead s852 := OMA.SixtyOneDivision.close_halves v852 emptyKnown h852.down b852_0.down b852_1.down
def s853 : Node := ⟨[73,191,15607,131071,1048573,4636663,6267367,33548287,49930303],[],374144421543781086905124975654720839775084514473811,169,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x853 : PLift (Dead s853) := ⟨endWheel 117124553910 [200555743,593492863,612366631,1604445943,2147477503,2147483647,3052479487,3204439087,3655073791,4898049901,9796099801,29159296951,37332942847,58562277247,68718952447,78368798407,86649957997] emptyKnown (by decide +kernel)⟩
def s854 : Node := ⟨[127,6143,15607,131071,1048573,4636663,6267367,33548287,57110527],[],23945243039096373829264088608729540976222375437842373,175,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x854 : PLift (Dead s854) := ⟨endWheel 8522760702 [200555743,593492863,1604445943,2147477503,2147483647,3220676611,4261412863,6441353221] emptyKnown (by decide +kernel)⟩
def s855 : Node := ⟨[73,6143,15607,1048573,4636663,6267367,33548287,67108351,99356671],[],12259964344605604241461494595898323982610022401098221651,184,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x855 : PLift (Dead s855) := ⟨endWheel 12717653886 [1836806143,2147477503,2147483647,4898049901,9796099801] emptyKnown (by decide +kernel)⟩
def s856 : Node := ⟨[73,127,191,15607,1048573,4636663,6267367,33548287,67108351,100646911],[],49039857384749772145231338289631630670853315460666361709,186,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v856 : OMA.SixtyOneDivision.WindowCase := ⟨s856,2508253724670,[2147477503,2147483647,3052479487,3204439087,3655073791,4261412863,4898049901,9796099801,12882804607,37332942847,58562277247,58777796023,74082558463,75373593727,78368798407,195358687231,272729643007,313532612461,412249747423,445662005101,597327085567,627065224921,906857096191,928388742913,1640377041151,1640672812291,1866195023761,2094720068113,2199006445567,2389308342271,2488209349453,2507801549023],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h856 : PLift (OMA.SixtyOneDivision.header v856=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b856_0 : PLift (OMA.SixtyOneDivision.piece v856 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b856_1 : PLift (OMA.SixtyOneDivision.piece v856 1 1=true) := ⟨by decide +kernel⟩
lemma x856 : Dead s856 := OMA.SixtyOneDivision.close_halves v856 emptyKnown h856.down b856_0.down b856_1.down
def s857 : Node := ⟨[73,127,15607,1048573,4636663,6267367,33548287,67108351,150184063],[],383123887073942138293902186742229164666791032890723667,179,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x857 : PLift (Dead s857) := ⟨endWheel 173299915992 [303792127,536866807,593492863,612366631,2147477503,2147483647,4261412863,4898049901,9796099801,19223560063,21926873197,37332942847,58562277247,74082558463,75373593727,78368798407,86649957997] emptyKnown (by decide +kernel)⟩
def s858 : Node := ⟨[73,127,191,6143,15607,1048573,4636663,6267367,33548287,67108351],[],2993155387695086342870037125264650270399773291351917,172,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v858 : OMA.SixtyOneDivision.WindowCase := ⟨s858,400165437942,[200555743,227807011,303792127,455614021,536866807,593492863,612366631,685214791,911228047,1604445943,1836806143,2147477503,2147483647,3052479487,3204439087,3655073791,4261412863,4898049901,7289824351,9796099801,29388898303,37332942847,58318594687,58562277247,74082558463,75373593727,78368798407,86649957997,117124553911,153224587651,173299915993,174044556403,195358687231,233274378751,233274379231,234249107821,268173696877,272729643007,305174018047,313532612461,350829972991,357622112503],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h858 : PLift (OMA.SixtyOneDivision.header v858=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b858_0 : PLift (OMA.SixtyOneDivision.piece v858 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b858_1 : PLift (OMA.SixtyOneDivision.piece v858 1 1=true) := ⟨by decide +kernel⟩
lemma x858 : Dead s858 := OMA.SixtyOneDivision.close_halves v858 emptyKnown h858.down b858_0.down b858_1.down
def s859 : Node := ⟨[73,15607,131071,1048573,4636663,6267367,33548287,99356671,100646911],[],392318860975458383601051931770151718747687882020168886867,189,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v859 : OMA.SixtyOneDivision.WindowCase := ⟨s859,40132059594750,[200555743,593492863,612366631,1604445943,2147477503,2147483647,4898049901,9796099801,12717653887,12882804607,25435307773,37332942847,58024295863,58562277247,58777796023,68718952447,78368798407,86649957997,117124553911,173299915993,234249107821,313532612461,357622112503,412249747423,597327085567,627065224921,928388733823,1099500093463,1099503239167,1386399327967,2389308342271,2507801549023,2508253724671,2772798655903,2772798660607,3255719394943,3713554934857,4188704921671,5545597311871,6260146962001,7427109869713,7427109870463,7495971450271,8378920351231,8796067856383,9262643128447,9557206025623,11091194623741,14280960328273,18525286225681,19114320906367,26045556449281,29983885801087,37050572513791,38228933476351],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h859 : PLift (OMA.SixtyOneDivision.header v859=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b859_0 : PLift (OMA.SixtyOneDivision.piece v859 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b859_1 : PLift (OMA.SixtyOneDivision.piece v859 1 1=true) := ⟨by decide +kernel⟩
lemma x859 : Dead s859 := OMA.SixtyOneDivision.close_halves v859 emptyKnown h859.down b859_0.down b859_1.down
def s860 : Node := ⟨[73,6143,15607,131071,1048573,4636663,6267367,33548287,99356671],[],23945243217372472071808165248748091317646566015820371,175,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x860 : PLift (Dead s860) := ⟨endWheel 2147477502 [200555743,593492863,612366631,1604445943,1836806143] emptyKnown (by decide +kernel)⟩
def s861 : Node := ⟨[73,127,191,15607,131071,1048573,4636663,6267367,33548287,100646911],[],95780972881848004056121372151735742451180403922382189,177,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x861 : PLift (Dead s861) := ⟨endWheel 2147477502 [200555743,303792127,593492863,612366631,1604445943] emptyKnown (by decide +kernel)⟩
def s862 : Node := ⟨[73,127,15607,131071,1048573,4636663,6267367,33548287,150184063],[],748288853091751129577301840101699397173996533933907,170,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x862 : PLift (Dead s862) := ⟨endWheel 2147477502 [200555743,303792127,593492863,612366631,1604445943] emptyKnown (by decide +kernel)⟩
def s863 : Node := ⟨[73,127,191,6143,15607,131071,1048573,4636663,6267367,33548287],[],5846006703704918364725109041132048909852794402157,163,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x863 : PLift (Dead s863) := ⟨endWheel 612366630 [200555743,227807011,303792127,455614021,593492863] emptyKnown (by decide +kernel)⟩
def s864 : Node := ⟨[191,16381,131071,1048573,4636663,6267367,36457951,49930303],[],5846006600528773792071311617613671973288023938313,163,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x864 : PLift (Dead s864) := ⟨endWheel 137412739230 [200555743,593492863,1166654431,1604445943,2147477503,2147483647,3204439087,4294148101,4666617727,9333235447,9333235453,68718952447] emptyKnown (by decide +kernel)⟩
def s865 : Node := ⟨[191,131071,1048573,4636663,6267367,36457951,66572383,100646911],[],47890485835477072207150860145870747691955146486546083,176,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x865 : PLift (Dead s865) := ⟨endWheel 12882804606 [593492863,1166654431,2147477503,2147483647,3204439087,4666617727,9333235447,9333235453] emptyKnown (by decide +kernel)⟩
def s866 : Node := ⟨[131071,1048573,4636663,6267367,36457951,66572383,150184063],[],374144421815821410061324355144953234784854786435229,169,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x866 : PLift (Dead s866) := ⟨endWheel 1099500093462 [200555743,593492863,1166654431,1604445943,2147477503,2147483647,4666617727,9333235447,9333235453,19223560063,68718952447,298663534591] emptyKnown (by decide +kernel)⟩
def s867 : Node := ⟨[191,6143,131071,1048573,4636663,6267367,36457951,66572383],[],2923003314898910852500259385765788709319459042979,162,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x867 : PLift (Dead s867) := ⟨endWheel 2147483646 [200555743,593492863,1166654431,1604445943,2147477503] emptyKnown (by decide +kernel)⟩
def s868 : Node := ⟨[6143,16381,1048573,4636663,6267367,36457951,67108351,99356671],[],191561943340173507145655267156197527555639883356289033,178,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x868 : PLift (Dead s868) := ⟨endWheel 12717653886 [536866807,593492863,1166654431,2147477503,2147483647,4666617727,9333235447,9333235453] emptyKnown (by decide +kernel)⟩
def s869 : Node := ⟨[127,191,16381,1048573,4636663,6267367,36457951,67108351,100646911],[],766247773459558953495709272123696389511526545093249847,180,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v869 : OMA.SixtyOneDivision.WindowCase := ⟨s869,1640672812290,[536866807,593492863,1166654431,2147477503,2147483647,3204439087,4261412863,4666617727,6357662671,9260319553,9333235447,9333235453,12882804607,17042530303,75373593727,272729643007,298663534591,406890411007,412249747423,813780822013,891323985283,906857096191,1185320902783,1194654137983],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h869 : PLift (OMA.SixtyOneDivision.header v869=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b869_0 : PLift (OMA.SixtyOneDivision.piece v869 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b869_1 : PLift (OMA.SixtyOneDivision.piece v869 1 1=true) := ⟨by decide +kernel⟩
lemma x869 : Dead s869 := OMA.SixtyOneDivision.close_halves v869 emptyKnown h869.down b869_0.down b869_1.down
def s870 : Node := ⟨[127,16381,1048573,4636663,6267367,36457951,67108351,150184063],[],5986310749771312861626169070280592839463192511428361,173,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v870 : OMA.SixtyOneDivision.WindowCase := ⟨s870,19144892806656,[200555743,536866807,593492863,1166654431,1604445943,2147477503,2147483647,4261412863,4666617727,9260319553,9333235447,9333235453,17042530303,19223560063,75373593727,272729643007,298663534591,1185320902783,1194654137983,2199006445567,2389308274687,4328802696961,4778616553471,8796067856383],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h870 : PLift (OMA.SixtyOneDivision.header v870=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b870_0 : PLift (OMA.SixtyOneDivision.piece v870 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b870_1 : PLift (OMA.SixtyOneDivision.piece v870 1 1=true) := ⟨by decide +kernel⟩
lemma x870 : Dead s870 := OMA.SixtyOneDivision.close_halves v870 emptyKnown h870.down b870_0.down b870_1.down
def s871 : Node := ⟨[127,191,6143,16381,1048573,4636663,6267367,36457951,67108351],[],46768053043993279151151912239570541025042562573111,166,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x871 : PLift (Dead s871) := ⟨endWheel 2147477502 [200555743,536866807,593492863,1166654431,1604445943] emptyKnown (by decide +kernel)⟩
def s872 : Node := ⟨[16381,131071,1048573,4636663,6267367,36457951,99356671,100646911],[],6129982217324287424108037591786942909975529886013373961,183,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v872 : OMA.SixtyOneDivision.WindowCase := ⟨s872,4778616553470,[200555743,593492863,1166654431,1604445943,2147477503,2147483647,4294148101,4666617727,9333235447,9333235453,12717653887,12882804607,25435307773,68718952447,137412739231,274825478461,298663534591,412249747423,1099500093463,1099503239167,1194654137983,2389308274687,3255719394943,4397207655391],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h872 : PLift (OMA.SixtyOneDivision.header v872=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b872_0 : PLift (OMA.SixtyOneDivision.piece v872 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b872_1 : PLift (OMA.SixtyOneDivision.piece v872 1 1=true) := ⟨by decide +kernel⟩
lemma x872 : Dead s872 := OMA.SixtyOneDivision.close_halves v872 emptyKnown h872.down b872_0.down b872_1.down
def s873 : Node := ⟨[6143,16381,131071,1048573,4636663,6267367,36457951,99356671],[],374144426161505320777263347171650308234295239222793,169,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x873 : PLift (Dead s873) := ⟨endWheel 2147483646 [200555743,593492863,1166654431,1604445943,2147477503] emptyKnown (by decide +kernel)⟩
def s874 : Node := ⟨[127,191,16381,131071,1048573,4636663,6267367,36457951,100646911],[],1496577704839116842457298794400789396086714987109687,171,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x874 : PLift (Dead s874) := ⟨endWheel 2147483646 [200555743,593492863,1166654431,1604445943,2147477503] emptyKnown (by decide +kernel)⟩
def s875 : Node := ⟨[127,6143,16381,131071,1048573,4636663,6267367,38273023,47694991],[],23945243044437635107957992815554111183484386301828263,175,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v875 : OMA.SixtyOneDivision.WindowCase := ⟨s875,316142638071808,[200555743,593492863,1526239711,1604445943,2147477503,2147483647,3220676611,4261412863,4294148101,6441353221,8522760703,17042530303,51530825767,68718952447,75373593727,97679341567,137412739231,272729643007,274825478461,409025929723,1099500093463,1099503239167,1648697065471,1648986424831,2488665047551,3125738930143,3297972849151,4328802696961,4397207655391,8796067856383,9954660190207,19144892806657,20066086682623,26379153047551,34909127967481,34909394288767,35177661243391,35177828993023,50011822850047,52758306095071,58119337352641,69273329323777,69806004408031,70368542818303,79637281521631,105516612190207,139611343092223,160528693460983,208653395254477,209422274624767,211031614226401,211033224380287,279273023739847],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h875 : PLift (OMA.SixtyOneDivision.header v875=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b875_0 : PLift (OMA.SixtyOneDivision.piece v875 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b875_1 : PLift (OMA.SixtyOneDivision.piece v875 1 1=true) := ⟨by decide +kernel⟩
lemma x875 : Dead s875 := OMA.SixtyOneDivision.close_halves v875 emptyKnown h875.down b875_0.down b875_1.down
def s876 : Node := ⟨[191,15607,16381,131071,1048573,4636663,6267367,38273023,49930303],[],95780972267654829051970683204751520968864114118868943,177,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x876 : PLift (Dead s876) := ⟨endWheel 68718952446 [200555743,593492863,1604445943,2147477503,2147483647,3052479487,3204439087,4294148101] emptyKnown (by decide +kernel)⟩
def s877 : Node := ⟨[191,15607,131071,1048573,4636663,6267367,38273023,66572383,100646911],[],784637720949109088607098367180148516076942202874843829413,190,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x877 : PLift (Dead s877) := ⟨endWheel 412249747422 [200555743,593492863,1604445943,2147477503,2147483647,3052479487,3204439087,12882804607,68718952447,153224587651,195358687231,203445202447] emptyKnown (by decide +kernel)⟩
def s878 : Node := ⟨[15607,131071,1048573,4636663,6267367,38273023,66572383,150184063],[],6129982215004267520804511542241709940594473172675605019,183,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x878 : PLift (Dead s878) := ⟨endWheel 19223560062 [200555743,593492863,1604445943,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s879 : Node := ⟨[191,6143,15607,131071,1048573,4636663,6267367,38273023,66572383],[],47890486373599455340595651957839543970312769482415269,176,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x879 : PLift (Dead s879) := ⟨endWheel 3052479486 [200555743,593492863,1604445943,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s880 : Node := ⟨[6143,15607,16381,1048573,4636663,6267367,38273023,67108351,99356671],[],3138550883768013691297998540340299049087068275605613126863,192,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x880 : PLift (Dead s880) := ⟨endWheel 1648697065470 [200555743,536866807,593492863,1604445943,2147477503,2147483647,12717653887,25435307773] emptyKnown (by decide +kernel)⟩
def s881 : Node := ⟨[127,191,15607,16381,1048573,4636663,6267367,38273023,67108351,100646911],[],12554203536691857697075062663372046890503383561430105400817,194,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x881 : PLift (Dead s881) := ⟨endWheel 412249747422 [200555743,536866807,593492863,1604445943,2147477503,2147483647,3052479487,3204439087,4261412863,6357662671,12882804607,17042530303,75373593727,153224587651,195358687231,272729643007,406890411007] emptyKnown (by decide +kernel)⟩
def s882 : Node := ⟨[127,15607,16381,1048573,4636663,6267367,38273023,67108351,150184063],[],98079715451834782553945332925372300953462415783003819471,187,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x882 : PLift (Dead s882) := ⟨endWheel 2199006445566 [200555743,536866807,593492863,1604445943,2147477503,2147483647,4261412863,17042530303,19223560063,75373593727,272729643007,2094720068113] emptyKnown (by decide +kernel)⟩
def s883 : Node := ⟨[127,191,6143,15607,16381,1048573,4636663,6267367,38273023,67108351],[],766247782069517084663751974872775618999000229802036721,180,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x883 : PLift (Dead s883) := ⟨endWheel 2147483646 [200555743,536866807,593492863,1604445943,2147477503] emptyKnown (by decide +kernel)⟩
def s884 : Node := ⟨[15607,16381,131071,1048573,4636663,6267367,38273023,99356671,100646911],[],100433628779284676212457859977148392310727124105815957221071,197,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x884 : PLift (Dead s884) := ⟨endWheel 4294148100 [200555743,593492863,1604445943,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s885 : Node := ⟨[131071,1048573,4636663,6267367,47694991,49930303,153064063],[],374144422407308870771633942808312208500293967516749,169,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x885 : PLift (Dead s885) := ⟨endWheel 68718952446 [200555743,593492863,1224512503,1526239711,1604445943,2147477503,2147483647,19592200063] emptyKnown (by decide +kernel)⟩
def s886 : Node := ⟨[73,16381,131071,1048573,4636663,6267367,47694991,49930303],[],2923003319153701301422005895998175920518730971999,162,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x886 : PLift (Dead s886) := ⟨endWheel 2147477502 [200555743,593492863,612366631,1526239711,1604445943] emptyKnown (by decide +kernel)⟩
def s887 : Node := ⟨[73,6143,1048573,4636663,6267367,47694991,66572383,67108351],[],748288842299327794172371045201138835391845250091477,170,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x887 : PLift (Dead s887) := ⟨endWheel 86649957996 [200555743,536866807,593492863,612366631,1526239711,1604445943,1836806143,2147477503,2147483647,27853874743,29388898303,58562277247] emptyKnown (by decide +kernel)⟩
def s888 : Node := ⟨[73,131071,1048573,4636663,6267367,47694991,66572383,100646911],[],23945243072479798949772847832067686894343582689482709,175,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x888 : PLift (Dead s888) := ⟨endWheel 27853874742 [200555743,593492863,612366631,1526239711,1604445943,2147477503,2147483647,12882804607] emptyKnown (by decide +kernel)⟩
def s889 : Node := ⟨[73,6143,131071,1048573,4636663,6267367,47694991,66572383],[],1461501666894112676229622230854077584079581224917,161,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x889 : PLift (Dead s889) := ⟨endWheel 1836806142 [200555743,593492863,612366631,1526239711,1604445943] emptyKnown (by decide +kernel)⟩
def s890 : Node := ⟨[127,1048573,4636663,6267367,47694991,67108351,100646911,153064063],[],49039857497934085287869742353477832090917244791327986931,186,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x890 : PLift (Dead s890) := ⟨endWheel 5015603216382 [536866807,593492863,1224512503,1526239711,2147477503,2147483647,4261412863,12882804607,19592200063,75373593727,97679341567,272729643007,313475201023,412249747423,2199006445567,2507801608063,3125738930143] emptyKnown (by decide +kernel)⟩
def s891 : Node := ⟨[16381,47694991,536866807,1604445943,2147477503,2147483647,4261412863,12882804607,86649957997],[],3794275180128562343567840666883214374167895162855247702198092835846945573805980679,272,11004544684141⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x891 : PLift (Dead s891) := ⟨endRun 3 (by decide +kernel)⟩
def s892 : Node := ⟨[73,127,16381,1048573,4636663,6267367,47694991,67108351,100646911],[],383123889205639682584039208556350596979357742814211681,179,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v892 : OMA.SixtyOneDivision.WindowCase := ⟨s892,11004544684140,[200555743,303792127,536866807,593492863,612366631,1526239711,1604445943,2147477503,2147483647,4261412863,12882804607,17042530303,27853874743,58562277247,58777796023,75373593727,86649957997,97679341567,117124553911,173299915993,222830997943,234249107821,272729643007,313532612461,357622112503,412249747423,627065224921,1386399327967,1866195023761,2199006445567,2508253724671,2772798655903,2772798660607,3125738930143,3537442092487,4328802696961,5502272342143,5545597311871,5632913618833,7495971450271,8796067856383,10031206498303],[s891]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h892 : PLift (OMA.SixtyOneDivision.header v892=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b892_0 : PLift (OMA.SixtyOneDivision.piece v892 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b892_1 : PLift (OMA.SixtyOneDivision.piece v892 1 1=true) := ⟨by decide +kernel⟩
lemma x892 : Dead s892 := OMA.SixtyOneDivision.close_halves v892 (addKnown x891.down emptyKnown) h892.down b892_0.down b892_1.down
def s893 : Node := ⟨[127,6143,1048573,4636663,6267367,47694991,67108351,153064063],[],2993155394603308649218095002214368233660987715292403,172,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x893 : PLift (Dead s893) := ⟨endWheel 1604445942 [200555743,536866807,593492863,1224512503,1526239711] emptyKnown (by decide +kernel)⟩
def s894 : Node := ⟨[73,127,6143,16381,1048573,4636663,6267367,47694991,67108351],[],23384026673111155593376858413087925939865105389153,165,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x894 : PLift (Dead s894) := ⟨endWheel 1526239710 [200555743,227807011,303792127,455614021,536866807,593492863,612366631,911228047] emptyKnown (by decide +kernel)⟩
def s895 : Node := ⟨[127,131071,1048573,4636663,6267367,47694991,100646911,153064063],[],95780973102911118956959246398599377445418293649387251,177,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x895 : PLift (Dead s895) := ⟨endWheel 2147477502 [200555743,593492863,1224512503,1526239711,1604445943] emptyKnown (by decide +kernel)⟩
def s896 : Node := ⟨[73,127,16381,131071,1048573,4636663,6267367,47694991,100646911],[],748288857255222957810013884929007257184450839932001,170,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x896 : PLift (Dead s896) := ⟨endWheel 1604445942 [200555743,303792127,593492863,612366631,1526239711] emptyKnown (by decide +kernel)⟩
def s897 : Node := ⟨[73,127,6143,16381,131071,1048573,4636663,6267367,47694991],[],45671927776490175936218403117398124428121609313,156,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x897 : PLift (Dead s897) := ⟨endWheel 612366630 [200555743,227807011,303792127,455614021,593492863] emptyKnown (by decide +kernel)⟩
def s898 : Node := ⟨[15607,16381,1048573,4636663,6267367,49930303,57110527,67108351],[],383123886663406817434191510385621195543241148010948337,179,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x898 : PLift (Dead s898) := ⟨endWheel 1558524477840 [536866807,593492863,2147477503,2147483647,467849437183] emptyKnown (by decide +kernel)⟩
def s899 : Node := ⟨[191,15607,1048573,4636663,6267367,49930303,67108351,153064063],[],11972621589651270727136302939964258248724473552903483,174,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x899 : PLift (Dead s899) := ⟨endWheel 2147477502 [200555743,536866807,593492863,1224512503,1604445943] emptyKnown (by decide +kernel)⟩
def s900 : Node := ⟨[73,191,15607,16381,1048573,4636663,6267367,49930303,67108351],[],93536106780241780214791788373914258039667736330233,167,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x900 : PLift (Dead s900) := ⟨endWheel 2147477502 [200555743,536866807,593492863,612366631,1604445943] emptyKnown (by decide +kernel)⟩
def s901 : Node := ⟨[6143,15607,1048573,4636663,6267367,57110527,66572383,67108351],[],191561944290791565949473156998374548099111100965698971,178,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x901 : PLift (Dead s901) := ⟨endWheel 2094720068112 [200555743,536866807,593492863,1604445943,2147477503,2147483647,467849437183,1782647989777] emptyKnown (by decide +kernel)⟩
def s902 : Node := ⟨[15607,131071,1048573,4636663,6267367,57110527,66572383,100646911],[],6129982247744065456881148783493179245041542728675217307,183,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x902 : PLift (Dead s902) := ⟨endWheel 12882804606 [200555743,593492863,1604445943,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s903 : Node := ⟨[127,15607,16381,1048573,4636663,6267367,57110527,67108351,100646911],[],98079715975671549594015578184006281771199784955746403663,187,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x903 : PLift (Dead s903) := ⟨endWheel 2147483646 [200555743,536866807,593492863,1604445943,2147477503] emptyKnown (by decide +kernel)⟩
def s904 : Node := ⟨[73,191,15607,1048573,4636663,6267367,66572383,67108351,100646911],[],766247782966866333044508124436884944246124492131074803,180,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x904 : PLift (Dead s904) := ⟨endWheel 2147477502 [200555743,536866807,593492863,612366631,1604445943] emptyKnown (by decide +kernel)⟩
def s905 : Node := ⟨[73,15607,1048573,4636663,6267367,66572383,67108351,150184063],[],5986310824047152007770061214294902025229278354624589,173,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x905 : PLift (Dead s905) := ⟨endWheel 2147477502 [200555743,536866807,593492863,612366631,1604445943] emptyKnown (by decide +kernel)⟩
def s906 : Node := ⟨[73,191,6143,15607,1048573,4636663,6267367,66572383,67108351],[],46768053624273276344193150730833499822999463492339,166,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x906 : PLift (Dead s906) := ⟨endWheel 1604445942 [200555743,536866807,593492863,612366631,685214791] emptyKnown (by decide +kernel)⟩
def s907 : Node := ⟨[15607,1048573,4636663,6267367,67108351,99356671,100646911,153064063],[],12554203656334701628652088697864624402600109368028203579451,194,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x907 : PLift (Dead s907) := ⟨endWheel 2147477502 [200555743,536866807,593492863,1224512503,1604445943] emptyKnown (by decide +kernel)⟩
def s908 : Node := ⟨[73,15607,16381,1048573,4636663,6267367,67108351,99356671,100646911],[],98079716705890451625234462396699806020087449159832574201,187,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x908 : PLift (Dead s908) := ⟨endWheel 2147477502 [200555743,536866807,593492863,612366631,1604445943] emptyKnown (by decide +kernel)⟩
def s909 : Node := ⟨[73,127,191,15607,16381,1048573,4636663,6267367,67108351,100646911],[],23945243577401910789395433290601566095438737619037767,175,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x909 : PLift (Dead s909) := ⟨endWheel 1604445942 [200555743,303792127,536866807,593492863,612366631] emptyKnown (by decide +kernel)⟩
def s910 : Node := ⟨[73,127,15607,16381,1048573,4636663,6267367,67108351,150184063],[],187072216061530836653222017595844936774467915747321,168,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x910 : PLift (Dead s910) := ⟨endWheel 1604445942 [200555743,303792127,536866807,593492863,612366631] emptyKnown (by decide +kernel)⟩
def s911 : Node := ⟨[73,127,191,6143,15607,16381,1048573,4636663,6267367,67108351],[],1461501697712112972640125504737700499564066752071,161,200555743⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x911 : PLift (Dead s911) := ⟨endWheel 593492862 [200555743,227807011,303792127,455614021,536866807] emptyKnown (by decide +kernel)⟩
def s912 : Node := ⟨[73,127,191,6143,15607,16381,131071,1048573,4636663,6267367],[],2854495545879593427007525338112914474360453191,152,33548287⟩
def v912 : OMA.SixtyOneDivision.WindowCase := ⟨s912,200555742,[33548287,36457951,38273023,47694991,49930303,57110527,66572383,67108351,99356671,100646911,150184063,153064063],[s851,s852,s853,s854,s855,s856,s857,s858,s859,s860,s861,s862,s863,s864,s865,s866,s867,s868,s869,s870,s871,s872,s873,s874,s875,s876,s877,s878,s879,s880,s881,s882,s883,s884,s885,s886,s887,s888,s889,s890,s892,s893,s894,s895,s896,s897,s898,s899,s900,s901,s902,s903,s904,s905,s906,s907,s908,s909,s910,s911]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h912 : PLift (OMA.SixtyOneDivision.header v912=true) := ⟨by decide +kernel⟩
private def trees912 : OMA.SixtyOneDivision.PrefixTree := (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass912 : PLift (trees912.Evidence v912 0 0) := ⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩
def x912 : PLift (Dead s912) := ⟨OMA.SixtyOneDivision.end_tree v912 (addKnown x851.down (addKnown x852 (addKnown x853.down (addKnown x854.down (addKnown x855.down (addKnown x856 (addKnown x857.down (addKnown x858 (addKnown x859 (addKnown x860.down (addKnown x861.down (addKnown x862.down (addKnown x863.down (addKnown x864.down (addKnown x865.down (addKnown x866.down (addKnown x867.down (addKnown x868.down (addKnown x869 (addKnown x870 (addKnown x871.down (addKnown x872 (addKnown x873.down (addKnown x874.down (addKnown x875 (addKnown x876.down (addKnown x877.down (addKnown x878.down (addKnown x879.down (addKnown x880.down (addKnown x881.down (addKnown x882.down (addKnown x883.down (addKnown x884.down (addKnown x885.down (addKnown x886.down (addKnown x887.down (addKnown x888.down (addKnown x889.down (addKnown x890.down (addKnown x892 (addKnown x893.down (addKnown x894.down (addKnown x895.down (addKnown x896.down (addKnown x897.down (addKnown x898.down (addKnown x899.down (addKnown x900.down (addKnown x901.down (addKnown x902.down (addKnown x903.down (addKnown x904.down (addKnown x905.down (addKnown x906.down (addKnown x907.down (addKnown x908.down (addKnown x909.down (addKnown x910.down (addKnown x911.down emptyKnown)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) h912.down trees912 pass912.down⟩
def s913 : Node := ⟨[191,16381,783421,1048573,4636663,9114487,25161727,33292033],[],23384027045593136696377769189550770467402313288821,165,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x913 : PLift (Dead s913) := ⟨endWheel 37332938622 [33548287,291663583,593492863,2147477503,2147483647,3204439087,4666617343,6963468067] emptyKnown (by decide +kernel)⟩
def s914 : Node := ⟨[127,191,16381,131071,783421,1048573,4636663,9114487,25161727],[],11692013873992108818684283544694862808873127479029,164,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x914 : PLift (Dead s914) := ⟨endWheel 2147483646 [33548287,66572383,67108351,99356671,291663583,536866807,593492863,2147477503] emptyKnown (by decide +kernel)⟩
def s915 : Node := ⟨[191,6143,16381,783421,1048573,4636663,9114487,33292033],[],5708991204819869428113922233215962599914243189,153,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x915 : PLift (Dead s915) := ⟨endWheel 2147477502 [33548287,100646911,150184063,291663583,593492863] emptyKnown (by decide +kernel)⟩
def s916 : Node := ⟨[127,191,6143,16381,131071,783421,1048573,4636663,9114487],[],2854495688151036869336415334887805683405897461,152,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x916 : PLift (Dead s916) := ⟨endWheel 100646910 [33548287,49930303,66572383,67108351,99356671] emptyKnown (by decide +kernel)⟩
def s917 : Node := ⟨[73,191,15607,16381,783421,1048573,4636663,25161727,33292033],[],2923003701397759650399068273740066539344079042013,162,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x917 : PLift (Dead s917) := ⟨endWheel 153064062 [33548287,36457951,38273023,47694991,57110527] emptyKnown (by decide +kernel)⟩
def s918 : Node := ⟨[73,127,191,15607,16381,131071,783421,1048573,4636663,25161727],[],1461501894598327200458348316212404366986320979037,161,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x918 : PLift (Dead s918) := ⟨endWheel 66572382 [33548287,36457951,38273023,47694991,57110527] emptyKnown (by decide +kernel)⟩
def s919 : Node := ⟨[73,191,6143,15607,16381,783421,1048573,4636663,33292033],[],713623978898047718759585794949020341536599517,150,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x919 : PLift (Dead s919) := ⟨endWheel 100646910 [33548287,36457951,38273023,47694991,57110527] emptyKnown (by decide +kernel)⟩
def s920 : Node := ⟨[73,127,191,6143,15607,16381,131071,783421,1048573,4636663],[],356812000166662804680125243648530167519779933,149,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x920 : PLift (Dead s920) := ⟨endWheel 57110526 [33548287,36457951,38273023,47694991,49930303] emptyKnown (by decide +kernel)⟩
def s921 : Node := ⟨[127,191,16381,131071,579583,1048573,6267367,9114487,25161727],[],11692014530097688087380087424877837745752263532503,164,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x921 : PLift (Dead s921) := ⟨endWheel 291663582 [33548287,66572383,67108351,99356671,200555743] emptyKnown (by decide +kernel)⟩
def s922 : Node := ⟨[127,191,6143,16381,131071,579583,1048573,6267367,9114487],[],2854495848333069424081100516312912753252435927,152,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x922 : PLift (Dead s922) := ⟨endWheel 100646910 [33548287,49930303,66572383,67108351,99356671] emptyKnown (by decide +kernel)⟩
def s923 : Node := ⟨[73,191,15607,16381,579583,1048573,6267367,25161727,33292033],[],2923003865424167536905258725164234939741411226191,162,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x923 : PLift (Dead s923) := ⟨endWheel 153064062 [33548287,36457951,38273023,47694991,57110527] emptyKnown (by decide +kernel)⟩
def s924 : Node := ⟨[73,127,191,15607,16381,131071,579583,1048573,6267367,25161727],[],1461501976611533607159798986396600730238658206159,161,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x924 : PLift (Dead s924) := ⟨endWheel 66572382 [33548287,36457951,38273023,47694991,57110527] emptyKnown (by decide +kernel)⟩
def s925 : Node := ⟨[73,191,6143,15607,16381,579583,1048573,6267367,33292033],[],713624018943559048200825179793258834531965519,150,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x925 : PLift (Dead s925) := ⟨endWheel 100646910 [33548287,36457951,38273023,47694991,57110527] emptyKnown (by decide +kernel)⟩
def s926 : Node := ⟨[73,127,191,6143,15607,16381,131071,579583,1048573,6267367],[],356812020189419070828589991991977271109255631,149,33548287⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x926 : PLift (Dead s926) := ⟨endWheel 57110526 [33548287,36457951,38273023,47694991,49930303] emptyKnown (by decide +kernel)⟩
def s927 : Node := ⟨[73,127,191,6143,15607,16381,131071,579583,783421,1048573],[],44601509640143121966146996037785377130409653,146,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x927 : PLift (Dead s927) := ⟨endWheel 33548286 [4636663,6267367,9114487,25161727,33292033] (addKnown x849 (addKnown x850 (addKnown x912.down (addKnown x913.down (addKnown x914.down (addKnown x915.down (addKnown x916.down (addKnown x917.down (addKnown x918.down (addKnown x919.down (addKnown x920.down (addKnown x921.down (addKnown x922.down (addKnown x923.down (addKnown x924.down (addKnown x925.down (addKnown x926.down emptyKnown))))))))))))))))) (by decide +kernel)⟩
def s928 : Node := ⟨[191,524287,4194271,66572383,593492863,1604445943,12882796543,37332938623],[],3291009114712538316499817546744531267966117554256579475338603017,212,37332942847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x928 : PLift (Dead s928) := ⟨endWheel 19612747207230 [137437872127,203445202447,410168594431,820332299263,6562697510911] emptyKnown (by decide +kernel)⟩
def s929 : Node := ⟨[73,15607,4636663,16777183,33548287,33554167,1604445943,2147483647,12882796543,25435307773],[],28948022310338467906184296512279314672815974441847830692482949946387505813733,255,37332942847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x929 : PLift (Dead s929) := ⟨endRun 2 (by decide +kernel)⟩
def s930 : Node := ⟨[73,15607,4636663,16777183,33548287,33554167,1604445943,2147483647,12717653887,12882796543],[],14474011155738285890043099415880206242568048621978776771956369362659078091127,254,37332942847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x930 : PLift (Dead s930) := ⟨endRun 2 (by decide +kernel)⟩
def s931 : Node := ⟨[73,15607,1572607,4636663,16777183,33548287,33554167,1604445943,2147483647,25435307773],[],3533694129954284336518592179499736139679335702683773376875997324080274917,242,37332942847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x931 : PLift (Dead s931) := ⟨endRun 2 (by decide +kernel)⟩
def s932 : Node := ⟨[191,15607,1572607,4636663,16777183,33554167,38273023,66572383,200555743],[],1606938044327431817016157011144380876379248081660254400472583,201,37332942847⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x932 : PLift (Dead s932) := ⟨endRun 2 (by decide +kernel)⟩
def s933 : Node := ⟨[73,127,191,15607,16381,524287,579583,783421,1572607,4194271],[],182687797985880675286994964600632205113532985543,158,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v933 : OMA.SixtyOneDivision.WindowCase := ⟨s933,37332942846,[4636663,6267367,9114487,16777183,33548287,33554167,36457951,38273023,47694991,57110527,66572383,99356671,153064063,200555743,229600621,291663583,303792127,459201241,593492863,1073733343,1166654431,1186985983,1224512503,1224734431,1526239711,1604445943,2147483647,3052479487,3655073791,4261412863,4666617343,4666617727,4898049901,4898908381,4898937727,6357662671,6391074847,6963468067,7320285823,7347219871,8522758417,9260319553,9333235447,9333235453,9796099801,12717653887,12882796543,14694439741,17042530303,19592200063,21662494207,25435307773,27853874743,37332938623,37332938743],[s928,s929,s930,s931,s932]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h933 : PLift (OMA.SixtyOneDivision.header v933=true) := ⟨by decide +kernel⟩
private def trees933 : OMA.SixtyOneDivision.PrefixTree := (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf))) (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)))) .leaf)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def pass933 : PLift (trees933.Evidence v933 0 0) := ⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩,⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨⟨⟨⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),⟨⟨(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel)),(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩,(OMA.SixtyOneDivision.PrefixTree.accept (by decide +kernel))⟩⟩⟩⟩
lemma x933 : Dead s933 := OMA.SixtyOneDivision.end_tree v933 (addKnown x928.down (addKnown x929.down (addKnown x930.down (addKnown x931.down (addKnown x932.down emptyKnown))))) h933.down trees933 pass933.down
def s934 : Node := ⟨[73,127,191,15607,16381,131071,524287,579583,783421,1572607],[],5708995048199643273060256956493622790810579943,153,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x934 : PLift (Dead s934) := ⟨endWheel 33548286 [4636663,6267367,9114487,16777183,33292033] emptyKnown (by decide +kernel)⟩
def s935 : Node := ⟨[73,191,15607,16381,524287,579583,783421,3120643,4194271],[],2854497743951579535847783342079667342801795541,152,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x935 : PLift (Dead s935) := ⟨endWheel 33554166 [4636663,6267367,9114487,16777183,33548287] emptyKnown (by decide +kernel)⟩
def s936 : Node := ⟨[73,191,15607,16381,131071,524287,579583,783421,3120643],[],89203075766319696877742237072836752391148341,147,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x936 : PLift (Dead s936) := ⟨endWheel 36457950 [4636663,6267367,9114487,16777183,33548287] emptyKnown (by decide +kernel)⟩
def s937 : Node := ⟨[73,127,191,6143,15607,16381,524287,579583,783421,4194271],[],713624664666547324466958412077323600882123207,150,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x937 : PLift (Dead s937) := ⟨endWheel 33548286 [4636663,6267367,9114487,16777183,25161727] emptyKnown (by decide +kernel)⟩
def s938 : Node := ⟨[73,127,191,6143,15607,16381,131071,524287,579583,783421],[],22300776087789516787353202983161288741528807,145,4636663⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x938 : PLift (Dead s938) := ⟨endWheel 33292032 [4636663,6267367,9114487,16777183,25161727] emptyKnown (by decide +kernel)⟩
def s939 : Node := ⟨[73,127,191,6143,15607,16381,131071,524287,579583,783421],[],22300776087789516787353202983161288741528807,145,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x939 : PLift (Dead s939) := ⟨endWheel 4636662 [892351,1048573,1572607,3120643,4194271] (addKnown x826.down (addKnown x829 (addKnown x830 (addKnown x848.down (addKnown x927.down (addKnown x933 (addKnown x934.down (addKnown x935.down (addKnown x936.down (addKnown x937.down (addKnown x938.down emptyKnown))))))))))) (by decide +kernel)⟩
def s940 : Node := ⟨[73,127,191,6143,15607,16381,131071,391711,524287,579583],[],11150402276839808238853579995605289587888237,144,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v940 : OMA.SixtyOneDivision.WindowCase := ⟨s940,4898908380,[892351,1048573,1572607,3120643,4194271,4636663,9114487,16777183,25161727,33292033,33548287,33554167,36457951,38273023,47694991,49930303,57110527,66572383,67108351,99356671,100646911,114220927,150184063,153064063,227807011,229600621,291663583,303792127,455614021,459201241,536866807,593492863,612366631,685214791,792643321,802224127,911228047,1073733343,1166654431,1186985983,1224512503,1224734431,1526239711,1836806143,2147477503,2147483647,3052479487,3204439087,3220676611,3655073791,4261412863,4294148101,4666617343,4666617727,4898049901],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h940 : PLift (OMA.SixtyOneDivision.header v940=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b940_0 : PLift (OMA.SixtyOneDivision.piece v940 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b940_1 : PLift (OMA.SixtyOneDivision.piece v940 1 1=true) := ⟨by decide +kernel⟩
lemma x940 : Dead s940 := OMA.SixtyOneDivision.close_halves v940 emptyKnown h940.down b940_0.down b940_1.down
def s941 : Node := ⟨[127,283,15607,16381,892351,1048573,1572607,4194271,6267367],[],91343852545408742265431478303618776721460312883,157,38273023⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x941 : PLift (Dead s941) := ⟨endWheel 17042530302 [1121862373,1177499041,1177714687,2147477503,2147483647,2261391871,2354998081,4261412863,4709996167,4710858751,6391074847,12882796543] emptyKnown (by decide +kernel)⟩
def s942 : Node := ⟨[15607,16381,131071,892351,1048573,1572607,4600447,6267367],[],365375417872885543183763097490324336590942933161,159,38273023⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x942 : PLift (Dead s942) := ⟨endWheel 4294148100 [67108351,114220927,147214303,200555743,536866807,1604445943,2147477503,2147483647] emptyKnown (by decide +kernel)⟩
def s943 : Node := ⟨[73,127,191,283,6143,15607,16381,131071,524287,783421],[],10889069611849266197975020737728064339107,134,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x943 : PLift (Dead s943) := ⟨endWheel 38273022 [892351,1048573,1572607,3120643,4194271,4600447,6267367,9114487,10577407,16777183,21154813,25161727,27815503,33292033,33548287,33554167,36457951] (addKnown x941.down (addKnown x942.down emptyKnown)) (by decide +kernel)⟩
def s944 : Node := ⟨[73,127,191,283,6143,15607,16381,131071,391711,524287],[],5444541755616824046936440749221935345537,133,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x944 : PLift (Dead s944) := ⟨endWheel 4600446 [892351,1048573,1572607,3120643,4194271] emptyKnown (by decide +kernel)⟩
def s945 : Node := ⟨[73,127,191,6143,15607,16381,131071,579583,783421],[],42535435911608559409928537200352647961,126,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x945 : PLift (Dead s945) := ⟨endWheel 6267366 [892351,1572607,3120643,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s946 : Node := ⟨[73,127,191,6143,15607,16381,131071,391711,579583],[],21267745103044340673817165017643560851,125,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x946 : PLift (Dead s946) := ⟨endWheel 9114486 [892351,1572607,3120643,4194271,4636663] emptyKnown (by decide +kernel)⟩
def s947 : Node := ⟨[73,127,191,283,6143,15607,16381,131071,783421],[],20769291651040873029419040978944861,115,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x947 : PLift (Dead s947) := ⟨endWheel 6267366 [892351,1572607,3120643,4194271,4600447] emptyKnown (by decide +kernel)⟩
def s948 : Node := ⟨[73,127,191,283,6143,15607,16381,131071,391711],[],10384659081031618268117349370138751,114,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x948 : PLift (Dead s948) := ⟨endRun 2 (by decide +kernel)⟩
def s949 : Node := ⟨[127,6143,16381,499423,892351,1048573,1566847,4194271,4636663],[],46768054524209961023696901323059115943709681135663,166,16777183⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v949 : OMA.SixtyOneDivision.WindowCase := ⟨s949,272729643006,[25161727,33548287,33554167,49930303,63926143,66572383,100646911,114220927,593492863,1073733343,2147477503,2147483647,4261412863,8182546303,8522758417,12682296961,12882804607,17042530303,25470664831,51333041413,58481114623,75373593727,101882659327,137437872127],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h949 : PLift (OMA.SixtyOneDivision.header v949=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b949_0 : PLift (OMA.SixtyOneDivision.piece v949 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b949_1 : PLift (OMA.SixtyOneDivision.piece v949 1 1=true) := ⟨by decide +kernel⟩
lemma x949 : Dead s949 := OMA.SixtyOneDivision.close_halves v949 emptyKnown h949.down b949_0.down b949_1.down
def s950 : Node := ⟨[127,6143,16381,499423,579583,892351,1048573,1566847,4194271],[],5846008076348266380368234905043254512135794238583,163,16777183⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x950 : PLift (Dead s950) := ⟨endWheel 66572382 [25161727,33548287,33554167,49930303,63926143] emptyKnown (by decide +kernel)⟩
def s951 : Node := ⟨[127,6143,16381,131071,499423,892351,1048573,1566847,4636663],[],1461502052333462430381102354453177056479653226063,161,16777183⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x951 : PLift (Dead s951) := ⟨endWheel 66572382 [25161727,33292033,33548287,49930303,63926143] emptyKnown (by decide +kernel)⟩
def s952 : Node := ⟨[127,12241,16381,499423,892351,1048573,1572607,4194271,4636663],[],93536109267072555513488439251328434034819151804961,167,16777183⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v952 : OMA.SixtyOneDivision.WindowCase := ⟨s952,34909394288766,[33548287,33554167,63926143,66572383,100278271,114220927,593492863,1073733343,1604452351,2147477503,2147483647,4261412863,6391074847,6417809407,8182546303,8522758417,12882796543,17042530303,51342474751,58481114623,75373593727,137437872127,272729643007,349544594911,410664593407,467763255391,616009033183,782519928703,814912552543,821329162333,1082200658047,1552812983521,1630123589377,1642959192031,1856775389311,3285918384061,3565284907783,3742106010373,4328802696961,6211251934087,6570633494527,8659122551671,8727304620031,8796067856383,12520318859263,13040951406487,13143569863903,19144892806657,22370854074367,25973328178207,26287347072487,26383967320063,28522279262263,29936848082983,33253868175391],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h952 : PLift (OMA.SixtyOneDivision.header v952=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b952_0 : PLift (OMA.SixtyOneDivision.piece v952 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b952_1 : PLift (OMA.SixtyOneDivision.piece v952 1 1=true) := ⟨by decide +kernel⟩
lemma x952 : Dead s952 := OMA.SixtyOneDivision.close_halves v952 emptyKnown h952.down b952_0.down b952_1.down
def s953 : Node := ⟨[73,127,191,6143,12241,16381,131071,499423,524287,579583],[],11150408416148200342251505239988829768683883,144,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x953 : PLift (Dead s953) := ⟨endWheel 16777182 [892351,1048573,1566847,1572607,3109213,3120643,4194271,4636663] (addKnown x949 (addKnown x950.down (addKnown x951.down (addKnown x952 emptyKnown)))) (by decide +kernel)⟩
def s954 : Node := ⟨[73,127,191,283,6143,12241,16381,131071,499423,524287],[],5444544753331172061390993150104193574583,133,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x954 : PLift (Dead s954) := ⟨endWheel 10577406 [892351,1048573,1566847,1572607,3109213,3120643,4194271,4600447] emptyKnown (by decide +kernel)⟩
def s955 : Node := ⟨[73,127,191,6143,12241,16381,131071,499423,579583],[],21267756812868143482961632159463861909,125,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x955 : PLift (Dead s955) := ⟨endWheel 4194270 [892351,1566847,1572607,3109213,3120643] emptyKnown (by decide +kernel)⟩
def s956 : Node := ⟨[73,127,191,283,6143,12241,16381,131071,499423],[],10384664798728887157970716706888009,114,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x956 : PLift (Dead s956) := ⟨endWheel 4194270 [892351,1566847,1572607,3109213,3120643] emptyKnown (by decide +kernel)⟩
def s957 : Node := ⟨[73,127,191,6143,12241,15607,16381,131071,524287,579583],[],348450960710309622787735531364205625691747,139,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x957 : PLift (Dead s957) := ⟨endWheel 3120642 [892351,1048573,1566847,1572607,3109213] emptyKnown (by decide +kernel)⟩
def s958 : Node := ⟨[73,127,191,283,6143,12241,15607,16381,131071,524287],[],170142364218787685713571922185554428047,128,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x958 : PLift (Dead s958) := ⟨endWheel 3120642 [892351,1048573,1566847,1572607,3109213] emptyKnown (by decide +kernel)⟩
def s959 : Node := ⟨[73,127,191,6143,12241,15607,16381,131071,579583],[],664618731172639456610092432893063581,120,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x959 : PLift (Dead s959) := ⟨endWheel 4194270 [892351,1566847,1572607,3109213,3120643] emptyKnown (by decide +kernel)⟩
def s960 : Node := ⟨[73,127,191,283,6143,12241,15607,16381,131071],[],324521424751686930466656472858481,109,892351⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x960 : PLift (Dead s960) := ⟨endRun 2 (by decide +kernel)⟩
def s961 : Node := ⟨[73,127,191,283,6143,12241,15607,16381,131071],[],324521424751686930466656472858481,109,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x961 : PLift (Dead s961) := ⟨endWheel 892350 [391711,499423,524287,579583,783421] (addKnown x779.down (addKnown x808.down (addKnown x814.down (addKnown x822.down (addKnown x823.down (addKnown x824.down (addKnown x825.down (addKnown x939.down (addKnown x940 (addKnown x943.down (addKnown x944.down (addKnown x945.down (addKnown x946.down (addKnown x947.down (addKnown x948.down (addKnown x953.down (addKnown x954.down (addKnown x955.down (addKnown x956.down (addKnown x957.down (addKnown x958.down (addKnown x959.down (addKnown x960.down emptyKnown))))))))))))))))))))))) (by decide +kernel)⟩
def s962 : Node := ⟨[127,6143,12241,15607,16381,149503,216211],[],20282514316245993209697349402927,105,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v962 : OMA.SixtyOneDivision.WindowCase := ⟨s962,306875015040,[391711,499423,524287,783421,1048573,1566847,1572607,1729687,3109213,3120643,3459373,6267367,16777183,25161727,27675007,33548287,49930303,55350013,63926143,66572383,100278271,100646911,151895047,200555743,792643321,802224127,1604445943,1604452351,2147477503,2147483647,4261412863,6391074847,6417809407,8182546303,12682296961,12882796543,12882804607,14169595903,14694350863,17042530303,25470664831,38581341937,51333041413,51342344191,51342474751,97815186943,101882659327,113356826623,195629874463,226713657343,249423832351,272729643007,305598327703],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h962 : PLift (OMA.SixtyOneDivision.header v962=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b962_0 : PLift (OMA.SixtyOneDivision.piece v962 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b962_1 : PLift (OMA.SixtyOneDivision.piece v962 1 1=true) := ⟨by decide +kernel⟩
lemma x962 : Dead s962 := OMA.SixtyOneDivision.close_halves v962 emptyKnown h962.down b962_0.down b962_1.down
def s963 : Node := ⟨[283,6143,12241,15607,16381,149503,388111],[],81130223461839616418093770702183,107,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v963 : OMA.SixtyOneDivision.WindowCase := ⟨s963,51342474750,[391711,499423,524287,579583,776221,783421,1048573,1566847,1572607,3104887,4636663,6209773,6267367,16777183,25161727,27815503,33548287,63926143,99356287,100278271,100646911,198712831,200555743,222524023,338474791,397425151,397425661,593492863,794851327,802224127,878683303,1186985983,1312175911,1604445943,1604452351,2147477503,2147483647,2261391871,3179401207,6417809407,8182546303,10497405031,10831193311,12715292581,12717604831,12717621247,12882796543,12882804607,14694350863,20994814591,25430585161,25435242493,28117856671,51333041413,51342344191],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h963 : PLift (OMA.SixtyOneDivision.header v963=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b963_0 : PLift (OMA.SixtyOneDivision.piece v963 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b963_1 : PLift (OMA.SixtyOneDivision.piece v963 1 1=true) := ⟨by decide +kernel⟩
lemma x963 : Dead s963 := OMA.SixtyOneDivision.close_halves v963 emptyKnown h963.down b963_0.down b963_1.down
def s964 : Node := ⟨[191,6143,149503,783421,16777183,33548287,63926143,593492863,2147483647,4261412863],[],6901746348974875589704154332374588707473344073350890150049937885582307,233,4709996167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x964 : PLift (Dead s964) := ⟨endWheel 781433172030 [8182546303,14694350863,29240394751,410738229247,467846316031] emptyKnown (by decide +kernel)⟩
def s965 : Node := ⟨[127,191,6143,149503,783421,16777183,33548287,63926143,593492863,2147483647],[],205688069778515895912718466915551891656528915235398314199048803,208,4709996167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x965 : PLift (Dead s965) := ⟨endWheel 467846316030 [8182546303,14694350863,29240394751,305174018047,410738229247] emptyKnown (by decide +kernel)⟩
def s966 : Node := ⟨[191,499423,783421,16777183,33548287,100646911,151895047,593492863],[],98079714629211455641297495617907729625696457750635012011,187,4709996167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x966 : PLift (Dead s966) := ⟨endRun 2 (by decide +kernel)⟩
def s967 : Node := ⟨[16381,149503,391711,499423,579583,1048573,1572607,99356671],[],11692013101615013925836002234469427781550071266569,164,4709996167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x967 : PLift (Dead s967) := ⟨endWheel 1642955014110 [12717653887,12882796543,25435307773,51342344191,1254122061823] emptyKnown (by decide +kernel)⟩
def s968 : Node := ⟨[191,16381,499423,1572607,151895047,802224127,1186985983,2147477503,2147483647],[],421249166975320210771194821533741754091375132921939176029906490869,219,4709996167⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x968 : PLift (Dead s968) := ⟨endRun 2 (by decide +kernel)⟩
def s969 : Node := ⟨[127,191,283,6143,12241,15607,16381,149503],[],5070652031284461340837287775721,103,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def v969 : OMA.SixtyOneDivision.WindowCase := ⟨s969,4709996166,[391711,499423,524287,579583,783421,1048573,1566847,1572607,3109213,3120643,4600447,4636663,6267367,16777183,25161727,27815503,33548287,47694991,49930303,55350271,63926143,66572383,99356671,100278271,100646911,147214303,150184063,151895047,200555743,222524023,294428671,338474791,442802167,593492863,792643321,802224127,1121862373,1177499041,1177714687,1186985983,1312175911,1526239711,1604445943,1604452351,1759814557,2147477503,2147483647,2261391871,2354998081,2603853001,2656380631,3052479487,3204439087,3541768771,4261412863],[s964,s965,s966,s967,s968]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def h969 : PLift (OMA.SixtyOneDivision.header v969=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b969_0 : PLift (OMA.SixtyOneDivision.piece v969 1 0=true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def b969_1 : PLift (OMA.SixtyOneDivision.piece v969 1 1=true) := ⟨by decide +kernel⟩
lemma x969 : Dead s969 := OMA.SixtyOneDivision.close_halves v969 (addKnown x964.down (addKnown x965.down (addKnown x966.down (addKnown x967.down (addKnown x968.down emptyKnown))))) h969.down b969_0.down b969_1.down
def s970 : Node := ⟨[73,127,6143,12241,15607,16381,216211],[],9903637686775231963959964057,94,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x970 : PLift (Dead s970) := ⟨endWheel 3109212 [391711,499423,524287,783421,1048573,1566847,1572607,1729687] emptyKnown (by decide +kernel)⟩
def s971 : Node := ⟨[127,283,6143,12241,15607,16381,223087],[],39614556394345643141706134599,96,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x971 : PLift (Dead s971) := ⟨endWheel 6267366 [391711,499423,524287,579583,783421,1048573,1566847,1572607,3109213,3120643,4600447,4636663] emptyKnown (by decide +kernel)⟩
def s972 : Node := ⟨[73,283,6143,12241,15607,16381,388111],[],39614631898452151451949761953,96,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x972 : PLift (Dead s972) := ⟨endWheel 1572606 [391711,499423,524287,579583,776221,783421,1048573,1566847] emptyKnown (by decide +kernel)⟩
def s973 : Node := ⟨[73,127,191,283,6143,12241,15607,16381],[],2475920873051147320663277711,92,391711⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x973 : PLift (Dead s973) := ⟨endWheel 1572606 [391711,499423,524287,579583,783421,892351,1048573,1566847] emptyKnown (by decide +kernel)⟩
def s974 : Node := ⟨[73,127,191,283,6143,12241,15607,16381],[],2475920873051147320663277711,92,18541⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
def x974 : PLift (Dead s974) := ⟨endWheel 391710 [71881,74167,97927,131071,149503,216211,223087,388111] (addKnown x542.down (addKnown x543.down (addKnown x544 (addKnown x545 (addKnown x551 (addKnown x557.down (addKnown x570.down (addKnown x593.down (addKnown x613 (addKnown x754.down (addKnown x961.down (addKnown x962 (addKnown x963 (addKnown x969 (addKnown x970.down (addKnown x971.down (addKnown x972.down (addKnown x973.down emptyKnown)))))))))))))))))) (by decide +kernel)⟩
end OMA.QA1531

namespace OMA.SixtyOneDivision
open Finset ElevenPartitionStart ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem final_slice :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1.H4 := by
  intro a R ha pr bal no total
  let s : Node := ⟨[73,127,191,283,6143,12241,15607,16381],[],2475920873051147320663277711,92,18541⟩
  have r : Realizes true a s R := normalized_realizes (Or.inl rfl) (by decide +kernel)
    (by decide) (by
      intro z hz
      change z ∈ ([73, 127, 191, 283, 6143, 12241, 15607, 16381] : List ℕ) at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [s]) (by decide) (by decide)
    (fun p hp => ⟨(pr p hp).1,(pr p hp).2⟩) bal (fun p hp => (no p hp).2.2) total
  exact OMA.QA1531.x974.down ha _ r

end OMA.SixtyOneDivision

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1.H4 := OMA.SixtyOneDivision.final_slice
