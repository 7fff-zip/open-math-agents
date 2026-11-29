import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R1

/-!
# One supplier case in the q = 53, exponent-eleven balance

The two supplier commitments are followed only until all remaining prime
states can be closed without a membership assumption. The ternary profiles
[2] and [1,1] are both handled. The underlying finite census and its
soundness come from @kaleidoKurt, revision
d2b15779c116fcfd970663586039ca67860f14ee (research/erdos1052-e11).
The q = 53 normalization, finite-window bounds, supplier routing and the
certified continuations are by @RGerhardt-Pressmind with Codex.
-/

/-
# Two certified partitions in the exponent-eleven branch of Erdős problem 1052

This file is self-contained over the accepted parent reduction. It covers the
normalized balance with five factors of three remaining, at exponent a ≥ 262.
If 37 is present, its removal leaves at least two primes with successors divisible
by three. If 37 is absent, removing the forced 23 and 31 still leaves at least
two such primes. The exact partitions [5] and [4], respectively, are excluded.

The proof classifies the remaining three-adic valuations, enumerates all possible
least primes in a finite interval, and bounds the weight of every possible
completion. The recursive Boolean checker has a proved soundness theorem.
Two closed kernel computations finish the single-part jobs. The theorem
`OMA.ElevenVerifiedCensus.normalized_from_remaining` identifies the six present
jobs and four absent jobs still required for this route to the full bound.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

Verified with Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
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

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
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

/-- The entries count parts of size one through five, in that order. -/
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

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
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

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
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

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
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

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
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

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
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

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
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

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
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

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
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

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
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

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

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

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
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

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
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

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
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

/- The integer horizon in the exponent-eleven partition search. -/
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

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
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

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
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

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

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

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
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

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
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

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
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

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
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

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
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

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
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

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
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

/- Equality of the executable per-node rational weight and the graph bound. -/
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

/- Soundness of the sorted candidate catalog at every admissible search node. -/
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

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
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

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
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

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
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

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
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

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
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

private theorem initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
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

theorem absent_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    let parts := encode (partition S)
    parts∈jobs false ∧ Realizes false a (start false parts) S := by
  obtain ⟨s,mem⟩ := absent_state h bal no257 budget h23 h31
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([19,23,31]:List ℕ).toFinset=({19,23,31}:Finset ℕ) := by decide
  apply initialNode (opens:=[19,23,31]) (b:=4)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded false).toFinset=fixedAbsent by decide] using absent_exclusions h no37

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- A checked root replay excludes precisely its input partition under the
original normalized balance. Both branches use the proved analytic cap. -/
theorem present_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) {parts : List ℕ} {fuel : ℕ}
    (data : encode (partition (T.erase 37))=parts) (yes : run true fuel (start true parts)=true) :
    False := by
  obtain ⟨_,r⟩ := present_start h bal no257 budget h37
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

theorem absent_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T)
    {parts : List ℕ} {fuel : ℕ} (data : encode (partition ((T.erase 23).erase 31))=parts)
    (yes : run false fuel (start false parts)=true) : False := by
  obtain ⟨_,r⟩ := absent_start h bal no257 budget no37 h23 h31
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

/-- All twelve successful root jobs imply the desired exponent-eleven
exclusion. The computation premise requires a Lean proof for each job. -/
theorem normalized_exclusion
    (complete : ∀ present : Bool, ∀ parts ∈ jobs present, ∃fuel,run present fuel (start present parts)=true)
    {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (without37 : 37∉T → 23∈T ∧ 31∈T) : False := by
  by_cases h37 : 37∈T
  · obtain ⟨mem,r⟩ := present_start h bal no257 budget h37
    obtain ⟨f,y⟩ := complete true _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r
  · obtain ⟨h23,h31⟩ := without37 h37
    obtain ⟨mem,r⟩ := absent_start h bal no257 budget h37 h23 h31
    obtain ⟨f,y⟩ := complete false _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r

end OMA.ElevenReplaySound

/-
# Closed finite catalogs of possible primes in a census state
A catalog may contain new primes in addition to the old open slots. Finite
closure under the successor formula proves its completeness by strong
induction. No bound on the number of new odd factors is required.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenReplaySound ElevenPartitionBridge ElevenCensusReplay

/-- A lower bound on every actual remaining prime changes only the search floor. -/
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

/-- Every actual prime up to H belongs to K provided the eligible generated
successors of the old primes together with K up to H already belong to K.
The certificate may use any independently proved primality rejection. -/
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

/-
# Checking whole finite intervals of residual primes
These bounds apply to the remaining list during a window scan, even when some
admissible primes in the list are ultimately absent.
-/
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

/-- A state with no remaining three-adic charge can be rejected before
splitting further when even all catalog entries and the far tail fall short. -/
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

/-
# A sound executable scan of an entire window
Each selected candidate must consume a divisor of the current odd denominator.
Skipping an absent candidate leaves the arithmetic state unchanged. At the
end all remaining members exceed W. Either operation preserves realizability.
-/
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

/- The earlier cap can be used at any larger verified right endpoint.
The original state ensures that an actual least prime occurs by the default
horizon. The longer list sharpens the cap for suppliers beyond that horizon. -/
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

/- From a finite, independently generated list of window exits to a proof
that the original arithmetic state is impossible. -/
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

private theorem coarse_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : coarseCut W s K=true) : False := by
  simp only [coarseCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at cut
  rcases cut with big|⟨parts,low⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  · exact excludes_coarse r ha hw parts _ (fun p hp top => List.mem_toFinset.mpr (complete p hp top)) low

private def eqNode (a b : Node) : Bool :=
  a.first==b.first && a.twos==b.twos && a.denominator==b.denominator &&
    a.parts==b.parts && a.openPrimes==b.openPrimes

private theorem eqNode_eq {s t : Node} (h : eqNode s t=true) : s=t := by
  cases s
  cases t
  simp only [eqNode,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def exits (side : Bool) (children : List Node) (s : Node) : Bool :=
  run side 1 s || wideReject side s (ceiling s*64) || children.any (eqNode s)

private theorem exits_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    {children : List Node} (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : exits side children s=true) : False := by
  simp only [exits,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with (trivial|wide)|⟨n,hn,eq⟩
  · exact ElevenReplayCap.closed_of_replay ha 1 s S trivial r
  · exact wide_sound r ha _ wide
  · exact closed n hn S ((eqNode_eq eq) ▸ r)

def windowCertificate (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    closedCatalog side s W K && scan W (coarseCut W) (exits side children) K s

theorem windowCertificate_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : windowCertificate side s W K children=true) : False := by
  simp only [windowCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := catalog_complete r K lower limit nd pos (by
    intro p hp pr exc
    have hit := List.all_eq_true.mp covered p hp
    simp only [Bool.or_eq_true,List.contains_iff_mem] at hit
    exact hit.elim (fun alt => alt.elim (fun h => (exc h).elim) (fun h => (excludesComposite_sound h pr).elim)) id)
  exact scan_sound limit (fun _ _ _ real complete hc => coarse_sound real ha hw complete hc)
    (fun _ _ real hit => exits_sound real ha closed hit) K s S r ord below allS scanOK

theorem children_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    {ps : List ℕ} (safe : hasWindow s=true)
    (choicesEq : choices side s (floor s) (ceiling s)=ps)
    (closed : ∀ p∈ps, ∀ U, ¬Realizes side a (after s p) U) : False := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos<2*s.denominator ∧
      2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128 := of_decide_eq_true safe
  obtain ⟨p,hp,hs,least,short⟩ := next_live r ha up gap limit
  exact closed p (choicesEq ▸ hp) _ (after_realizes r hs least short)

end OMA.SixtyOneWindow

/- Natural-number arithmetic for the finite-window weight comparison.
The kernel can compare two products directly, without computing a quotient
or normalizing an intermediate rational for each possible subset.
-/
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

/- A prime-preserving gcd sieve and lower-window generator for checking the finite catalog. -/

/- Exact lower-window acceleration for kaleidoKurt's candidate list. -/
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
set_option maxRecDepth 100000 in
private def factors127 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
set_option maxRecDepth 100000 in
private theorem wheel127_coprime {p : ℕ} (hp : p.Prime) (h : 127 < p) : Nat.Coprime p wheel127 := by
  have e : factors127.prod = wheel127 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors127 (by decide +kernel)
def wheel1021 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
set_option maxRecDepth 100000 in
private def factors1021 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021]
set_option maxRecDepth 100000 in
private theorem wheel1021_coprime {p : ℕ} (hp : p.Prime) (h : 1021 < p) : Nat.Coprime p wheel1021 := by
  have e : factors1021.prod = wheel1021 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors1021 (by decide +kernel)
def wheel8191 : ℕ := 16255178265053877384476057227203628360596426037712774238424901128382017272219718481680189944001603471361614497372026729071330276912666363905596937518451126264972166011215972518559136741738897083235675474633868732995335758866861881163272621901774166694814870499590268768968879145866618265294908328048113038869956550810611564107105605254604030808978555419838586876734612530993245604520077477858923073371640650665958734995577575314691979535074165021966765788768541058686364449086549124285976623209800850818847019225689360302265339395286248947605587045759434740073815282762189528414642504325605258289017326737679479990447260662939568930356828898799801647788083107178503742043976388972409835326468665417347658330163101456059365867331563801537462941685419893087707841254162921593613458604254612933964356300319288272776886587522371491308172906302038530486868082642950736829404992163662386988338568594329153458366132216390288298553213377389661351859584498644023931367739939674166403623325502067183846343629783651668929439887137020271570745611693110128996936952901897797159691665592631415531720210670582235794632053040945388096911228491550318039769504381975888755388432712659174066991213500517981813858989891897157745845267754190409169624829943727380155411917553612104019794378090124209597839277942193194598065201765781835968137879748000120393702721235572023796950662531803202935629184807053110378168317417682544516947721446491933324718474306684593011184736424097521846845138717107687104317495106765982941270054059761630950806097626439061696535501990066206453115955157514128671355118122714667438226942214955830541816620531067132522842907031465554017639496189289065899219793121626770457387105917377982731476348097083815709107484265710980565777236399104537865740351479267529615464505935271771997054365397019968177584200153592841649549373019524975351033560635001313054382445406358946736336819539068781450641914321187111958007863012829683076030767536938852214813317547870487964376903074285610560893230570665753348322493277432676481958657366185328074024907316968260695405502183553266811407879635266685429868894808136357932080246516714012606646316036916104315572111849176810796651720756120619468564791066810993618401839920064015042687995052187760241651508318572750675783064422411292927360618268844539118675316874865174360542447454584126237161412776127380324165951338325247226202212446423012582191528575321784117520230880388631228840165858563091023244864638851277814112751018782589055988345739237020951050218598888227833540010861599458893312578411457219026794056059197902656042194910219620637249105638327388342489041686681179980011859025368822604399806811534335486244738477024671776834662085994389150996627532935296047233514106131891076500508563985803602955458864466773912863370462608437306709273873707446148287830072103827576762937763360669584655797918069727017050331462505290184616306726894376828381198026409151185939162154691298356758070101783073039865184250604512019248733601709724912114448481184011039949291166425404786230718331247891911805125193879073101221707971734501593011162285929335931904039292661800813826651321625084468171508501867827160832607679511473282258856724826178724246868776920970482596550443277328522413635502598663652248369343022592222713629659282806128273654229865485861315089469126983291209348314202417004645676220196954138466343596836847312709608667801185237001319385724657760263230183318266553836195685030467438807572622451027429885228383543608531294475879343639676125007180695485871042482210
set_option maxRecDepth 100000 in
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

/- Integer comparisons for the certified window traversal. -/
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
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameNode eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow

/- The number of long paths can be increased only by Mersenne primes.
An ordinary prime in the window consumes a distinct old or smaller prime.
The resulting tail bound uses the actual Mersenne entries of the catalog. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def binaryRoot (p : ℕ) : Bool := p+1 == 2^(p+1).log2

theorem tight_window_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card) *
        (((W:ℚ)+1)/(W-3))) := by
  classical
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let pool := s.openPrimes.toFinset ∪ small
  let spent := small.biUnion used
  let O := pool \ spent
  have ss : small⊆S := filter_subset _ _
  have sk : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have farS : far⊆S := sdiff_subset
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨farS hp,le⟩)
  obtain ⟨edges,unique,square⟩ := graph r.state
  have spentPool : spent⊆pool := by
    intro c hc
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
    obtain ⟨pp,n2,n3,dv⟩ := used_iff.mp hc
    rcases mem_union.mp (edges _ (ss hp) _ pp n2 n3 dv) with old|future
    · exact mem_union_left _ old
    · have pg := (r.state.future p (ss hp)).1
      have five := (r.state.future p (ss hp)).2
      have odd := Nat.odd_iff.mp (pg.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pp).mpr n2.symm
      have hl := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even dv)
      exact mem_union_right _ (mem_filter.mpr ⟨future,(show c≤p by omega).trans (mem_filter.mp hp).2⟩)
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact disjoint_left.mp r.state.disjoint ho (farS hf)
    · exact (mem_sdiff.mp hf).2 hs
  have oldPrime (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact r.state.old _ ho
    · exact r.state.future _ (ss hs)
  have totals : ∑p∈S,cost p = 0 := by simpa only [parts,List.sum_nil] using r.state.total
  have zero {p : ℕ} (hp : p∈S) : cost p=0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans totals.le)
  have no3 : (far.filter (fun p => 3∣p+1)).card ≤ 0 := by
    suffices far.filter (fun p => 3∣p+1) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hf,hd⟩ := mem_filter.mp hp
    have pos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    exact (Nat.not_lt_of_ge (zero (farS hf)).le) pos
  have futureEdges (p : ℕ) (hp : p∈far) (c : ℕ) (pc : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (dv : c∣p+1) : c∈O∪far := by
    have fresh : c∉spent := by
      intro hc
      obtain ⟨q,hq,child⟩ := mem_biUnion.mp hc
      have eq := unique p (farS hp) q (ss hq) c pc c2 c3 dv (used_iff.mp child).2.2.2
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
    rcases mem_union.mp (edges p (farS hp) c pc c2 c3 dv) with old|future
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ old,fresh⟩)
    · by_cases hs : c∈small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ hs,fresh⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨future,hs⟩)
  have cap := geometric_far_weight O far W 0 hw oldPrime (fun p hp => r.state.future _ (farS hp))
    dis futureEdges (fun p hp q hq => unique p (farS hp) q (farS hq)) no3 tail
  let roots := small.filter (fun p => binaryRoot p=true)
  have rootsK : roots⊆ K.filter (fun p => binaryRoot p=true) := by
    intro p hp
    obtain ⟨hs,yes⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨sk hs,yes⟩
  have consumes (p : ℕ) (hp : p∈small\roots) : (used p).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro em
    have hs := (mem_sdiff.mp hp).1
    have shape := candidate_shape (square p (ss hs))
    rw [em,prod_empty,mul_one,zero (ss hs),pow_zero,mul_one] at shape
    apply (mem_sdiff.mp hp).2
    apply mem_filter.mpr
    refine ⟨hs,?_⟩
    have lg := congrArg Nat.log2 shape
    rw [Nat.log2_two_pow] at lg
    exact beq_iff_eq.mpr (shape.trans (congrArg (fun k : ℕ => 2^k) lg.symm))
  let choose (p : ℕ) : ℕ := if hn : (used p).Nonempty then (used p).min' hn else 0
  have member (p : ℕ) (hp : p∈small\roots) : choose p∈used p := by
    simp only [choose,dif_pos (consumes p hp)]
    exact min'_mem _ _
  have inject : (small\roots).card ≤ spent.card := by
    apply card_le_card_of_injOn choose
    · intro p hp
      exact mem_biUnion.mpr ⟨p,(mem_sdiff.mp hp).1,member p hp⟩
    · intro p hp q hq eq
      obtain ⟨pc,c2,c3,dv⟩ := used_iff.mp (member p hp)
      exact unique p (ss (mem_sdiff.mp hp).1) q (ss (mem_sdiff.mp hq).1) _ pc c2 c3 dv
        ((eq.symm ▸ used_iff.mp (member q hq)).2.2.2)
  have cardO : O.card ≤ s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card := by
    have c1 := card_sdiff_add_card_eq_card spentPool
    have c2 := card_sdiff_add_card_eq_card (show roots⊆small from filter_subset _ _)
    have c3 : pool.card ≤ s.openPrimes.toFinset.card+small.card := card_union_le _ _
    have c4 := card_le_card rootsK
    change (pool\spent).card ≤ _
    omega
  have wpos : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ)≤((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0≤((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := cap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base
    (by simpa only [Nat.add_zero] using cardO)) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le sk (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) ss,mul_comm]
  exact mul_le_mul smallCap farCap
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
end OMA.SixtyOneWindow

/- Natural-number arithmetic for the finite-window weight comparison.
The kernel can compare two products directly, without computing a quotient
or normalizing an intermediate rational for each possible subset.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem excludes_tight {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card) * (((W:ℚ)+1)/(W-3))) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := tight_window_bound r hw parts K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)


private theorem tight_cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem tight_ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

def rootCountCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (s.parts.isEmpty && !(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3)))

theorem rootCountCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : rootCountCut W s K=true) : False := by
  simp only [rootCountCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨⟨parts,nz⟩,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card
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
  apply excludes_tight r ha hw parts V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [tight_ratio_prod V pos,div_pow]
  exact tight_cross c e h (by positivity) low
private theorem sameNodeTight {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def tightWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (rootCountCut W) (exits side children) K s

theorem tightWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : tightWindow side s W K children=true) : False := by
  simp only [tightWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => rootCountCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameNodeTight eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow

/- A prime-preserving wheel may skip either Fermat test on any chosen candidates. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound ElevenReplayCap

def lightChoices (bypass : ℕ → Bool) (side : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.fastCandidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    Nat.gcd p (wheel p)==1 && (bypass p || !excludesComposite p))).insertionSort (·≤·)

private theorem light_member {side a s S p lo hi} (r : Realizes side a s S) (hp : p∈S)
    {bypass : ℕ → Bool} (h : p∈choices side s lo hi) : p∈lightChoices bypass side s lo hi := by
  simp only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at h
  have cop : Nat.gcd p (wheel p)=1 := wheel_prime (r.state.future p hp).1
  simp only [lightChoices,Core243Event.fastCandidates_eq,List.mem_insertionSort,List.mem_filter,
    Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq]
  exact ⟨h.1,⟨h.2.1,cop⟩,Or.inr h.2.2⟩

private theorem light_catalog {side a s S lo hi} (bypass : ℕ → Bool) (r : Realizes side a s S)
    (lo2 : 2≤lo) (lower : ∀ p∈S,lo≤p) (lim : hi+1<2^128) :
    Cata s.openPrimes.toFinset S ((lightChoices bypass side s lo hi).map (tag s)) hi := by
  have orig := choices_catalog (present:=side) r.state r.nodup lo2 lower lim
    (fun p hp raw cap => choice_mem r hp raw cap)
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    simp only [lightChoices,Core243Event.fastCandidates_eq,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp high old
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (orig.cover p hp high old)
    have same : t=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst t
    exact List.mem_map.mpr ⟨p,light_member r hp ht,eq⟩

def lightReject (bypass : ℕ → Bool) (side : Bool) (s : Node) (hi : ℕ) : Bool :=
  decide (2*s.denominator≤2^s.twos) ||
    (hasWindow s && decide (ceiling s≤hi ∧ hi+1<2^128) &&
      match lightChoices bypass side s (floor s) hi with
      | [] => true
      | h::t => let v := cap (h::t) s h hi
                decide (2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold)))

theorem light_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (bypass : ℕ → Bool) (hi : ℕ) (yes : lightReject bypass side s hi=true) : False := by
  simp only [lightReject,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  rcases yes with up|⟨⟨safe,cover,lim⟩,yes⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) up
  obtain ⟨lower,p,hp,bound⟩ := window_data r ha safe
  have cat : Cata s.openPrimes.toFinset S ((lightChoices bypass side s (floor s) hi).map (tag s)) hi :=
    light_catalog bypass r (r.first_two.trans (le_max_left _ _)) lower lim
  cases head : lightChoices bypass side s (floor s) hi with
  | nil =>
    have ne : S.Nonempty := ⟨p,hp⟩
    have mem := min'_mem S ne
    have least := fun q hq => min'_le S q hq
    have orig := cat.cover _ mem ((least p hp).trans (bound.trans cover)) (advance r.state mem least).2.1
    rw [head] at orig
    exact List.not_mem_nil orig
  | cons h t =>
    rw [head] at cat
    let v := cap (h::t) s h hi
    have boundQ := cap_sound r.state cat r.nodup rfl
      (fun j hj => r.counts j (mem_Icc.mp hj).1) (bounded_cost (r.state.total.le.trans r.small))
      ⟨p,hp,bound.trans cover⟩
    have capQ : (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
      change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at boundQ
      by_cases zero : v.denominator=0
      · simp [zero]
      · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
        simpa only [mul_comm] using (le_div_iff₀ pos).mp boundQ
    have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
    have compared : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤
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
      2^s.twos*v.numerator*(threshold+1) by exact_mod_cast compared)) islow

end OMA.SixtyOneWindow

/- Integer comparisons for the certified window traversal. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
private theorem sameLight {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def lightMatch (s n : Node) : Bool :=
  s.first==n.first && s.twos==n.twos && s.denominator==n.denominator &&
          s.parts==n.parts && s.openPrimes==n.openPrimes

def earlyExits (side : Bool) (children : List Node) (s : Node) : Bool :=
  children.any (lightMatch s) || lightReject (fun _ => true) side s (ceiling s) ||
    lightReject (fun _ => true) side s (ceiling s*64) || exits side children s

def lightWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (integerCut W) (earlyExits side children) K s

theorem lightWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : lightWindow side s W K children=true) : False := by
  simp only [lightWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => integerCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [earlyExits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with ((⟨n,hn,eq⟩|quick)|wide)|old
      · exact closed n hn _ ((sameLight eq) ▸ real)
      · exact light_sound real ha _ _ quick
      · exact light_sound real ha _ _ wide
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at old
      rcases old with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameLight eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow

/- Restore the q=53 H4 equation as one of the two exact census states after
31 and 53. The normalized balance is the reconstruction of Q53Tail. -/
namespace OMA.ElevenQ53Window
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

/-- Advance through the two least primes reconstructed from the H4 balance. -/
theorem advance_q53 {a : ℕ} {R : Finset ℕ} {parts : List ℕ}
    (lower : ∀ p ∈ R, 53 < p)
    (r : Realizes true a (start true parts) (insert 31 (insert 53 R))) :
    Realizes true a (after (after (start true parts) 31) 53) R := by
  have h53 : 53 ∉ R := fun h => (Nat.lt_irrefl 53) (lower 53 h)
  have h31 : 31 ∉ insert 53 R := by
    intro h
    obtain h | h := Finset.mem_insert.mp h
    · omega
    · have := lower 31 h
      omega
  have least31 (p : ℕ) (h : p ∈ insert 31 (insert 53 R)) : 31 ≤ p := by
    simp only [Finset.mem_insert] at h
    rcases h with rfl | rfl | h
    · decide
    · decide
    · have := lower p h
      omega
  have least53 (p : ℕ) (h : p ∈ insert 53 R) : 53 ≤ p := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact le_rfl
    · exact (lower p h).le
  have r31 := after_realizes r (Finset.mem_insert_self 31 _) least31 (by decide)
  rw [Finset.erase_insert h31] at r31
  have r53 := after_realizes r31 (Finset.mem_insert_self 53 _) least53 (by decide)
  rwa [Finset.erase_insert h53] at r53


theorem q53_realizes
    {a : ℕ} {R : Finset ℕ} (_ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5) :
    Realizes true a ⟨[37,31,53],[2],140609583,28,54⟩ R ∨
    Realizes true a ⟨[37,31,53],[1,1],140609583,28,54⟩ R := by
  have reduced : (2^a+1)*2^28*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^2*257*37*31*53)*(∏ r ∈ R, r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
    calc
      _ = (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) := by ring
      _ = 2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r) := bal
      _ = _ := by ring
  have remaining : (∑ r ∈ R, cost r) = 2 := by
    change (∑ r ∈ R, cost r) + cost 53 = 5 at budget
    rw [show cost 53 = 3 by decide +kernel] at budget
    omega
  let S := insert 31 (insert 53 R)
  let T := insert 37 S
  have outside {p : ℕ} (small : p ≤ 53) : p ∉ R :=
    fun hp => (Nat.not_lt_of_ge small) ((prime p hp).1)
  have h53 : 53 ∉ R := outside (by decide)
  have h31 : 31 ∉ insert 53 R := by simp [outside (p := 31) (by decide)]
  have h37 : 37 ∉ S := by simp [S,outside (p := 37) (by decide)]
  have members {p : ℕ} (hp : p ∈ T) : p = 37 ∨ p = 31 ∨ p = 53 ∨ p ∈ R := by
    simpa only [T,S,mem_insert] using hp
  have initial : InitialPrime T := by
    intro p hp
    obtain rfl | rfl | rfl | hr := members hp
    · decide
    · decide
    · decide
    · obtain ⟨_,pr,n2,ofr⟩ := prime p hr
      refine ⟨pr,n2,?_⟩
      exact fun hp => ofr ((show ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ) ⊆
        {3,5,7,11,17,19,37,43,67,83,257,331,661} by decide +kernel) hp)
  have balance : ElevenPartitionStart.balance a T := by
    unfold ElevenPartitionStart.balance
    simp only [T,prod_insert h37,S,prod_insert h31,prod_insert h53]
    calc
      _ = (19*27)*((2^a+1)*2^28*(∏ r ∈ R, (r+1))) := by ring
      _ = (19*27)*(2^(a+1)*(3^2*257*37*31*53)*(∏ r ∈ R, r)) :=
        congrArg ((19*27) * ·) reduced
      _ = _ := by ring
  have no257 : ∀ p ∈ T, ¬257 ∣ p+1 := by
    intro p hp
    obtain rfl | rfl | rfl | hr := members hp
    · decide
    · decide
    · decide
    · exact (unused p hr).2.2
  have total : ∑ p ∈ T, cost p = 5 := by
    simp only [T,sum_insert h37,S,sum_insert h31,sum_insert h53]
    rw [show cost 37 = 0 by decide +kernel, show cost 31 = 0 by decide +kernel,
      show cost 53 = 3 by decide +kernel, remaining]
    decide
  have present : 37 ∈ T := mem_insert_self _ _
  obtain ⟨allowed,real⟩ := present_start initial balance no257 total present
  have h53set : 53 ∈ T.erase 37 := mem_erase.mpr ⟨by decide,by simp [T,S]⟩
  have pos : 0 < count (T.erase 37) 3 :=
    Finset.card_pos.mpr ⟨53,mem_filter.mpr ⟨h53set,by decide +kernel⟩⟩
  have cost3 := real.counts 3 (by decide)
  change (encode (partition (T.erase 37))).count 3 = count (T.erase 37) 3 at cost3
  have profiles : ∀ ps ∈ jobs true, 0 < ps.count 3 → ps = [3,2] ∨ ps = [3,1,1] := by
    decide +kernel
  have e37 : T.erase 37 = S := Finset.erase_insert h37
  have lower (p : ℕ) (hp : p ∈ R) := (prime p hp).1
  obtain h32 | h311 := profiles _ allowed (cost3 ▸ pos)
  · rw [h32,e37] at real
    exact Or.inl (advance_q53 lower real)
  · rw [h311,e37] at real
    exact Or.inr (advance_q53 lower real)

end OMA.ElevenQ53Window

/- An ordinary finite replay at a terminal window position can discharge that
position directly. Only exceptional continuations need to occur in the list. -/
namespace OMA.SixtyOneWindow
open ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private theorem match_fallback {s t : Node} (h : lightMatch s t=true) : s=t := by
  cases s
  cases t
  simp only [lightMatch,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def ordinaryFallback (s : Node) (k : ℕ) : Bool :=
  run true k s || lightReject (fun _ => true) true s (ceiling s)

theorem ordinaryFallback_sound {a s U k} (r : Realizes true a s U) (ha : 262≤a)
    (ok : ordinaryFallback s k=true) : False := by
  simp only [ordinaryFallback,Bool.or_eq_true] at ok
  exact ok.elim (fun h => ElevenReplayCap.closed_of_replay ha k _ _ h r) (fun h => light_sound r ha _ _ h)

def fallbackExit (quick : Bool) (k : ℕ) (named : List Node) (s : Node) : Bool :=
  named.any (lightMatch s) ||
    (quick && (lightReject (fun _ => true) true s (ceiling s) ||
               lightReject (fun _ => true) true s (ceiling s*64))) ||
    run true 1 s || wideReject true s (ceiling s*64) || (decide (1<k) && run true k s)

theorem fallbackExit_sound {a s U k} (r : Realizes true a s U) (ha : 262≤a) (quick : Bool)
    (named : List Node) (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : fallbackExit quick k named s=true) : False := by
  simp only [fallbackExit,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at ok
  rcases ok with (((⟨n,hn,eq⟩ | ⟨_,quick1|quick2⟩) | one) | wide) | ⟨_,many⟩
  · exact dead n hn U (match_fallback eq ▸ r)
  · exact light_sound r ha _ _ quick1
  · exact light_sound r ha _ _ quick2
  · exact ElevenReplayCap.closed_of_replay ha 1 _ _ one r
  · exact wide_sound r ha _ wide
  · exact ElevenReplayCap.closed_of_replay ha k _ _ many r

def fallbackWindow (s : Node) (w fuel : ℕ) (catalog : List ℕ) (named : List Node) : Bool :=
  hasWindow s && decide (4≤w ∧ w+1<2^128 ∧ (s.openPrimes++catalog).Nodup ∧
    (∀ p∈catalog,0<p) ∧ catalog.Pairwise (·≤·) ∧ ∀p∈catalog,p≤w) &&
    wheelCatalog true s w catalog &&
    scan w (rootCountCut w) (fallbackExit (decide (catalog.length≤16)) fuel named) catalog s

theorem fallbackWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w fuel : ℕ) (catalog : List ℕ) (named : List Node)
    (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : fallbackWindow s w fuel catalog named=true) : False := by
  simp only [fallbackWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := ok
  have lower := (window_data r ha window).1
  have allS := wheel_complete r catalog lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => rootCountCut_sound real ha hw complete hc)
    (fun _ _ real => fallbackExit_sound real ha _ named dead) catalog s U r ord below allS scanOK

end OMA.SixtyOneWindow

/- The full-window geometric cutoff counts the remaining ternary supply
budget as additional possible long paths. The finite interval needs no
hypothesis that all remaining primes have zero ternary cost. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem charged_window_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card+s.parts.sum) * (((W:ℚ)+1)/(W-3))) := by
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
  let charged := far.filter (fun p => 3∣p+1)
  have inc : charged⊆S := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have count : charged.card ≤ s.parts.sum := calc
    _ = ∑ p∈charged, (1:ℕ) := by simp
    _ ≤ ∑ p∈charged, cost p := by
      apply sum_le_sum
      intro p hp
      exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp hp).2
    _ ≤ ∑ p∈S, cost p := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
    _ = _ := r.state.total
  obtain ⟨edges,unique,_⟩ := graph r.state
  have ht := geometric_far_weight O far W s.parts.sum hw hpos
    (fun p hp => r.state.future p (mem_sdiff.mp hp).1) dis
    (by
      intro p hp c pc c2 c3 dvd
      rcases mem_union.mp (edges p (mem_sdiff.mp hp).1 c pc c2 c3 dvd) with old|future
      · exact mem_union_left _ (mem_union_left _ old)
      · by_cases sm : c∈small
        · exact mem_union_left _ (mem_union_right _ sm)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨future,sm⟩))
    (fun p hp q hq c pc c2 c3 hd he => unique p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1 c pc c2 c3 hd he)
    count tail
  have cards : O.card ≤ s.openPrimes.toFinset.card+K.card :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_le_card subK) _)
  have wpos : 0 < (W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ) ≤ ((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0 ≤ ((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ base (Nat.add_le_add_right cards s.parts.sum)) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have fpos : (0:ℚ)≤∏p∈far,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have spos : 0≤∏p∈K,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le subK (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) subS,mul_comm]
  exact mul_le_mul smallCap farCap fpos spos

/-- A state with a finite residual three-adic budget can be rejected before
splitting further when even all catalog entries and the far tail fall short. -/
theorem excludes_charged {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card+s.parts.sum) * (((W:ℚ)+1)/(W-3))) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := charged_window_bound r hw K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)

private theorem chargedCross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem chargedProd (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

def chargedIntegerCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (!(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+V.card+s.parts.sum
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3)))

theorem chargedIntegerCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : chargedIntegerCut W s K=true) : False := by
  simp only [chargedIntegerCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨nz,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+V.card+s.parts.sum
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
  apply excludes_charged r ha hw V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [chargedProd V pos,div_pow]
  exact chargedCross c e h (by positivity) low
def chargedWindow (s : Node) (w fuel : ℕ) (catalog : List ℕ) (named : List Node) : Bool :=
  hasWindow s && decide (4≤w ∧ w+1<2^128 ∧ (s.openPrimes++catalog).Nodup ∧
    (∀ p∈catalog,0<p) ∧ catalog.Pairwise (·≤·) ∧ ∀p∈catalog,p≤w) &&
    wheelCatalog true s w catalog &&
    scan w (chargedIntegerCut w) (fallbackExit (decide (catalog.length≤16)) fuel named) catalog s

theorem chargedWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w fuel : ℕ) (catalog : List ℕ) (named : List Node)
    (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : chargedWindow s w fuel catalog named=true) : False := by
  simp only [chargedWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := ok
  have lower := (window_data r ha window).1
  have allS := wheel_complete r catalog lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => chargedIntegerCut_sound real ha hw complete hc)
    (fun _ _ real => fallbackExit_sound real ha _ named dead) catalog s U r ord below allS scanOK

end OMA.SixtyOneWindow

/- The window horizon uses the certified numerical Mersenne tail of
@kaleidoKurt and the number of new binary roots plus unused ternary charges.
Bonds for both are applied to the very same residual set. -/
namespace ElevenForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
theorem mersenne_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (Core243Large.mtDynamic C).val := by
  classical
  let X := C+1
  let M := (Core243Large.mtDynamic C).val
  have x2 : 2≤X := by dsimp [X]; omega
  have geBW {p : ℕ} (two : 2≤p) : (1:ℚ)≤BW p := by
    have twoQ : (2:ℚ)≤p := by exact_mod_cast two
    unfold BW
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (geBW x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨zero_le_one.trans (geBW (x2.trans hle)),B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      exact Core243Large.mersenne_dynamic C R (fun p hp => (hT p (hr hp)).1)
        mers (fun p hp => far p (hr hp)))
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem sharp_root_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.sum) *
        (Core243Large.mtDynamic W).val) := by
  classical
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let pool := s.openPrimes.toFinset ∪ small
  let spent := small.biUnion used
  let O := pool \ spent
  have ss : small⊆S := filter_subset _ _
  have sk : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have farS : far⊆S := sdiff_subset
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨farS hp,le⟩)
  obtain ⟨edges,unique,square⟩ := graph r.state
  have spentPool : spent⊆pool := by
    intro c hc
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
    obtain ⟨pp,n2,n3,dv⟩ := used_iff.mp hc
    rcases mem_union.mp (edges _ (ss hp) _ pp n2 n3 dv) with old|future
    · exact mem_union_left _ old
    · have pg := (r.state.future p (ss hp)).1
      have five := (r.state.future p (ss hp)).2
      have odd := Nat.odd_iff.mp (pg.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pp).mpr n2.symm
      have hl := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even dv)
      exact mem_union_right _ (mem_filter.mpr ⟨future,(show c≤p by omega).trans (mem_filter.mp hp).2⟩)
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact disjoint_left.mp r.state.disjoint ho (farS hf)
    · exact (mem_sdiff.mp hf).2 hs
  have oldPrime (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact r.state.old _ ho
    · exact r.state.future _ (ss hs)
  let smallCharge := small.filter (fun p => 3∣p+1)
  let farCharge := far.filter (fun p => 3∣p+1)
  have chargeSum : smallCharge.card+farCharge.card ≤ s.parts.sum := by
    have sep : Disjoint smallCharge farCharge := by
      apply disjoint_left.mpr
      intro p h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    have inc : smallCharge∪farCharge ⊆ S := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact ss (mem_filter.mp h).1
      · exact farS (mem_filter.mp h).1
    rw [← Finset.card_union_of_disjoint sep]
    calc
      _ = ∑ p∈smallCharge∪farCharge,(1:ℕ) := by simp
      _ ≤ ∑ p∈smallCharge∪farCharge,cost p := by
        apply sum_le_sum
        intro p hp
        obtain h|h := mem_union.mp hp
        · exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp h).2
        · exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp h).2
      _ ≤ ∑ p∈S,cost p := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
      _ = _ := r.state.total
  have futureEdges (p : ℕ) (hp : p∈far) (c : ℕ) (pc : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (dv : c∣p+1) : c∈O∪far := by
    have fresh : c∉spent := by
      intro hc
      obtain ⟨q,hq,child⟩ := mem_biUnion.mp hc
      have eq := unique p (farS hp) q (ss hq) c pc c2 c3 dv (used_iff.mp child).2.2.2
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
    rcases mem_union.mp (edges p (farS hp) c pc c2 c3 dv) with old|future
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ old,fresh⟩)
    · by_cases hs : c∈small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ hs,fresh⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨future,hs⟩)
  have cap := ElevenForest.mersenne_far_weight O far W farCharge.card hw oldPrime (fun p hp => r.state.future _ (farS hp))
    dis futureEdges (fun p hp q hq => unique p (farS hp) q (farS hq)) le_rfl tail
  let roots := small.filter (fun p => binaryRoot p=true ∨ 3∣p+1)
  have rootsCount : roots.card ≤ (K.filter (fun p => binaryRoot p=true)).card+smallCharge.card := by
    apply le_trans _ (card_union_le (K.filter (fun p => binaryRoot p=true)) smallCharge)
    apply card_le_card
    intro p hp
    obtain ⟨hs,h|h⟩ := mem_filter.mp hp
    · exact mem_union_left _ (mem_filter.mpr ⟨sk hs,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
  have consumes (p : ℕ) (hp : p∈small\roots) : (used p).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro em
    have hs := (mem_sdiff.mp hp).1
    have shape := candidate_shape (square p (ss hs))
    have no3 : ¬ 3∣p+1 := fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hs,Or.inr h⟩)
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd no3
    rw [em,prod_empty,mul_one,zero,pow_zero,mul_one] at shape
    apply (mem_sdiff.mp hp).2
    apply mem_filter.mpr
    refine ⟨hs,Or.inl ?_⟩
    have lg := congrArg Nat.log2 shape
    rw [Nat.log2_two_pow] at lg
    exact beq_iff_eq.mpr (shape.trans (congrArg (fun k : ℕ => 2^k) lg.symm))
  let choose (p : ℕ) : ℕ := if hn : (used p).Nonempty then (used p).min' hn else 0
  have member (p : ℕ) (hp : p∈small\roots) : choose p∈used p := by
    simp only [choose,dif_pos (consumes p hp)]
    exact min'_mem _ _
  have inject : (small\roots).card ≤ spent.card := by
    apply card_le_card_of_injOn choose
    · intro p hp
      exact mem_biUnion.mpr ⟨p,(mem_sdiff.mp hp).1,member p hp⟩
    · intro p hp q hq eq
      obtain ⟨pc,c2,c3,dv⟩ := used_iff.mp (member p hp)
      exact unique p (ss (mem_sdiff.mp hp).1) q (ss (mem_sdiff.mp hq).1) _ pc c2 c3 dv
        ((eq.symm ▸ used_iff.mp (member q hq)).2.2.2)
  have cardO : O.card+farCharge.card ≤ s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.sum := by
    have c1 := card_sdiff_add_card_eq_card spentPool
    have c2 := card_sdiff_add_card_eq_card (show roots⊆small from filter_subset _ _)
    have c3 : pool.card ≤ s.openPrimes.toFinset.card+small.card := card_union_le _ _
    change (pool\spent).card+farCharge.card ≤ _
    omega
  have wpos : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ)≤((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0≤(Core243Large.mtDynamic W).val := by
    unfold Core243Large.Frac.val
    positivity
  have farCap := cap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base
    cardO) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le sk (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) ss,mul_comm]
  exact mul_le_mul smallCap farCap
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
theorem excludes_sharp_roots {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.sum) * (Core243Large.mtDynamic W).val) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := sharp_root_bound r hw K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)


private theorem sharp_cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem sharp_ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

private theorem positiveTailDen (W : ℕ) : 0<(Core243Large.mtDynamic W).d := by
  have atLeast := Core243Large.mersenne_dynamic W ∅ (by simp) (by simp) (by simp)
  by_contra! zero
  have z : (Core243Large.mtDynamic W).d = 0 := by omega
  simp [Core243Large.Frac.val,z] at atLeast
  norm_num at atLeast

def sharpRootCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (!(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card+s.parts.sum
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(Core243Large.mtDynamic W).n*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(Core243Large.mtDynamic W).d))

theorem sharpRootCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : sharpRootCut W s K=true) : False := by
  simp only [sharpRootCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨nz,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card+s.parts.sum
  have pos (p : ℕ) (hp : p∈V) : 0<p := by
    by_contra! hp0
    have : p=0 := by omega
    have impossible : K.contains 0=true := List.contains_iff_mem.mpr (this ▸ List.mem_toFinset.mp hp)
    rw [nz] at impossible
    cases impossible
  have c : 0<((∏p∈V,p : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos pos
  have e : 0<((W:ℚ)^k) := pow_pos (by exact_mod_cast (by omega : 0<W)) k
  have h : (0:ℚ)<(Core243Large.mtDynamic W).d := by exact_mod_cast positiveTailDen W
  have low : ((2^s.twos:ℕ):ℚ)*(∏p∈V,(p+1):ℕ)*((W:ℚ)+2)^k*(Core243Large.mtDynamic W).n*(threshold+1) <
      (2*(s.denominator:ℚ)*threshold)*(∏p∈V,p:ℕ)*(W:ℚ)^k*(Core243Large.mtDynamic W).d := by
    have q := (show ((2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(Core243Large.mtDynamic W).n*(threshold+1):ℕ):ℚ) <
      (((2*s.denominator*threshold)*(∏p∈V,p)*W^k*(Core243Large.mtDynamic W).d:ℕ):ℚ) by exact_mod_cast small)
    push_cast at q
    push_cast
    exact q
  apply excludes_sharp_roots r ha hw V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [sharp_ratio_prod V pos,div_pow,Core243Large.Frac.val]
  exact sharp_cross c e h (by positivity) low

end OMA.SixtyOneWindow

/- Finite catalog scan with the dynamic Mersenne tail at every suffix. -/
namespace OMA.SixtyOneWindow
open ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
def sharpWindow (s : Node) (w fuel : ℕ) (catalog : List ℕ) (named : List Node) : Bool :=
  hasWindow s && decide (4≤w ∧ w+1<2^128 ∧ (s.openPrimes++catalog).Nodup ∧
    (∀ p∈catalog,0<p) ∧ catalog.Pairwise (·≤·) ∧ ∀p∈catalog,p≤w) &&
    wheelCatalog true s w catalog &&
    scan w (sharpRootCut w) (fallbackExit (decide (catalog.length≤16)) fuel named) catalog s

theorem sharpWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w fuel : ℕ) (catalog : List ℕ) (named : List Node)
    (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : sharpWindow s w fuel catalog named=true) : False := by
  simp only [sharpWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := ok
  have lower := (window_data r ha window).1
  have allS := wheel_complete r catalog lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => sharpRootCut_sound real ha hw complete hc)
    (fun _ _ real => fallbackExit_sound real ha _ named dead) catalog s U r ord below allS scanOK

end OMA.SixtyOneWindow

/- Kernel verification of a finite plan mixing original census steps, adaptive windows
and previously certified continuations. Numerical search only supplies candidates. -/
namespace OMA.ElevenQ53Window
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow

def mixedWindow (s : Node) (w k : ℕ) (cat : List ℕ) (named : List Node) : Bool :=
  sharpWindow s w k cat named ||
    (if s.parts.isEmpty then fallbackWindow s w k cat named else chargedWindow s w k cat named)

theorem mixedWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w k : ℕ) (cat : List ℕ) (named : List Node) (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : mixedWindow s w k cat named=true) : False := by
  unfold mixedWindow at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with strong | old
  · exact sharpWindow_sound r ha w k cat named dead strong
  · split at old
    · exact fallbackWindow_sound r ha w k cat named dead old
    · exact chargedWindow_sound r ha w k cat named dead old

inductive Plan where
  | tail (fuel : ℕ)
  | wide
  | composite
  | exit
  | next (defaultFuel : ℕ) (children : List (ℕ × Plan))
  | jump (w defaultFuel : ℕ) (catalog : List ℕ) (children : List (Node × Plan))

def nodesMatch (a b : Node) : Bool :=
  a.first == b.first && a.twos == b.twos && a.denominator == b.denominator &&
    a.openPrimes == b.openPrimes && a.parts == b.parts

theorem equal_of_match {s t : Node} (eq : nodesMatch s t = true) : s = t := by
  cases s
  cases t
  simp only [nodesMatch,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def validate (exits : List Node) : ℕ → Node → Plan → Bool
  | 0, _, _ => false
  | fuel+1, s, cert =>
      match cert with
      | .tail k => run true k s || lightReject (fun _ => true) true s (ceiling s)
      | .wide => lightReject (fun _ => true) true s (ceiling s * 64) || wideReject true s (ceiling s * 64)
      | .composite => s.openPrimes.contains 49141
      | .exit => exits.any (nodesMatch s)
      | .next k children =>
          hasWindow s && (choices true s (floor s) (ceiling s)).all (fun q =>
            match children.lookup q with
            | some child => validate exits fuel (after s q) child
            | none => ordinaryFallback (after s q) k)
      | .jump w k catalog children =>
          mixedWindow s w k catalog (children.map Prod.fst) &&
            children.all (fun entry => validate exits fuel entry.1 entry.2)

set_option maxRecDepth 100000 in
theorem validate_sound {a : ℕ} (ha : 262 ≤ a) (ends : List Node)
    (previous : ∀ n ∈ ends, ∀ U, ¬Realizes true a n U) (depth : ℕ)
    {s : Node} {U : Finset ℕ} {cert : Plan}
    (ok : validate ends depth s cert = true) (r : Realizes true a s U) : False := by
  induction depth generalizing s U cert with
  | zero => simp [validate] at ok
  | succ f ih =>
    cases cert with
    | tail k =>
      simp only [validate,Bool.or_eq_true] at ok
      exact ok.elim (fun h => ElevenReplayCap.closed_of_replay ha k _ _ h r) (fun h => light_sound r ha _ _ h)
    | wide =>
      simp only [validate,Bool.or_eq_true] at ok
      exact ok.elim (fun h => light_sound r ha _ _ h) (fun h => wide_sound r ha _ h)
    | composite =>
      change s.openPrimes.contains 49141 = true at ok
      have raw : 49141 ∈ s.openPrimes := List.contains_iff_mem.mp ok
      exact (by
        intro prime
        have divisor : 157 ∣ (49141 : ℕ) := ⟨313, by decide⟩
        rcases (Nat.dvd_prime prime).mp divisor with h | h <;> omega : ¬Nat.Prime 49141) (r.state.old 49141 (by simpa using raw)).1
    | exit =>
      obtain ⟨n,hn,eq⟩ := List.any_eq_true.mp ok
      exact previous n hn U (equal_of_match eq ▸ r)
    | next k cs =>
      simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
      apply children_sound r ha ok.1 rfl
      intro q hq V v
      have step := ok.2 q hq
      cases found : cs.lookup q with
      | none =>
        rw [found] at step
        exact ordinaryFallback_sound v ha step
      | some c =>
        rw [found] at step
        exact ih step v
    | jump w k cat cs =>
      simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
      apply mixedWindow_sound r ha w k cat (cs.map Prod.fst) _ ok.1
      intro n hn V v
      obtain ⟨⟨t,c⟩,ht,rfl⟩ := List.mem_map.mp hn
      exact ih (ok.2 (t,c) ht) v

end OMA.ElevenQ53Window

/- The finite inputs and the kernel computations that check them are
independent at the declared cut points. The last group composes the cuts. -/

/- Decide prime-membership commitments while traversing only the initial
ordinary prime steps. Each terminal state may use an unconditional certified
subtree from the adaptive census. -/

namespace OMA.ElevenQ53Quarter
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow ElevenQ53Window

def Honors (rules : List (ℕ × Bool)) (S : Finset ℕ) : Prop :=
  ∀ t∈rules, (t.1 ∈ S ↔ t.2 = true)

def permits (q : ℕ) (rules : List (ℕ × Bool)) : Bool :=
  rules.all (fun t => if t.2 then decide (q ≤ t.1) else q != t.1)

def afterRules (q : ℕ) (rules : List (ℕ × Bool)) : List (ℕ × Bool) :=
  rules.filter (fun t => t.1 != q)

def missed (s : Node) (rules : List (ℕ × Bool)) : Bool :=
  rules.any (fun t => t.2 && decide (t.1 < s.first))

theorem permitted {S : Finset ℕ} {rules : List (ℕ × Bool)} {q : ℕ}
    (sat : Honors rules S) (mem : q ∈ S) (least : ∀ n∈S, q ≤ n) :
    permits q rules = true := by
  apply List.all_eq_true.mpr
  intro t ht
  cases val : t.2 with
  | false =>
    have neq : q ≠ t.1 := by
      intro eq
      have impossible := (sat t ht).mp (eq ▸ mem)
      simp [val] at impossible
    simp [neq]
  | true =>
    have h := least _ ((sat t ht).mpr val)
    simp [h]

theorem after_honors {S : Finset ℕ} {rules : List (ℕ × Bool)} (q : ℕ)
    (sat : Honors rules S) : Honors (afterRules q rules) (S.erase q) := by
  intro t ht
  obtain ⟨present,comp⟩ := List.mem_filter.mp ht
  have neq : t.1 ≠ q := bne_iff_ne.mp comp
  constructor
  · intro h
    exact (sat t present).mp (Finset.mem_of_mem_erase h)
  · intro yes
    exact Finset.mem_erase.mpr ⟨neq,(sat t present).mpr yes⟩

theorem missed_impossible {a s S rules} (r : Realizes true a s S) (sat : Honors rules S)
    (hit : missed s rules = true) : False := by
  obtain ⟨t,ht,yes⟩ := List.any_eq_true.mp hit
  have pair : t.2=true ∧ t.1 < s.first := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using yes
  exact (Nat.not_lt_of_ge (r.lower _ ((sat t ht).mpr pair.1))) pair.2

def route (ends : List Node) : ℕ → Node → List (ℕ × Bool) → Bool
  | 0, _, _ => false
  | k+1, s, rules =>
    if missed s rules then true else
    if ends.any (nodesMatch s) then true else
    if run true 1 s then true else
    hasWindow s && (choices true s (floor s) (ceiling s)).all (fun q =>
      !permits q rules || route ends k (after s q) (afterRules q rules))

theorem route_sound {a : ℕ} (ha : 262 ≤ a) (ends : List Node)
    (closed : ∀ n∈ends, ∀ U, ¬Realizes true a n U) (k : ℕ)
    {s S rules} (r : Realizes true a s S) (sat : Honors rules S)
    (ok : route ends k s rules = true) : False := by
  induction k generalizing s S rules with
  | zero => simp [route] at ok
  | succ k ih =>
    simp only [route] at ok
    split at ok
    next stale => exact missed_impossible r sat stale
    next _ =>
      split at ok
      next found =>
        obtain ⟨n,hn,same⟩ := List.any_eq_true.mp found
        exact closed n hn S (equal_of_match same ▸ r)
      next _ =>
        split at ok
        next fast => exact ElevenReplayCap.closed_of_replay ha 1 _ _ fast r
        next _ =>
          simp only [Bool.and_eq_true,List.all_eq_true] at ok
          obtain ⟨up,gap,lim⟩ : 2^s.twos < 2*s.denominator ∧
              2^s.twos < threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1 < 2^128 :=
            of_decide_eq_true ok.1
          obtain ⟨q,hq,mem,least,small⟩ := next_live r ha up gap lim
          have step := ok.2 q hq
          simp only [permitted sat mem least,Bool.not_true,Bool.false_or] at step
          exact ih (after_realizes r mem least small) (after_honors q sat) step

end OMA.ElevenQ53Quarter


namespace OMA.ElevenQ53Window
open ElevenCensusReplay ElevenReplaySound
def n0 (o : List ℕ) (z f : ℕ) : Node := ⟨o,[],257*o.prod,z,f⟩
def n1 (o : List ℕ) (z f : ℕ) : Node := ⟨o,[1],771*o.prod,z,f⟩
def n2 (o : List ℕ) (z f : ℕ) : Node := ⟨o,[2],2313*o.prod,z,f⟩
def n11 (o : List ℕ) (z f : ℕ) : Node := ⟨o,[1,1],2313*o.prod,z,f⟩
def Pa : ℕ := 2147483647
def Pb : ℕ := 524287
def Pc : ℕ := 131071
def Pd : ℕ := 1048573
def Pe : ℕ := 4194271
def Pf : ℕ := 1728511
def Pg : ℕ := 16777183
def Ph : ℕ := 33554167
def Pi : ℕ := 1048447
def Pj : ℕ := 2096893
def Pk : ℕ := 127
def Pl : ℕ := 67108351
def Pm : ℕ := 306151423
def Pn : ℕ := 4261412863
def Po : ℕ := 55312351
def Pp : ℕ := 2147477503
def Pq : ℕ := 536866807
def Pr : ℕ := 442498807
def Ps : ℕ := 24571
def Pt : ℕ := 7995391
def Pu : ℕ := 1073733343
def Pv : ℕ := 8191
def Pw : ℕ := 9343
def Px : ℕ := 211
def Py : ℕ := 50138623
def Pz : ℕ := 2046816223
def PA : ℕ := 33292033
def PB : ℕ := 63963007
def PC : ℕ := 31981567
def PD : ℕ := 262111
def PE : ℕ := 38273023
def PF : ℕ := 1769996287
def PG : ℕ := 6121
def PH : ℕ := 97927
def PI : ℕ := 524221
def PJ : ℕ := 499711
def PK : ℕ := 15990781
def PL : ℕ := 255852511
def PM : ℕ := 12535807
def PN : ℕ := 1566847
def PO : ℕ := 149503
def PP : ℕ := 6267367
def PQ : ℕ := 786271
def PR : ℕ := 1829863921
def PS : ℕ := 1554733
def PT : ℕ := 127926013
def PU : ℕ := 511705021
def PV : ℕ := 783421
def PW : ℕ := 391711
def PX : ℕ := 1023410041
def PY : ℕ := 532610821
def PZ : ℕ := 783487
def Paa : ℕ := 12241
def Pab : ℕ := 3209166847
def Pac : ℕ := 786431
def Pad : ℕ := 9720307711
def Pae : ℕ := 100278271
def Paf : ℕ := 12534271
def Pag : ℕ := 16374529663
def Pah : ℕ := 24481
def Pai : ℕ := 41159347
def Paj : ℕ := 3220827647
def Pak : ℕ := 200555743
def Pal : ℕ := 2373247
def Pam : ℕ := 6589567
def Pan : ℕ := 226559393791
def Pao : ℕ := 255850591
def Pap : ℕ := 31231
def Paq : ℕ := 6241033
def Par : ℕ := 3587711
def Pas : ℕ := 896927
def Pat : ℕ := 14638911367
def Pau : ℕ := 14349463
def Pav : ℕ := 25741
def Paw : ℕ := 1572607
def Pax : ℕ := 2046820351
def Pay : ℕ := 2147483648
def Paz : ℕ := 6143
def PaA : ℕ := 9492991
def PaB : ℕ := 51481
def PaC : ℕ := 63463423
def PaD : ℕ := 102967
def PaE : ℕ := 8522758417
def PaF : ℕ := 3587707
def PaG : ℕ := 4746493
def PaH : ℕ := 200548351
def PaI : ℕ := 68718952447
def PaJ : ℕ := 195071
def PaK : ℕ := 1822381927
def PaL : ℕ := 105439231
def PaM : ℕ := 442444633
def PaN : ℕ := 151887871
def PaO : ℕ := 524288
def PaP : ℕ := 401096887
def PaQ : ℕ := 210870271
def PaR : ℕ := 105433087
def PaS : ℕ := 1224734431
def PaT : ℕ := 2147205121
def PaU : ℕ := 1175123
def PaV : ℕ := 206116487167
def PaW : ℕ := 12484543
def PaX : ℕ := 8522760703
def PaY : ℕ := 10368961
def PaZ : ℕ := 205367803903
def Pba : ℕ := 780287
def Pbb : ℕ := 29277822751
def Pbc : ℕ := 303792127
def Pbd : ℕ := 31545343
def Pbe : ℕ := 8588877823
def Pbf : ℕ := 1604445943
def Pbg : ℕ := 196583
def Pbh : ℕ := 398011903
def Pbi : ℕ := 3673462783
def Pbj : ℕ := 18541
def Pbk : ℕ := 53593
def Pbl : ℕ := 612228103
def Pbm : ℕ := 1687027711
def Pbn : ℕ := 7995392
def Pbo : ℕ := 3145721
def Pbp : ℕ := 114806623
def Pbq : ℕ := 303775741
def Pbr : ℕ := 199005823
def Pbs : ℕ := 4191879624703
def Pbt : ℕ := 1048448
def Pbu : ℕ := 16374560767
def Pbv : ℕ := 2147477504
def Pbw : ℕ := 6442432511
def Pbx : ℕ := 607551487
def Pby : ℕ := 272729643007
def Pbz : ℕ := 802193407
def PbA : ℕ := 109758463
def PbB : ℕ := 802224127
def PbC : ℕ := 511701181
def PbD : ℕ := 137437872127
def PbE : ℕ := 805203967
def PbF : ℕ := 3109213
def PbG : ℕ := 47962591
def PbH : ℕ := 16777184
def PbI : ℕ := 20579711
def PbJ : ℕ := 2406653903
def PbK : ℕ := 210878341
def PbL : ℕ := 1728512
def PbM : ℕ := 4194272
def PbN : ℕ := 6291437
def PbO : ℕ := 906237575167
def PbP : ℕ := 313498161247
def PbQ : ℕ := 155524923391
def PbR : ℕ := 648191
def PbS : ℕ := 16777182
def PbT : ℕ := 199753471
def PbU : ℕ := 1023408223
def PbV : ℕ := 4261412864
def PbW : ℕ := 4898937727
def PbX : ℕ := 2046816224
def PbY : ℕ := 1604452351
def PbZ : ℕ := 14296903
def Pca : ℕ := 12581357
def Pcb : ℕ := 131072
def Pcc : ℕ := 130996485247
def Pcd : ℕ := 3120643
def Pce : ℕ := 1769773471
def Pcf : ℕ := 67108352
def Pcg : ℕ := 55312352
def Pch : ℕ := 38273024
def Pci : ℕ := 49938431
def Pcj : ℕ := 51533242351
def Pck : ℕ := 12883310591
def Pcl : ℕ := 13496194687
def Pcm : ℕ := 48767
def Pcn : ℕ := 103066484701
def Pco : ℕ := 607551103
def Pcp : ℕ := 100646911
def Pcq : ℕ := 25161727
def Pcr : ℕ := 799014911
def Pcs : ℕ := 33292032
def Pct : ℕ := 33554166
def Pcu : ℕ := 1610283007
def Pcv : ℕ := 4260888607
def Pcw : ℕ := 6290681
def Pcx : ℕ := 6391329863
def Pcy : ℕ := 10619971367
def Pcz : ℕ := 1254128058367
def PcA : ℕ := 74167
def PcB : ℕ := 7495122624511
def PcC : ℕ := 1244199383071
def PcD : ℕ := 33554168
def PcE : ℕ := 3121087
def PcF : ℕ := 4700491
def PcG : ℕ := 536866808
def PcH : ℕ := 442498808
def PcI : ℕ := 507707383
def PcJ : ℕ := 2471207
def PcK : ℕ := 81023
def PcL : ℕ := 261992970751
def PcM : ℕ := 3209166848
def PcN : ℕ := 1009450423
def PcO : ℕ := 1073733344
def PcP : ℕ := 407514437191
def PcQ : ℕ := 262112
def PcR : ℕ := 1610600063
def PcS : ℕ := 8187218911
def PcT : ℕ := 2430205951
def PcU : ℕ := 4860411901
def PcV : ℕ := 3145327
def PcW : ℕ := 1554734
def PcX : ℕ := 19769653
def PcY : ℕ := 2471087
def PcZ : ℕ := 32749121311
def Pda : ℕ := 12280897337
def Pdb : ℕ := 39182374423
def Pdc : ℕ := 658554943
def Pdd : ℕ := 612366631
def Pde : ℕ := 3195664931
def Pdf : ℕ := 7079929447
def Pdg : ℕ := 2147483646
def Pdh : ℕ := 1950875281
def Pdi : ℕ := 8187218821
def Pdj : ℕ := 1023279391
def Pdk : ℕ := 2430205927
def Pdl : ℕ := 1048574
def Pdm : ℕ := 7119743
def Pdn : ℕ := 499712
def Pdo : ℕ := 374783
def Pdp : ℕ := 137422045183
def Pdq : ℕ := 407526735871
def Pdr : ℕ := 203763363871
def Pds : ℕ := 160781
def Pdt : ℕ := 617801
def Pdu : ℕ := 67108350
def Pdv : ℕ := 191850367
def Pdw : ℕ := 201326143
def Pdx : ℕ := 805300007
def Pdy : ℕ := 536866806
def Pdz : ℕ := 28098166783
def PdA : ℕ := 19253215231
def PdB : ℕ := 28773042426367
def PdC : ℕ := 7290193411
def PdD : ℕ := 31981568
def PdE : ℕ := 1001564671
def PdF : ℕ := 6747848671
def PdG : ℕ := 52717927
def PdH : ℕ := 63963006
def PdI : ℕ := 60964741
def PdJ : ℕ := 6392101007
def PdK : ℕ := 1829863922
def PdL : ℕ := 4261412862
def PdM : ℕ := 3221200127
def PdN : ℕ := 2002914967
def PdO : ℕ := 2130434143
def PdP : ℕ := 39539327
def PdQ : ℕ := 28478971
def PdR : ℕ := 1099376361463
def PdS : ℕ := 2507682726270
def PdT : ℕ := 2507682726271
def PdU : ℕ := 8796067856382
def PdV : ℕ := 226559393792
def PdW : ℕ := 298835732263
def PdX : ℕ := 410723213311
def PdY : ℕ := 255852512
def PdZ : ℕ := 459182263
def Pea : ℕ := 532610822
def Peb : ℕ := 306151422
def Pec : ℕ := 383778041
def Ped : ℕ := 511703623
def Pee : ℕ := 232392718093
def Pef : ℕ := 102273616111
def Peg : ℕ := 818188928863
def Peh : ℕ := 272729643006
def Pei : ℕ := 201325001
def Pej : ℕ := 100663097
def Pek : ℕ := 632628991
def Pel : ℕ := 843361741
def Pem : ℕ := 25568404027
def Pen : ℕ := 25769730043
def Peo : ℕ := 15607003231
def Ka : List ℕ := [Pn,PaE,Pat,Pcj,Pcn]
def Kb : List ℕ := [PV,Pd,Pf,Pe,PP]
def Kc : List ℕ := [Pi,Pd,Pf,Pj,Pe]
def Kd : List ℕ := [Pi,Pd,PN,Pj,PbF]
def Ke : List ℕ := [Pw,PD,Pb,Py,PbT,PU,Pq,PF,Pa]
def Kf : List ℕ := [PV,Pd,2592763,Pe,PP]
def Kg : List ℕ := [Pk,Pi,Pf,Pe,Pg,Py,Pbp,Pz,Pa]
def Kh : List ℕ := [Pk,PH,Pe,Pg,PB,Pbp,Pr,Pa,Pbe]
def Ki : List ℕ := [Pw,Pc,PaJ,PI,Pf,Pg,Pak,Pax,Pa]
def Kj : List ℕ := [PI,PV,Pg,Po,Pl,PX,Pa,PdC]
def Kk : List ℕ := [PaJ,PI,PV,Pg,Pm,Pr,Pq,Pbu]
def Kl : List ℕ := [Pk,PH,Pe,Pg,Pbp,Pr,Pz,Pbe]
def Km : List ℕ := [Pn,PaE,Pcj,Pcn,PaZ]
def Kn : List ℕ := [Pn,Pad,Pbb,Pcj,Pcn]
def Ko : List ℕ := [Pk,Px,Pc,PD,Pb,PC,Py,Pbp]
def Kp : List ℕ := [Pk,Pc,Pb,PC,Py,Pbp,Pce]
def Kq : List ℕ := [Pw,Pi,PN,Pf,PcE,Pg,PC]
def Kr : List ℕ := [Pz,Pp,Pa,Pn,Pad]
def Ks : List ℕ := [61,Pk,Pc,PD,Pb,PaU,Po,Pm]
def Kt : List ℕ := [Pk,PD,Pb,PaU,Po,Pao,Pm]
def Ku : List ℕ := [Pk,PD,Pb,PaU,Pl,PbK,Pm]
def Kv : List ℕ := [Pdc,Pbf,Pp,Pa,Pn]
def Kw : List ℕ := [Pw,Paa,Pf,Pj,PcE,PK,Pg]
def Kx : List ℕ := [Pk,Px,Pw,PJ,Pi,Pd,PcF,Ph]
def Ky : List ℕ := [Px,Pw,Pc,PaJ,PJ,PV,Pi,Pd]
def Kz : List ℕ := [Pk,PcK,PD,PJ,Pd,Pak,Pm]
def KA : List ℕ := [Pk,PH,Pc,PD,PaF,Pg,Pbm]
def KB : List ℕ := [Px,Pw,Pc,PaJ,PD,PW,PJ,Pd]
def KC : List ℕ := [Pk,Pw,Pc,146891,PJ,PI,Pb,Pf]
def KD : List ℕ := [Pk,Pw,Pc,PD,PJ,Pb,587563,Pf]
def KE : List ℕ := [Pal,PcV,Pam,Pg,Ph,Pak]
def KF : List ℕ := [Pk,Px,Pw,Pc,PJ,Pd,PaU,Pj]
def KG : List ℕ := [Px,Pw,Pbg,Pb,PA,Py,PL]
def KH : List ℕ := [Px,Pw,Pd,Pj,5996527,PA,Py]
def KI : List ℕ := [Px,Pw,Pc,PaJ,PD,PJ,Pb,PV]
def KJ : List ℕ := [Px,Pw,Pc,PaJ,PW,PJ,PI,Pb]
def KK : List ℕ := [Px,Pw,Paa,Pc,PaJ,PJ,PI,Pd]
def KL : List ℕ := [Pk,PcK,PD,PJ,Pd,PP,Pm]
def KM : List ℕ := [Px,PD,PA,Py,Pbp,PbU]
def KN : List ℕ := [Pk,Pw,PD,Pb,PaU,Po,Pao]
def KO : List ℕ := [61,Pk,Pw,Pc,PD,Pb,PaU,Po]
def KP : List ℕ := [Px,Pw,Paa,Pc,PaJ,PJ,PI,Pb]
def KQ : List ℕ := [PaB,Pb,PcV,Ph,Pak,Pco]
def KR : List ℕ := [61,Px,PD,Pb,PA,Py,Pbp]
def KS : List ℕ := [Pbg,PV,Pd,Pam,Ph,Pbq]
def KT : List ℕ := [Px,Pw,Pcm,Pi,Pd,PN,PC]
def KU : List ℕ := [61,Pk,Px,PH,Pc,PD,PaF,Pg]
def KV : List ℕ := [61,Pk,PH,Pc,PaF,Pg,Pce]
def KW : List ℕ := [61,Px,Pw,Pc,PaJ,PW,PI,Pd]
def KX : List ℕ := [61,Px,Pw,Pc,PaJ,PD,PV,Pd]
def KY : List ℕ := [61,Pk,Pw,Pc,PI,Pb,587563,Pf]
def KZ : List ℕ := [PaB,Pbg,Pd,PP,Ph,Pbx]
def Kaa : List ℕ := [Pk,Pw,PcK,PD,PJ,Pd,Pak]
def Kab : List ℕ := [61,Px,Pw,Pc,PaJ,PI,Pb,PV]
def Kac : List ℕ := [61,Px,Pw,Pc,PaJ,PW,PI,Pb]
def Kad : List ℕ := [Px,Pw,Paa,Pcm,Pd,Pj,PK]
def Kae : List ℕ := [Px,Pw,Paa,Pcm,Pd,Pj,Pt]
def Kaf : List ℕ := [PA,Py,Po,PB,Pl]
def Kag : List ℕ := [61,Pk,Px,Pw,Pc,PI,587563,Pd]
def Kah : List ℕ := [Pk,Pw,Pc,PJ,PI,587563,Pf]
def Kai : List ℕ := [Pv,Pw,Paa,Pcm,PJ,Pb,Pf]
def Kaj : List ℕ := [Pw,PJ,Pi,PN,Pf,PcE]
def Kak : List ℕ := [Px,Pw,Pc,PaJ,PJ,PI,PV]
def Kal : List ℕ := [Pe,PP,Pg,PA,Ph]
def Kam : List ℕ := [61,Px,Pw,Pcm,Pi,Pd,PN]
def Kan : List ℕ := [Pi,Pd,Pj,Pg,Py]
def Kao : List ℕ := [Pi,Pf,Pj,Pal,PaG]
def Kap : List ℕ := [Px,Pw,Pcm,PD,PN,PC]
def Kaq : List ℕ := [Px,Pv,Pw,PcE,PP,PK]
def Kar : List ℕ := [PV,Pi,Pj,Pe,PP]
def Kas : List ℕ := [61,Px,Pv,Pw,Pcm,PW,Pb]
def Kat : List ℕ := [PH,Pc,PO,PD,PW]
def Kau : List ℕ := [61,Px,Pw,Pcm,PD,PN]
def s0 : Node := (n0 [PG,Pv,PU,Pq,Pn,PaV,Pan,Pcz] 240 1254128058368)
def p0 : Plan := .tail 5
def s1 : Node := (n0 [73,PG,Pv,Pb,PU,Pq,Pn,PaV,Pan] 225 PdV)
def p1 : Plan := .next 1 [(Pcz,.exit)]
def s2 : Node := (n0 [73,PG,Pv,Pb,Pf,Pq,Pn,PaV,PcL] 217 261992970752)
def p2 : Plan := .next 6 [(Pcz,.tail 6)]
def s3 : Node := (n0 [73,PG,Pv,Pb,Pf,PU,Pq,Pn,PaV] 208 206116487168)
def p3 : Plan := .next 3 [(Pan,.exit),(PcL,.exit),(PdW,.tail 3),(338566906591,.tail 2),(PdX,.tail 3),(PbO,.tail 3),(Pcz,.tail 2)]
def s4 : Node := (n0 [73,PG,Pv,Ps,Pb,Pf,Pq,Pn,PcL] 194 261992970752)
def p4 : Plan := .next 3 [(308017338367,.tail 3),(338566906591,.tail 2),(PdX,.tail 3),(PbO,.tail 3),(Pcz,.tail 2),(1642892853247,.tail 2),(1812253900927,.tail 2)]
def s5 : Node := (n0 [73,PG,Pv,Ps,Pb,PU,Pq,Pn,Pan] 202 PdV)
def p5 : Plan := .next 3 [(PcL,.tail 3),(PdW,.tail 2),(308017338367,.tail 2),(PdX,.tail 2),(Pcz,.tail 2),(1642892853247,.tail 2)]
def s6 : Node := (n0 [PG,Pv,Ps,Pb,Pf,Pq,Pn,PdW] 188 298835732264)
def p6 : Plan := .tail 3
def s7 : Node := (n0 [73,PG,Pv,Ps,Pb,Pf,PU,Pq,Pn] 185 PbV)
def p7 : Plan := .next 3 [(102680803327,.tail 2),(PaV,.exit),(Pan,.exit),(PcL,.exit),(PdW,.exit),(308017338367,.tail 3),(338566906591,.tail 2),(PdX,.tail 3),(PbO,.tail 2)]
def s8 : Node := (n0 [Pk,PG,Pv,Ps,Pf,PU,Pq,PbW] 167 4898937728)
def p8 : Plan := .next 4 [(38201369113,.tail 3),(77004334591,.tail 4),(102680803327,.tail 4),(136348565503,.tail 4),(PaV,.tail 3),(Pan,.tail 3),(PcL,.tail 2)]
def s9 : Node := (n0 [73,Pk,PG,Pv,Ps,Pb,Pf,PU,Pq] 160 PcG)
def p9 : Plan := .next 1 [(Pn,.exit),(PbW,.exit)]
def s10 : Node := (n0 [Pk,Pv,Pb,Pf,Pl,PX,Pa,Pab,Pbi] 219 3673462784)
def p10 : Plan := .tail 4
def s11 : Node := (n0 [73,Pk,Pv,Ps,Pb,Pf,Pl,PX,Pa,Pab] 208 PcM)
def p11 : Plan := .next 3 [(Pbi,.exit),(Pn,.tail 3),(PbW,.tail 2),(6418333693,.tail 3),(PcZ,.tail 2)]
def s12 : Node := (n0 [73,Pk,PG,Pv,Ps,Pb,Pf,Pl,PX,Pa] 189 Pay)
def p12 : Plan := .next 3 [(Pab,.exit),(Pbi,.tail 3),(Pn,.tail 3),(PbW,.tail 2)]
def s13 : Node := (n0 [Pk,Pv,Ps,Pf,Pl,PX,PaS,Pab] 182 PcM)
def p13 : Plan := .tail 4
def s14 : Node := (n0 [Pk,PG,Pv,Ps,Pf,Pl,PX,PaS] 163 1224734432)
def p14 : Plan := .next 4 [(Pab,.exit),(Pn,.tail 4),(PcZ,.tail 2)]
def s15 : Node := (n0 [73,Pk,Pv,Ps,Pb,Pf,Pl,PX,Pab] 177 PcM)
def p15 : Plan := .tail 5
def s16 : Node := (n0 [73,Pk,PG,Pv,Ps,Pb,Pf,Pl,PX] 158 1023410042)
def p16 : Plan := .next 4 [(PaS,.exit),(PaK,.tail 4),(Pa,.exit),(Pab,.exit),(Pbi,.tail 2),(Pn,.tail 2),(PbW,.tail 2)]
def s17 : Node := (n0 [Pk,PG,Pv,Ps,Pb,Pl,PU,PcN] 160 1009450424)
def p17 : Plan := .tail 4
def s18 : Node := (n0 [73,Pk,PG,Pv,Ps,Pb,Pf,Pl,PU,Pa] 188 Pay)
def p18 : Plan := .tail 5
def s19 : Node := (n0 [73,Pk,PG,Pv,Ps,Pb,Pf,Pl,PU] 157 511705022)
def p19 : Plan := .next 5 [(Pq,.exit),(PcN,.exit),(PX,.exit),(PaS,.tail 5),(PaK,.tail 5),(Pa,.exit),(Pab,.tail 3),(Pn,.tail 2)]
def s20 : Node := (n0 [73,Pk,PG,Pv,Ps,Pb,Pf,PL,Pq,Pa] 190 Pay)
def p20 : Plan := .tail 5
def s21 : Node := (n0 [Pk,PG,Pv,Ps,Pb,PL,Pq,PcN] 162 1009450424)
def p21 : Plan := .tail 5
def s22 : Node := (n0 [73,Pk,PG,Pv,Ps,Pb,Pf,PL,Pq] 159 PcG)
def p22 : Plan := .next 5 [(PcN,.exit),(PaS,.tail 5),(PaK,.tail 5),(Pa,.exit),(Pab,.tail 3),(Pn,.tail 2)]
def s23 : Node := (n0 [73,Pk,Ps,Pb,Pf,Pl,PL,PaP] 159 401096888)
def p23 : Plan := .tail 4
def s24 : Node := (n0 [73,Pk,PG,Pv,Ps,Pb,Pf,Pl,PL] 156 PdY)
def p24 : Plan := .next 3 [(Pbc,.tail 3),(Pbh,.tail 3),(PaP,.exit),(PU,.exit),(Pq,.exit),(PcN,.tail 3),(PaS,.tail 3),(PaK,.tail 2),(Pa,.tail 3)]
def s25 : Node := (n0 [73,Pk,PG,Pv,Ps,Pb,Pf,Pt,Pl] 151 Pcf)
def p25 : Plan := .next 4 [(PL,.exit),(Pbc,.tail 4),(Pbh,.tail 4),(PaP,.tail 4),(Pq,.tail 3)]
def s26 : Node := (n0 [73,Pk,Pv,Ps,Pc,Pb,Po,PL,Pa,Pab] 202 PcM)
def p26 : Plan := .tail 4
def s27 : Node := (n0 [Pk,PG,Pv,Pc,Pb,Po,PL,Pa,Pbi] 194 3673462784)
def p27 : Plan := .tail 3
def s28 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,Pb,Po,PL,Pa] 183 Pay)
def p28 : Plan := .next 3 [(Pab,.exit),(Pbi,.exit),(Pn,.tail 3),(PbW,.tail 3),(PaX,.tail 2)]
def s29 : Node := (n0 [73,Pk,Pv,Ps,Pc,Pb,Po,PL,Pab] 171 PcM)
def p29 : Plan := .next 4 [(Pbi,.tail 4),(Pn,.tail 3),(PbW,.tail 3),(6418333693,.tail 2)]
def s30 : Node := (n0 [Pk,PG,Pv,Ps,Pc,Po,PL,PaS] 157 1224734432)
def p30 : Plan := .tail 4
def s31 : Node := (n0 [73,Pk,PG,Ps,Pb,Po,PL,PaT] 153 2147205122)
def p31 : Plan := .tail 4
def s32 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,Pb,Po,PL] 152 PdY)
def p32 : Plan := .next 4 [(PaS,.exit),(PaK,.tail 4),(PaT,.exit),(Pa,.exit),(Pab,.exit),(Pbi,.tail 2),(Pn,.tail 2),(PbW,.tail 2)]
def s33 : Node := (n0 [Pk,PG,Pv,Ps,Pc,Pt,Pr,PaS] 155 1224734432)
def p33 : Plan := .next 8 [(PaT,.tail 8),(Pa,.tail 4),(Pab,.tail 2)]
def s34 : Node := (n0 [73,Pk,PG,Ps,Pb,Pt,Pr,PaT] 151 2147205122)
def p34 : Plan := .tail 6
def s35 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,Pb,Pt,Pr,Pa] 181 Pay)
def p35 : Plan := .tail 4
def s36 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,Pb,Pt,Pr] 150 PcH)
def p36 : Plan := .next 7 [(PaS,.exit),(PaK,.tail 7),(PaT,.exit),(Pa,.exit),(Pab,.tail 3)]
def s37 : Node := (n0 [73,Pv,Pb,Pt,Pbh,Pr,PaI,PaV] 201 206116487168)
def p37 : Plan := .next 6 [(3719023221631,.tail 6),(4191887556607,.tail 2)]
def s38 : Node := (n0 [73,Pv,Ps,Pb,Pt,Pbh,Pr,PaI] 178 68718952448)
def p38 : Plan := .next 3 [(PaV,.exit),(232438951351,.tail 3)]
def s39 : Node := (n0 [73,Pv,Ps,Pc,Pb,Pt,Pbh,Pr] 159 PcH)
def p39 : Plan := .next 3 [(58109737837,.tail 3),(PaI,.exit),(103057457311,.tail 3),(PaV,.tail 2)]
def s40 : Node := (n0 [73,Pv,Ps,Pc,Pb,Pt,Po,Pbh] 156 398011904)
def p40 : Plan := .next 3 [(Pr,.exit),(PaS,.tail 3),(PaT,.tail 3),(Pa,.tail 2)]
def s41 : Node := (n0 [73,Pk,Ps,Pc,Pb,Pt,Po,PaP] 150 401096888)
def p41 : Plan := .next 5 [(Pr,.tail 5),(PaS,.tail 3),(PaK,.tail 3),(Pa,.tail 3)]
def s42 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,Pb,Pt,Po] 147 Pcg)
def p42 : Plan := .next 7 [(PL,.exit),(Pbc,.tail 7),(Pbh,.exit),(PaP,.exit),(Pr,.exit),(PaS,.tail 3),(PaK,.tail 3),(PaT,.tail 4),(Pa,.tail 2)]
def s43 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,Pb,Pf,Pt] 142 Pbn)
def p43 : Plan := .next 4 [(Po,.exit),(Pl,.exit),(PL,.tail 4),(Pbc,.tail 2)]
def s44 : Node := (n0 [73,Pk,Pv,Ps,Pb,PM,PC,Pl,Pr,Pa] 203 Pay)
def p44 : Plan := .tail 4
def s45 : Node := (n0 [73,Pk,Pv,Ps,Pb,PM,PC,Pl,Pr] 172 PcH)
def p45 : Plan := .next 4 [(PaS,.tail 3),(PaK,.tail 4),(Pa,.exit),(Pbi,.tail 2),(Pn,.tail 2),(6418333183,.tail 2)]
def s46 : Node := (n0 [73,Pk,Pv,Ps,Pb,PM,PC,Po,Pq] 172 PcG)
def p46 : Plan := .next 4 [(PaS,.tail 4),(PaK,.tail 4),(Pa,.tail 4),(Pbi,.tail 2),(Pn,.tail 2)]
def s47 : Node := (n0 [73,Pk,Pv,Ps,Pb,PM,PC,Po,Pl] 169 Pcf)
def p47 : Plan := .next 4 [(Pbc,.tail 4),(Pr,.exit),(Pq,.exit),(PaS,.tail 2),(PaK,.tail 2),(Pa,.tail 2)]
def s48 : Node := (n0 [73,Pk,Pv,Ps,Pc,Pb,PM,PC,Po] 160 Pcg)
def p48 : Plan := .next 2 [(Pl,.exit),(Pbc,.tail 2)]
def s49 : Node := (n0 [73,Pk,Pv,Ps,Pc,Pb,Pf,PM,PC] 155 PdD)
def p49 : Plan := .next 2 [(PA,.tail 2),(Po,.exit),(Pl,.tail 2)]
def s50 : Node := (n0 [61,Pk,Pv,Ps,Pb,PM,PE,Po,Pl] 169 Pcf)
def p50 : Plan := .next 5 [(Pdv,.tail 5),(380703073,.tail 5),(Pr,.tail 4),(Pq,.tail 2)]
def s51 : Node := (n0 [61,Pk,Pv,Ps,Pc,Pb,PM,PE,Po] 160 Pcg)
def p51 : Plan := .next 5 [(PaC,.tail 5),(Pl,.exit),(Pao,.tail 2)]
def s52 : Node := (n0 [Pk,Pv,Pc,Pb,PM,PE,PbG,Po] 165 Pcg)
def p52 : Plan := .next 5 [(Pr,.tail 5),(1534802911,.tail 4),(PaT,.tail 2)]
def s53 : Node := (n0 [Pk,Pv,Pc,Pb,Pf,PM,PE,PbG] 160 47962592)
def p53 : Plan := .next 4 [(Po,.exit),(Pl,.tail 4)]
def s54 : Node := (n0 [61,Pk,Pv,Ps,Pc,Pb,Pf,PM,PE] 155 Pch)
def p54 : Plan := .next 4 [(PbG,.exit),(Po,.exit),(PaC,.tail 4),(Pl,.tail 2)]
def s55 : Node := (n0 [73,Pk,Pv,Ps,Pc,PM,Pg,PbK] 142 210878342)
def p55 : Plan := .tail 6
def s56 : Node := (n0 [73,Pk,Pv,Ps,Pf,PM,Pg,Pao] 146 255850592)
def p56 : Plan := .tail 6
def s57 : Node := (n0 [61,73,Pk,Pv,Ps,Pc,Pf,PM,Pg] 141 PbH)
def p57 : Plan := .next 5 [(Pdv,.tail 5),(PbK,.exit),(Pao,.exit),(Pbc,.tail 3),(380703073,.tail 3)]
def s58 : Node := (n0 [61,73,Pk,Pv,Ps,Pc,Pb,PM,Po] 141 Pcg)
def p58 : Plan := .tail 6
def s59 : Node := (n0 [61,73,Pk,Pv,Ps,Pc,Pb,Pf,PM] 136 12535808)
def p59 : Plan := .next 6 [(Pg,.exit),(PC,.exit),(PA,.tail 4),(PE,.exit),(PbG,.tail 6),(Po,.exit),(PaC,.tail 2),(Pl,.tail 2)]
def s60 : Node := (n0 [61,Pv,Pc,Pau,Pg,Po,Pab,Pn] 182 PbV)
def p60 : Plan := .next 6 [(PaI,.tail 6)]
def s61 : Node := (n0 [61,Pk,Pv,Pc,Pau,Pg,Po,Pab] 157 PcM)
def p61 : Plan := .next 4 [(4093140991,.tail 4),(Pn,.exit),(6418333693,.tail 2),(PaX,.tail 2)]
def s62 : Node := (n0 [61,Pk,PG,Pv,Pc,Pau,Pg,Po,Pa] 169 Pay)
def p62 : Plan := .tail 3
def s63 : Node := (n0 [61,Pk,PG,Pv,Pc,Pau,Pg,Po] 138 Pcg)
def p63 : Plan := .next 3 [(Pax,.tail 3),(Pa,.exit),(Pab,.exit),(3644763601,.tail 3),(4093140991,.tail 2)]
def s64 : Node := (n0 [Pk,PG,Pv,Pf,Pau,Pg,Pq,Pax] 170 2046820352)
def p64 : Plan := .tail 5
def s65 : Node := (n0 [61,Pk,PG,Pv,Pf,Pau,Pg,Pq] 145 PcG)
def p65 : Plan := .next 5 [(764684287,.tail 2),(Pax,.exit),(Pa,.tail 5),(Pab,.tail 3),(3644763601,.tail 2)]
def s66 : Node := (n0 [61,Pk,PG,Pv,Pf,Pau,Pg,Pl] 142 Pcf)
def p66 : Plan := .next 5 [(Pbh,.tail 3),(PaP,.tail 5),(Pq,.exit),(764684287,.tail 3),(Pax,.tail 4),(Pa,.tail 3)]
def s67 : Node := (n0 [61,Pk,PG,Pv,Pc,Pf,Pau,Pg] 133 PbH)
def p67 : Plan := .next 5 [(Po,.exit),(PaC,.tail 5),(Pl,.exit),(PbK,.tail 2),(Pao,.tail 3)]
def s68 : Node := (n0 [61,Pk,PG,Pv,Pc,Pb,Pf,Pau] 128 14349464)
def p68 : Plan := .next 6 [(Pg,.exit),(PC,.tail 6),(PA,.tail 2),(Po,.tail 4),(PaC,.tail 2)]
def s69 : Node := (n0 [Pk,PG,Pv,Pc,Pf,Pg,PE,PbG] 154 47962592)
def p69 : Plan := .next 2 [(Po,.next 1 [(Pl,.next 6 [(Pbh,.tail 5),(PaP,.tail 6),(Pr,.tail 4),(Pq,.tail 2)])]),(Pl,.tail 2)]
def s70 : Node := (n0 [61,Pk,PG,Pv,Ps,Pc,Pf,Pg,PE] 149 Pch)
def p70 : Plan := .next 7 [(PbG,.exit),(Po,.tail 7),(PaC,.tail 2),(Pl,.tail 2)]
def s71 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,Pf,Pg,PC] 149 PdD)
def p71 : Plan := .next 5 [(PA,.tail 5),(PE,.tail 4),(Po,.tail 5),(Pl,.tail 2)]
def s72 : Node := (n0 [61,73,Pk,PG,Pv,Ps,Pc,Pf,Pg] 130 PbH)
def p72 : Plan := .next 6 [(PC,.exit),(PA,.tail 6),(PE,.exit),(PbG,.tail 4),(Po,.tail 3),(PaC,.tail 2)]
def s73 : Node := (n0 [61,73,Pk,PG,Pv,Ps,Pc,Pb,Pf] 125 PbL)
def p73 : Plan := .next 4 [(Pt,.exit),(PM,.exit),(Pau,.exit),(Pg,.exit),(PC,.tail 4),(PA,.tail 4),(PE,.tail 4),(PbG,.tail 2),(Po,.tail 2)]
def s74 : Node := (n0 [Px,Pv,Paq,Pt,PM,Pg,Ph,PE] 173 Pch)
def p74 : Plan := .next 2 [(PL,.next 4 [(PU,.tail 4),(Pu,.tail 3),(PF,.tail 2)]),(Pu,.tail 2)]
def s75 : Node := (n0 [73,Px,Pv,Paq,Pt,PM,Pg,Ph] 154 PcD)
def p75 : Plan := .next 1 [(PE,.exit)]
def s76 : Node := (n0 [73,Px,Pv,Pe,Paq,Pt,PM,Pg] 151 PbH)
def p76 : Plan := .next 6 [(Pbd,.tail 6),(Ph,.exit)]
def s77 : Node := (n0 [73,Px,Pv,Pb,Pe,Paq,PM,PK] 147 15990782)
def p77 : Plan := .next 5 [(Pg,.tail 5),(Ph,.tail 5)]
def s78 : Node := (n0 [73,Px,Pv,Pb,Pe,Paq,Pt,PM] 146 12535808)
def p78 : Plan := .next 2 [(PK,.exit),(Pg,.exit),(Pbd,.tail 2),(Ph,.tail 2)]
def s79 : Node := (n0 [73,Px,PG,Pv,Pb,Pe,Paq,Pt] 135 Pbn)
def p79 : Plan := .next 5 [(PM,.exit),(PK,.tail 5),(Pg,.tail 3),(Pbd,.tail 2),(Ph,.tail 2)]
def s80 : Node := (n0 [61,73,Px,PG,Pv,Pb,Pe,Paq] 118 6241034)
def p80 : Plan := .next 5 [(Pt,.exit),(PM,.tail 5),(Pg,.tail 3)]
def s81 : Node := (n0 [73,Pk,PG,Pv,Pb,Pe,Pt,PaY] 135 10368962)
def p81 : Plan := .tail 7
def s82 : Node := (n0 [73,Pk,Px,PG,Pv,Ps,Pb,Pe,Pt] 134 Pbn)
def p82 : Plan := .next 5 [(PaY,.exit),(PM,.tail 5),(Pau,.tail 4),(PK,.tail 3),(Pg,.tail 2)]
def s83 : Node := (n0 [61,73,Pk,Px,PG,Pv,Ps,Pb,Pe] 117 PbM)
def p83 : Plan := .next 5 [(Paq,.exit),(Pt,.exit),(PaY,.tail 5),(PM,.tail 4),(Pau,.tail 2),(Pg,.tail 2)]
def s84 : Node := (n0 [61,73,Pv,Ps,Pg,Pbr,Pq,PF] 160 1769996288)
def p84 : Plan := .tail 4
def s85 : Node := (n0 [61,73,Px,Pv,Ps,Pg,Pbr,Pq] 137 PcG)
def p85 : Plan := .next 3 [(1009327783,.tail 2),(Pbm,.tail 3),(PF,.exit),(Pax,.tail 3),(Pa,.tail 3),(3027736903,.tail 2),(3373643551,.tail 2),(Pbi,.tail 2)]
def s86 : Node := (n0 [61,73,Px,Pv,Ps,Pg,Pl,Pbr] 134 199005824)
def p86 : Plan := .next 4 [(Pq,.exit),(632506681,.tail 3),(1009327783,.tail 3),(Pbm,.tail 3),(PF,.tail 4),(Pax,.tail 3),(Pa,.tail 2)]
def s87 : Node := (n0 [61,73,Px,Pv,Ps,PS,Pg,Pl] Pk Pcf)
def p87 : Plan := .next 4 [(Pdv,.tail 4),(Pbr,.exit),(210852721,.tail 4),(Pq,.tail 3),(758709703,.tail 2)]
def s88 : Node := (n0 [61,73,Px,Pv,Ps,Pc,PS,Pg] 118 PbH)
def p88 : Plan := .next 5 [(PbG,.tail 5),(Pl,.exit),(PaL,.tail 2),(120266623,.tail 2),(Pdv,.tail 2),(Pbr,.tail 3)]
def s89 : Node := (n0 [73,Px,Pv,Ps,Pc,Pb,PS,PC] 132 PdD)
def p89 : Plan := .tail 7
def s90 : Node := (n0 [61,Px,Pv,Pc,Pb,PS,Pau] 116 14349464)
def p90 : Plan := .tail 6
def s91 : Node := (n0 [61,73,Px,Pv,Ps,Pc,Pb,PS] 113 PcW)
def p91 : Plan := .next 5 [(Pau,.exit),(Pg,.exit),(Pbd,.tail 5),(PC,.exit),(PE,.tail 4),(PbG,.tail 2),(Pl,.tail 2)]
def s92 : Node := (n0 [73,Pk,Px,PG,Pv,Ps,Pc,Pb,Pt] 129 Pbn)
def p92 : Plan := .next 5 [(PaY,.tail 5),(PM,.tail 4),(Pau,.tail 3),(PK,.tail 2)]
def s93 : Node := (n0 [61,73,Pk,Px,PG,Pv,Ps,Pc,Pb] 112 PaO)
def p93 : Plan := .next 6 [(PS,.exit),(Pf,.exit),(Pe,.exit),(Paq,.tail 6),(Pt,.exit),(PaY,.tail 2),(PM,.tail 2)]
def s94 : Node := (n0 [Px,PG,PQ,Pi,Ph,PL,Pbc] 150 303792128)
def p94 : Plan := .next 10 [(PaM,.tail 10),(PU,.next 5 [(PX,.tail 5),(Pu,.tail 4),(Pcu,.tail 3)]),(Pu,.tail 3)]
def s95 : Node := (n0 [73,Px,PQ,Pi,Ph,PL,Pbh] 144 398011904)
def p95 : Plan := .next 6 [(PaM,.tail 6),(PdZ,.tail 6),(PU,.tail 6)]
def s96 : Node := (n0 [73,Pk,Px,PG,PQ,Pi,Ph,PL] 135 PdY)
def p96 : Plan := .next 7 [(Pbc,.exit),(328048873,.tail 6),(Pbh,.exit),(PaM,.tail 7),(PdZ,.tail 6),(PU,.tail 5)]
def s97 : Node := (n0 [73,Pk,Px,PG,PQ,Pi,Pt,Ph] 130 PcD)
def p97 : Plan := .next 3 [(PL,.exit),(Pbc,.tail 2),(328048873,.tail 2),(Pbh,.tail 3),(PaM,.tail 2)]
def s98 : Node := (n0 [73,Pk,Px,PG,PQ,Pi,Pe,Pt] Pk Pbn)
def p98 : Plan := .next 7 [(Pbd,.tail 7),(Ph,.exit),(PE,.tail 6),(PL,.tail 2)]
def s99 : Node := (n0 [Pk,Px,Pi,PM,PC,PE,Pu,Pcu] 178 1610283008)
def p99 : Plan := .next 4 [(PF,.tail 4),(Pa,.tail 4),(Pn,.tail 2)]
def s100 : Node := (n0 [Pk,Px,PQ,Pi,PM,PC,PE,Pu] 167 PcO)
def p100 : Plan := .next 5 [(Pcu,.exit),(PF,.tail 5),(Pa,.tail 3)]
def s101 : Node := (n0 [Pk,Px,PQ,Pi,PM,PC,Ph,PE] 162 Pch)
def p101 : Plan := .next 6 [(PaM,.tail 3),(Pu,.exit),(Pcu,.tail 6),(PF,.tail 3),(Pa,.tail 2)]
def s102 : Node := (n0 [73,Pk,Px,PQ,Pi,PM,PC,Ph] 143 PcD)
def p102 : Plan := .next 1 [(PE,.exit)]
def s103 : Node := (n0 [73,Pk,Px,PQ,Pi,Pe,PM,PC] 140 PdD)
def p103 : Plan := .next 1 [(Ph,.exit)]
def s104 : Node := (n0 [61,73,Pk,Px,PQ,Pi,Pe,PM] 121 12535808)
def p104 : Plan := .next 4 [(Pbd,.tail 4),(PC,.exit),(Ph,.tail 4),(PE,.tail 2)]
def s105 : Node := (n0 [61,73,Pk,Px,PG,PQ,Pi,Pe] 110 PbM)
def p105 : Plan := .next 3 [(Pt,.exit),(PM,.exit),(Pbd,.tail 3),(PC,.tail 3),(Ph,.tail 3),(PE,.tail 2)]
def s106 : Node := (n0 [61,73,Pk,Px,PG,Pc,PQ,Pi] 105 Pbt)
def p106 : Plan := .next 5 [(Pe,.exit),(Pt,.tail 5),(PM,.tail 4)]
def s107 : Node := (n0 [73,Pv,Pc,PQ,PS,Pf,Pt] 129 Pbn)
def p107 : Plan := .next 4 [(Pl,.tail 2),(Pbr,.next 1 [(PL,.next 6 [(PdZ,.tail 5),(PU,.tail 6),(PcN,.tail 3),(Pcu,.tail 2)])]),(PL,.tail 4)]
def s108 : Node := (n0 [61,73,Pv,Pc,PQ,PS,Pf] 112 PbL)
def p108 : Plan := .next 4 [(Pt,.exit),(PC,.tail 4),(PE,.tail 2)]
def s109 : Node := (n0 [61,73,Px,Pv,Pc,PQ,PS] 99 PcW)
def p109 : Plan := .next 4 [(Pf,.exit),(Pe,.tail 4)]
def s110 : Node := (n0 [61,73,Pk,Px,PG,Pv,Pc,PQ] 98 786272)
def p110 : Plan := .next 6 [(Pi,.exit),(PS,.exit),(Pf,.tail 6)]
def s111 : Node := (n0 [73,Pk,Px,Ps,PZ,Pi,PX,Pu] 144 PcO)
def p111 : Plan := .next 4 [(PF,.tail 4),(PaK,.tail 3),(Pa,.tail 3),(3027736903,.tail 2),(3184091167,.tail 2)]
def s112 : Node := (n0 [73,Pk,Px,Ps,PZ,Pi,Ph,PX] 139 1023410042)
def p112 : Plan := .next 4 [(Pu,.exit),(PF,.tail 4),(PaK,.tail 2),(Pa,.tail 3)]
def s113 : Node := (n0 [73,Pk,Px,Ps,PZ,Pi,Ph,PU] 138 511705022)
def p113 : Plan := .next 6 [(PdE,.tail 6),(PX,.exit),(Pu,.tail 5),(PF,.tail 3),(Pa,.tail 2)]
def s114 : Node := (n0 [73,Pk,Ps,PZ,Ph,PaM,PX] 140 1023410042)
def p114 : Plan := .next 4 [(Pu,.tail 4),(PaK,.tail 4),(Pa,.tail 3),(3184091167,.tail 2),(Pbi,.tail 2),(Pn,.tail 2)]
def s115 : Node := (n0 [73,Pk,Ps,PZ,Ph,PaM,PU] 139 511705022)
def p115 : Plan := .next 4 [(PX,.exit),(Pu,.tail 4),(PaK,.tail 3),(Pa,.tail 3),(3184091167,.tail 2)]
def s116 : Node := (n0 [73,Pk,Ps,PZ,Ph,PL,PaM] 138 442444634)
def p116 : Plan := .next 3 [(PU,.exit),(Pu,.tail 3),(Pa,.tail 2)]
def s117 : Node := (n0 [73,Pk,Px,Ps,PZ,Pi,Ph,PL] 137 PdY)
def p117 : Plan := .next 5 [(Pbc,.tail 5),(PaM,.exit),(PU,.exit),(PdE,.tail 3),(Pu,.tail 3),(PF,.tail 2)]
def s118 : Node := (n0 [73,Pk,Px,Ps,PZ,Pi,Pt,Ph] 132 PcD)
def p118 : Plan := .next 3 [(PL,.exit),(Pbc,.tail 3),(PaM,.tail 3)]
def s119 : Node := (n0 [73,Pk,Px,Ps,PZ,Pi,Pe,Pt] 129 Pbn)
def p119 : Plan := .next 6 [(Pbd,.tail 6),(Ph,.exit),(PE,.tail 5),(PL,.tail 2)]
def s120 : Node := (n0 [61,73,Pk,PZ,Pi,Pe,PaY] 113 10368962)
def p120 : Plan := .tail 6
def s121 : Node := (n0 [61,73,Pk,Px,Ps,PZ,Pi,Pe] 112 PbM)
def p121 : Plan := .next 4 [(Paq,.tail 4),(Pt,.exit),(PaY,.exit),(Pau,.tail 3),(Pbd,.tail 3),(PC,.tail 3),(Ph,.tail 3),(PE,.tail 2)]
def s122 : Node := (n0 [61,73,Pk,Px,Ps,Pc,PZ,Pi] 107 Pbt)
def p122 : Plan := .next 6 [(Pe,.exit),(Paq,.tail 6),(Pt,.tail 5),(PaY,.tail 3)]
def s123 : Node := (n0 [61,73,Pk,Px,Pv,Pc,PZ,PQ] 105 786272)
def p123 : Plan := .next 5 [(Pbd,.tail 5),(PC,.tail 4),(PA,.tail 3),(PE,.tail 3),(PaC,.tail 2),(Pl,.tail 2)]
def s124 : Node := (n0 [61,73,Pk,Px,Pv,Ps,Pc,PZ] 100 783488)
def p124 : Plan := .next 7 [(PQ,.exit),(Pi,.exit),(Pf,.tail 7),(Pe,.tail 3)]
def s125 : Node := (n0 [73,Pk,PG,Pv,Ps,Pr,Pq,Pz] 151 PbX)
def p125 : Plan := .next 3 [(Pa,.tail 3),(Pab,.tail 3),(Pbi,.tail 2),(Pn,.tail 2)]
def s126 : Node := (n0 [73,Pk,PG,Pv,Ps,PB,Pr,Pq,Pa] 177 Pay)
def p126 : Plan := .tail 4
def s127 : Node := (n0 [73,Pk,PG,Pv,Ps,PB,Pr,Pq] 146 PcG)
def p127 : Plan := .next 4 [(PaK,.tail 4),(Pz,.exit),(Pa,.exit),(Pab,.tail 4),(Pbi,.tail 2)]
def s128 : Node := (n0 [73,Pk,PG,Pv,Ps,PB,Pl,Pr] 143 PcH)
def p128 : Plan := .next 5 [(Pq,.exit),(PaK,.tail 5),(Pz,.tail 5),(Pa,.tail 3),(Pab,.tail 2)]
def s129 : Node := (n0 [73,Pk,Ps,Po,PB,Pl,PaP] 143 401096888)
def p129 : Plan := .next 4 [(Pr,.tail 4),(Pq,.tail 4),(PaK,.tail 3),(Pz,.tail 3),(Pa,.tail 2)]
def s130 : Node := (n0 [73,Pv,Ps,Po,PB,Pl,Pbh] 149 398011904)
def p130 : Plan := .tail 4
def s131 : Node := (n0 [73,Pk,PG,Pv,Ps,Po,PB,Pl] 140 Pcf)
def p131 : Plan := .next 6 [(Pbc,.tail 5),(Pbh,.exit),(PaP,.exit),(Pr,.exit),(Pq,.tail 6),(Pz,.tail 2)]
def s132 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,Po,PB] 131 63963008)
def p132 : Plan := .next 4 [(Pl,.exit),(PT,.tail 4),(Pbc,.tail 2)]
def s133 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,PJ,Po] 124 Pcg)
def p133 : Plan := .next 4 [(PB,.exit),(Pl,.tail 4)]
def s134 : Node := (n0 [73,PG,Pv,Ps,PJ,Pf,PA] 120 33292034)
def p134 : Plan := .next 7 [(Po,.tail 5),(PB,.tail 7)]
def s135 : Node := (n0 [Pk,PG,Pv,Ps,Pc,PJ,Pf,PE] 138 Pch)
def p135 : Plan := .tail 6
def s136 : Node := (n0 [73,Pk,PG,Pv,Ps,Pc,PJ,Pf] 119 PbL)
def p136 : Plan := .next 6 [(PA,.exit),(PE,.exit),(Po,.exit),(PB,.tail 6),(Pl,.tail 2)]
def s137 : Node := (n0 [73,Pk,Px,PG,Pv,Ps,Pc,PJ] 106 Pdn)
def p137 : Plan := .next 5 [(Pf,.exit),(Pe,.tail 5),(Paq,.tail 2),(PM,.tail 2)]
def s138 : Node := (n0 [73,PG,Pf,Pj,Pe,Paq,Pt] 137 Pbn)
def p138 : Plan := .next 8 [(PM,.tail 8),(PK,.tail 3),(Ph,.tail 4),(PE,.tail 2)]
def s139 : Node := (n0 [61,73,PG,Pf,Pj,Pe,Paq] 120 6241034)
def p139 : Plan := .next 5 [(Pt,.exit),(PM,.tail 5),(PC,.tail 3),(Ph,.tail 2)]
def s140 : Node := (n0 [73,Pk,PG,Ps,Pf,Pj,Pe,Pt] 136 Pbn)
def p140 : Plan := .next 4 [(PM,.next 7 [(Pau,.tail 7),(PK,.tail 4),(Ph,.tail 2)]),(Pau,.tail 4),(PK,.tail 3)]
def s141 : Node := (n0 [61,73,Pk,PG,Ps,Pf,Pj,Pe] 119 PbM)
def p141 : Plan := .next 4 [(Paq,.exit),(Pt,.exit),(PM,.tail 4)]
def s142 : Node := (n0 [61,73,Pk,PG,Ps,Pc,Pf,Pj] 114 2096894)
def p142 : Plan := .next 5 [(Pe,.exit),(Paq,.tail 5),(Pt,.tail 4),(PM,.tail 2)]
def s143 : Node := (n0 [61,73,Pk,PG,Ps,Pc,Pi,Pf] 113 PbL)
def p143 : Plan := .next 4 [(Pj,.exit),(Pe,.tail 4)]
def s144 : Node := (n0 [73,Ps,Pi,PS,Pf,Pe,PK] 137 15990782)
def p144 : Plan := .tail 5
def s145 : Node := (n0 [73,Ps,Pi,PS,Pf,Pe,Pt] 136 Pbn)
def p145 : Plan := .next 9 [(Pau,.tail 7),(PK,.exit),(Ph,.tail 9),(PE,.tail 2)]
def s146 : Node := (n0 [61,73,Ps,Pi,PS,Pf,Pe] 119 PbM)
def p146 : Plan := .next 4 [(Pt,.exit),(Pau,.tail 4),(PC,.tail 3),(Ph,.tail 3),(PE,.tail 2)]
def s147 : Node := (n0 [61,73,Ps,Pc,Pi,PS,Pf] 114 PbL)
def p147 : Plan := .next 3 [(Pe,.exit),(Pt,.tail 3)]
def s148 : Node := (n0 [61,73,Px,Ps,Pc,Pi,PS] 101 PcW)
def p148 : Plan := .next 3 [(Pf,.exit),(Pj,.next 3 [(Pe,.next 8 [(Pt,.tail 8),(PaY,.tail 3)]),(Pt,.tail 3)]),(Pe,.tail 3),(Pt,.tail 2)]
def s149 : Node := (n0 [61,73,Pk,Px,PG,Ps,Pc,Pi] 100 Pbt)
def p149 : Plan := .next 5 [(PS,.exit),(Pf,.exit),(Pj,.tail 5),(Pe,.tail 2)]
def s150 : Node := (n0 [61,73,Pk,Px,PG,Pv,Ps,Pc] 93 Pcb)
def p150 : Plan := .next 7 [(PJ,.exit),(Pb,.exit),(569983,.tail 7),(PZ,.exit),(PQ,.exit),(Pi,.exit),(PS,.tail 3),(Pf,.tail 2)]
def s151 : Node := (n0 [Pk,Ps,PO,Pd,PaP,Pa,Pcc,Pan] 202 PdV)
def p151 : Plan := .tail 4
def s152 : Node := (n0 [Ps,PO,Pd,Pf,Pa,Pcc,PcP] 188 407514437192)
def p152 : Plan := .tail 5
def s153 : Node := (n0 [Pk,Ps,PO,Pd,Pf,PaP,Pa,Pcc] 185 130996485248)
def p153 : Plan := .next 3 [(PaV,.tail 3),(Pan,.exit),(261992970493,.tail 3),(Pby,.tail 3),(PcP,.exit),(PbO,.tail 2)]
def s154 : Node := (n0 [Pk,PO,Pd,PaP,PX,Pa,PaV,Pan] 218 PdV)
def p154 : Plan := .tail 4
def s155 : Node := (n0 [Pk,PO,Pd,Pf,PaP,PX,Pa,PaV] 201 206116487168)
def p155 : Plan := .next 5 [(Pan,.exit),(Pby,.tail 4),(PcP,.tail 5),(523985940991,.tail 2)]
def s156 : Node := (n0 [Pk,Ps,PO,Pd,Pf,PaP,PX,Pa] 178 Pay)
def p156 : Plan := .next 5 [(Pcc,.exit),(PaV,.exit),(Pan,.tail 5),(Pby,.tail 3),(PcP,.tail 4)]
def s157 : Node := (n0 [Pk,Ps,PO,Pf,PaP,Pp,Pcc] 165 130996485248)
def p157 : Plan := .next 5 [(PaV,.tail 2),(Pan,.tail 5),(261992970493,.tail 2),(PcP,.tail 4),(PbO,.tail 2)]
def s158 : Node := (n0 [Pk,Ps,PO,Pf,PaP,PX,Pp] 158 Pbv)
def p158 : Plan := .next 6 [(Pcc,.exit),(PaV,.tail 6),(Pan,.tail 5),(PcP,.tail 4)]
def s159 : Node := (n0 [Pk,Ps,PO,Pd,Pf,PaP,PX] 147 1023410042)
def p159 : Plan := .next 1 [(Pp,.exit),(Pa,.exit)]
def s160 : Node := (n0 [Pk,Ps,PO,Pd,Pf,PaP,PU] 146 511705022)
def p160 : Plan := .next 3 [(PX,.exit),(Pp,.tail 3),(Pa,.tail 2)]
def s161 : Node := (n0 [Pk,Ps,PO,Pd,Pf,PL,PaP] 145 401096888)
def p161 : Plan := .next 2 [(PU,.exit),(Pp,.tail 2)]
def s162 : Node := (n0 [Pk,PG,Pv,Ps,PO,Pd,Pf,PL] 142 PdY)
def p162 : Plan := .next 7 [(Pbh,.tail 5),(PaP,.exit),(PU,.tail 7)]
def s163 : Node := (n0 [Pk,PG,Pv,Ps,PO,Pd,Pf,Pt] 137 Pbn)
def p163 : Plan := .next 4 [(151895047,.tail 4),(PL,.exit)]
def s164 : Node := (n0 [61,Pk,PG,Pv,Ps,PO,Pd,Pf] 120 PbL)
def p164 : Plan := .next 6 [(Pt,.exit),(PM,.tail 6),(PC,.tail 2),(PbG,.tail 2),(Po,.tail 2)]
def s165 : Node := (n0 [61,Pk,Px,PG,Pv,Ps,PO,Pd] 107 Pdl)
def p165 : Plan := .next 4 [(PS,.tail 4),(Pf,.exit),(Paq,.tail 4),(Pt,.tail 3)]
def s166 : Node := (n0 [61,Pk,PG,PO,Pb,Pj,PaY] 115 10368962)
def p166 : Plan := .next 5 [(PM,.tail 5),(Pg,.tail 3)]
def s167 : Node := (n0 [Pk,Px,PG,Ps,PO,Pb,Pj,Pt] 131 Pbn)
def p167 : Plan := .tail 9
def s168 : Node := (n0 [61,Pk,Px,PG,Ps,PO,Pb,Pj] 114 2096894)
def p168 : Plan := .next 6 [(Paq,.tail 6),(Pt,.exit),(PaY,.exit),(PM,.tail 4),(Pg,.tail 2)]
def s169 : Node := (n0 [Pk,PG,Ps,PO,Pb,Pi,Pf,Pt] 143 Pbn)
def p169 : Plan := .tail 7
def s170 : Node := (n0 [61,Pk,PG,Ps,PO,Pb,Pi,Pf] 126 PbL)
def p170 : Plan := .next 5 [(Pt,.exit),(PM,.tail 5),(Pg,.tail 4),(PC,.tail 2),(PbG,.tail 2),(Po,.tail 2)]
def s171 : Node := (n0 [61,Px,Ps,PO,Pb,Pi,PS] 114 PcW)
def p171 : Plan := .next 3 [(Pg,.next 5 [(PaL,.tail 3),(Pdv,.tail 3),(Pbr,.tail 5),(252361063,.tail 2),(PaM,.tail 2)]),(PC,.tail 3)]
def s172 : Node := (n0 [61,Pk,Px,PG,Ps,PO,Pb,Pi] 113 Pbt)
def p172 : Plan := .next 5 [(PS,.exit),(Pf,.exit),(Pj,.exit),(Paq,.tail 5),(Pt,.tail 5),(PaY,.tail 2)]
def s173 : Node := (n0 [61,Pk,Px,PG,Pv,Ps,PO,Pb] 106 PaO)
def p173 : Plan := .next 6 [(PZ,.tail 6),(PQ,.tail 6),(Pi,.exit),(Pd,.exit),(PS,.tail 5),(Pf,.tail 3)]
def s174 : Node := (n0 [Pk,Px,PG,Ps,PO,PJ,Pi] 107 Pbt)
def p174 : Plan := .next 7 [(Pf,.tail 7),(Pj,.tail 5)]
def s175 : Node := (n0 [Pk,Px,PG,Pv,Ps,PO,PJ] 100 Pdn)
def p175 : Plan := .next 2 [(PZ,.tail 2),(PQ,.tail 2),(Pi,.exit),(PS,.tail 2),(Pf,.tail 2)]
def s176 : Node := (n0 [61,Pk,Px,PG,Pv,PO,PQ] 92 786272)
def p176 : Plan := .next 2 [(Pi,.next 10 [(PS,.tail 5),(Pf,.tail 10),(Pj,.tail 2)]),(PS,.tail 2)]
def s177 : Node := (n0 [61,Pk,Px,PG,Pv,Ps,PO] 87 149504)
def p177 : Plan := .next 4 [(PJ,.exit),(Pb,.exit),(PZ,.next 6 [(PQ,.tail 4),(Pi,.tail 6)]),(PQ,.exit),(Pi,.tail 4),(PS,.tail 2)]
def s178 : Node := (n0 [73,PI,Pb,PQ,PS,Pf,Pt] 137 Pbn)
def p178 : Plan := .next 4 [(Pbr,.next 1 [(PL,.next 6 [(PdZ,.tail 6),(PU,.tail 5),(PcN,.tail 2),(PaS,.tail 2)])]),(PL,.tail 4)]
def s179 : Node := (n0 [61,73,PI,Pb,PQ,PS,Pf] 120 PbL)
def p179 : Plan := .next 7 [(Pt,.exit),(Pg,.tail 7),(PC,.tail 3)]
def s180 : Node := (n0 [61,73,Px,PI,Pb,PQ,PS] 107 PcW)
def p180 : Plan := .next 1 [(Pf,.exit)]
def s181 : Node := (n0 [61,73,Pk,Px,PG,PI,Pb,PQ] 106 786272)
def p181 : Plan := .next 5 [(Pd,.tail 5),(PS,.exit),(Pf,.tail 4)]
def s182 : Node := (n0 [61,73,Pk,Px,PI,Pb,PZ,PQ] 113 786272)
def p182 : Plan := .tail 6
def s183 : Node := (n0 [61,73,Pk,Px,Ps,PI,Pb,PZ] 108 783488)
def p183 : Plan := .next 5 [(PQ,.exit),(Pd,.tail 5),(Pf,.tail 4)]
def s184 : Node := (n0 [61,73,Pk,Px,PG,Ps,PI,Pb] 101 PaO)
def p184 : Plan := .next 6 [(569983,.tail 6),(PZ,.exit),(PQ,.exit),(Pd,.tail 6),(PS,.tail 2)]
def s185 : Node := (n0 [61,73,Pk,Px,PG,Ps,PI] 82 524222)
def p185 : Plan := .next 4 [(Pb,.exit),(569983,.tail 4),(PZ,.tail 3),(PQ,.tail 3)]
def s186 : Node := (n0 [73,Pk,PG,Ps,PJ,PI,Pb,Pf] Pk PbL)
def p186 : Plan := .next 6 [(PE,.tail 5),(Po,.tail 6),(PB,.tail 3)]
def s187 : Node := (n0 [73,Pk,Px,PG,Ps,PJ,PI,Pb] 114 PaO)
def p187 : Plan := .next 3 [(Pf,.exit),(Paq,.tail 3),(PaY,.tail 2),(PM,.tail 2)]
def s188 : Node := (n0 [73,Pk,Px,PG,Ps,PJ,PI] 95 524222)
def p188 : Plan := .next 3 [(Pb,.exit),(PZ,.tail 3),(PQ,.next 1 [(PS,.next 1 [(Pf,.next 7 [(PE,.tail 5),(Po,.tail 7),(PB,.tail 4)])])]),(PS,.tail 2)]
def s189 : Node := (n0 [73,PD,PJ,Pb,PQ,PS,Po] 137 Pcg)
def p189 : Plan := .next 3 [(PB,.next 6 [(PT,.tail 6),(Pbr,.tail 6),(Pr,.tail 2)]),(Pbr,.tail 3)]
def s190 : Node := (n0 [73,PD,PJ,Pb,PQ,PS,Pf] 132 PbL)
def p190 : Plan := .next 5 [(PE,.tail 5),(Po,.exit),(PB,.tail 4)]
def s191 : Node := (n0 [73,Px,PD,PJ,Pb,PQ,PS] 119 PcW)
def p191 : Plan := .next 1 [(Pf,.exit)]
def s192 : Node := (n0 [73,Pk,Px,PG,PD,PJ,Pb,PQ] 118 786272)
def p192 : Plan := .next 3 [(Pd,.tail 3),(PS,.exit),(Pf,.tail 2)]
def s193 : Node := (n0 [73,Pk,Px,PG,Ps,PD,PJ,Pb] 113 PaO)
def p193 : Plan := .next 4 [(PZ,.tail 4),(PQ,.exit),(Pd,.tail 4),(PS,.tail 2)]
def s194 : Node := (n0 [73,Pk,Px,PG,Ps,PD,PJ] 94 Pdn)
def p194 : Plan := .next 3 [(PI,.exit),(Pb,.exit),(PZ,.tail 3),(PQ,.tail 3)]
def s195 : Node := (n0 [61,73,Pk,Px,PG,Ps,PD,Pb] 100 PaO)
def p195 : Plan := .next 6 [(569983,.tail 5),(PZ,.tail 6),(PQ,.tail 4),(Pd,.tail 3)]
def s196 : Node := (n0 [61,73,Pk,Px,PG,Ps,PD] 81 PcQ)
def p196 : Plan := .next 4 [(PJ,.exit),(PI,.exit),(Pb,.exit),(569983,.tail 4),(PZ,.tail 2),(PQ,.tail 2)]
def s197 : Node := (n0 [61,73,Pk,Px,PG,Pv,Ps,Pb] 95 PaO)
def p197 : Plan := .next 5 [(569983,.next 6 [(PZ,.tail 6),(PQ,.tail 6),(Pi,.tail 4),(Pd,.tail 2)]),(PZ,.tail 5),(PQ,.tail 5),(Pi,.tail 3),(Pd,.tail 2)]
def s198 : Node := (n0 [73,Pk,Px,PG,Pv,Ps,PJ] 89 Pdn)
def p198 : Plan := .next 3 [(Pb,.next 6 [(PZ,.tail 6),(PQ,.tail 6),(Pi,.tail 4),(Pd,.tail 2)]),(PZ,.tail 3),(PQ,.tail 3)]
def s199 : Node := (n0 [61,73,Pk,Px,PG,Pv,Ps] 76 24572)
def p199 : Plan := .next 4 [(PaD,.tail 3),(Pc,.exit),(PO,.exit),(PD,.exit),(PJ,.exit),(Pb,.exit),(569983,.tail 4),(PZ,.tail 2)]
def s200 : Node := (n0 [Pc,Pi,Paw,PE,PaQ,Pp,Pa,Pab,Pn] 245 PbV)
def p200 : Plan := .tail 6
def s201 : Node := (n0 [Pk,Pc,Pi,Paw,PE,PaQ,Pp,Pa,Pab] 220 PcM)
def p201 : Plan := .next 5 [(Pcv,.tail 4),(Pn,.exit),(6391074847,.tail 4),(6418333693,.tail 5),(PdF,.tail 4),(PaX,.tail 2)]
def s202 : Node := (n0 [Pk,PG,Pc,Pi,Paw,PE,PaQ,Pp,Pa] 201 Pay)
def p202 : Plan := .next 4 [(Pab,.exit),(Pcv,.tail 2),(Pn,.tail 4),(6391074847,.tail 2),(PdF,.tail 3),(PaX,.tail 2)]
def s203 : Node := (n0 [Pk,PG,Pc,Pi,Paw,PE,PaQ,Pp] 170 Pbv)
def p203 : Plan := .next 5 [(Pa,.exit),(Pab,.tail 5),(Pn,.tail 2),(PdF,.tail 2)]
def s204 : Node := (n0 [Pk,PG,Pc,Pi,Pd,Paw,PE,PaQ] 159 210870272)
def p204 : Plan := .next 4 [(Pp,.exit),(Pa,.next 5 [(Pab,.tail 5),(Pn,.tail 2),(PdF,.tail 2)]),(Pab,.tail 4)]
def s205 : Node := (n0 [Pk,PG,Pav,Pc,Pi,Pd,Paw,PE] 146 Pch)
def p205 : Plan := .next 3 [(PaQ,.exit),(Pbh,.tail 3)]
def s206 : Node := (n0 [73,Pk,PG,Pav,Pi,Pd,Paw,Pl] 136 Pcf)
def p206 : Plan := .next 7 [(PaQ,.tail 7),(229600621,.tail 4),(Pbh,.tail 3),(Pq,.tail 2)]
def s207 : Node := (n0 [73,Pk,PG,Pav,Pc,Pi,Pd,Paw] Pk 1572608)
def p207 : Plan := .next 8 [(PA,.tail 8),(PE,.exit),(Pl,.exit),(PaQ,.tail 3)]
def s208 : Node := (n0 [73,Pav,Pi,Pd,PS,Pl,Pcp] 143 100646912)
def p208 : Plan := .next 5 [(Pp,.tail 4),(Pa,.tail 5),(Pbe,.tail 2)]
def s209 : Node := (n0 [73,Paz,Pav,Pi,Pd,PS,Pl] 129 Pcf)
def p209 : Plan := .next 6 [(Pcp,.exit),(Pbr,.tail 6),(PaQ,.tail 5),(Pq,.tail 2)]
def s210 : Node := (n0 [73,Paz,Pav,Pc,Pi,Pd,PS] 120 PcW)
def p210 : Plan := .next 4 [(Pl,.exit),(Pcp,.tail 4),(Pbr,.tail 3)]
def s211 : Node := (n0 [73,PG,Pav,Pc,Pi,Pd,Pcd] 121 3120644)
def p211 : Plan := .next 1 [(Pe,.next 2 [(PM,.next 5 [(Ph,.tail 5),(PE,.tail 3)]),(Ph,.tail 2)])]
def s212 : Node := (n0 [73,Pk,PG,Paz,Pav,Pc,Pi,Pd] 119 Pdl)
def p212 : Plan := .next 3 [(PS,.exit),(Paw,.exit),(Pj,.next 5 [(PM,.tail 5),(Pcq,.tail 3),(PA,.tail 2),(PE,.tail 2)]),(Pcd,.exit),(Pe,.tail 3)]
def s213 : Node := (n0 [73,Pav,Pc,Pb,Pi,PS,Paw] Pk 1572608)
def p213 : Plan := .next 1 [(Pe,.next 2 [(Pg,.next 3 [(Ph,.next 8 [(Pbr,.tail 8),(PaQ,.tail 5),(229600621,.tail 2)]),(PE,.tail 3),(Pbr,.tail 3),(PaQ,.tail 2)]),(Ph,.tail 2)])]
def s214 : Node := (n0 [73,Paz,Pav,Pc,Pb,Pi,PS] 119 PcW)
def p214 : Plan := .next 6 [(Paw,.exit),(Pj,.tail 6)]
def s215 : Node := (n0 [73,Pk,PG,Paz,Pav,Pc,Pb,Pi] 118 Pbt)
def p215 : Plan := .next 7 [(Pd,.exit),(PS,.exit),(Paw,.tail 7),(Pj,.tail 4),(Pcd,.tail 2)]
def s216 : Node := (n0 [73,Pk,Paz,Pav,PZ,Pi,Pg,Ph] 138 PcD)
def p216 : Plan := .next 5 [(Pcp,.tail 5),(PaQ,.tail 4),(227807011,.tail 2)]
def s217 : Node := (n0 [73,Pk,Paz,Pav,PZ,Pi,Pe,Pg] 135 PbH)
def p217 : Plan := .next 5 [(Pcq,.tail 5),(Ph,.exit),(PE,.tail 3),(49930303,.tail 2),(Pcp,.tail 3),(PaQ,.tail 2)]
def s218 : Node := (n0 [73,Pk,Paz,Pav,Pb,PZ,Pi,Pe] 130 PbM)
def p218 : Plan := .next 5 [(Pg,.exit),(Pcq,.tail 5),(Ph,.tail 3),(PE,.tail 2)]
def s219 : Node := (n0 [73,Pk,Paz,Pav,Pc,Pb,PZ,Pi] 125 Pbt)
def p219 : Plan := .next 6 [(Pcd,.tail 6),(Pe,.exit),(Pg,.tail 3),(Pcq,.tail 2)]
def s220 : Node := (n0 [73,Pk,Paz,Pv,Pav,Pc,Pb,PZ] 118 783488)
def p220 : Plan := .next 3 [(Pi,.exit),(Pd,.next 6 [(Pcd,.tail 6),(Pe,.tail 6),(Pcq,.tail 2)]),(Paw,.tail 3),(Pcd,.tail 2)]
def s221 : Node := (n0 [73,Pk,PG,Paz,Pv,Pav,Pc,Pb] 111 PaO)
def p221 : Plan := .next 6 [(PZ,.exit),(Pi,.exit),(Pd,.tail 6),(PS,.tail 3)]
def s222 : Node := (n0 [Pk,PG,Pav,Pc,PD,Paw,PE] 124 Pch)
def p222 : Plan := .next 1 [(PaQ,.next 6 [(Pa,.tail 6),(Pab,.tail 4)])]
def s223 : Node := (n0 [73,Pk,PG,Pav,Pc,PD,Paw] 105 1572608)
def p223 : Plan := .next 7 [(PA,.tail 4),(PE,.exit),(Pl,.tail 7),(PaQ,.tail 3)]
def s224 : Node := (n0 [73,Pk,PG,Paz,Pav,Pc,PD] 97 PcQ)
def p224 : Plan := .next 6 [(PS,.tail 6),(Paw,.exit),(Pcd,.tail 5),(Pe,.tail 2)]
def s225 : Node := (n0 [73,Pk,PG,Paz,Pv,Pav,Pc] 92 Pcb)
def p225 : Plan := .next 5 [(PD,.exit),(Pb,.exit),(PZ,.tail 5),(Pi,.tail 4)]
def s226 : Node := (n0 [Pk,PG,Paz,Pv,Pav,PO] 86 149504)
def p226 : Plan := .next 4 [(PD,.tail 4),(Pb,.next 5 [(PZ,.tail 5),(Pi,.tail 4),(Pd,.tail 3),(PS,.tail 2)]),(PZ,.tail 3),(Pi,.tail 3)]
def s227 : Node := (n0 [73,Pk,PG,Paz,Pv,Pav] 75 25742)
def p227 : Plan := .next 6 [(Pc,.exit),(PO,.exit),(PD,.tail 6),(Pb,.tail 3)]
def s228 : Node := (n0 [Px,Pap,PO,Pd,Pe,PM,Pcp,PY] 170 Pea)
def p228 : Plan := .next 7 [(PF,.tail 7),(Pp,.tail 5),(Pa,.tail 3)]
def s229 : Node := (n0 [Pk,Px,Pap,PO,Pd,Pj,Pe,PM,Pcp] 169 100646912)
def p229 : Plan := .next 4 [(PY,.exit),(PF,.tail 4),(2030764543,.tail 3),(Pp,.tail 2)]
def s230 : Node := (n0 [Pk,Px,Paz,Pap,PO,Pd,Pj,Pe,PM] 155 12535808)
def p230 : Plan := .next 2 [(Pcp,.exit),(151895047,.tail 2),(252361063,.tail 2)]
def s231 : Node := (n0 [Pk,Px,PG,Pap,PO,Pd,Pj,Pe,Pcq] 156 25161728)
def p231 : Plan := .next 8 [(Ph,.tail 8),(PdG,.tail 2)]
def s232 : Node := (n0 [Pk,Px,PG,Paz,Pap,PO,Pd,Pj,Pe] 144 PbM)
def p232 : Plan := .next 4 [(PM,.exit),(Pcq,.exit),(Ph,.tail 4),(49930303,.tail 2),(PdG,.tail 3)]
def s233 : Node := (n0 [Pk,Px,PG,Paz,Pap,Pc,PO,Pd,Pj] 139 2096894)
def p233 : Plan := .next 4 [(Pcd,.tail 2),(Pe,.exit),(PM,.tail 4),(Pcq,.tail 2)]
def s234 : Node := (n0 [Pk,Px,PG,Paz,Pap,Pc,PO,Pi,Pd] 138 Pdl)
def p234 : Plan := .next 5 [(PS,.tail 3),(Paw,.tail 5),(Pf,.tail 5),(Pj,.exit),(Pcd,.tail 5),(Pe,.tail 2)]
def s235 : Node := (n0 [Paz,Pap,Pc,PO,Pb,Pi,PS,Pf] 151 PbL)
def p235 : Plan := .next 7 [(Pj,.tail 7),(Pe,.tail 4)]
def s236 : Node := (n0 [Px,Paz,Pap,Pc,PO,Pb,Pi,PS] 138 PcW)
def p236 : Plan := .next 7 [(Paw,.tail 7),(Pf,.exit),(Pj,.tail 4)]
def s237 : Node := (n0 [Pk,Px,PG,Pap,Pc,PO,Pb,Pi,Paw] 145 1572608)
def p237 : Plan := .next 5 [(Pf,.tail 5),(Pj,.tail 5)]
def s238 : Node := (n0 [Pk,Px,PG,Paz,Pap,Pc,PO,Pb,Pi] 137 Pbt)
def p238 : Plan := .next 7 [(Pd,.exit),(PS,.exit),(Paw,.exit),(Pf,.tail 7),(Pj,.tail 3),(Pcd,.tail 2)]
def s239 : Node := (n0 [Pk,Px,Paz,Pap,Pc,PO,Pb,PZ,Pi] 144 Pbt)
def p239 : Plan := .next 5 [(Pj,.tail 5),(Pcd,.tail 4),(Pe,.tail 5),(Pg,.tail 2)]
def s240 : Node := (n0 [Pk,Px,Paz,Pv,Pap,Pc,PO,Pb,PZ] 137 783488)
def p240 : Plan := .next 5 [(Pi,.exit),(Pd,.tail 5),(Paw,.tail 4),(Pf,.tail 4),(Pcd,.tail 2)]
def s241 : Node := (n0 [Pk,Px,PG,Paz,Pv,Pap,Pc,PO,Pb] 130 PaO)
def p241 : Plan := .next 6 [(PZ,.exit),(Pi,.exit),(Pd,.tail 6),(PS,.tail 4),(Paw,.tail 3),(Pf,.tail 2)]
def s242 : Node := (n0 [Pk,Px,PG,Paz,Pap,Pc,PO,PD] 116 PcQ)
def p242 : Plan := .next 5 [(PS,.tail 3),(Paw,.tail 5),(Pf,.tail 5),(Pcd,.tail 5),(Pe,.tail 2)]
def s243 : Node := (n0 [Pk,Px,PG,Paz,Pv,Pap,Pc,PO] 111 149504)
def p243 : Plan := .next 6 [(PD,.exit),(Pb,.exit),(PZ,.tail 6),(Pi,.tail 6),(PS,.tail 3),(Paw,.tail 2)]
def s244 : Node := (n0 [73,Pk,Px,PG,Paz,Pap,Pc,PI,Pb] 125 PaO)
def p244 : Plan := .next 6 [(PZ,.tail 6),(Pd,.tail 5),(PS,.tail 3),(Paw,.tail 2),(Pf,.tail 2)]
def s245 : Node := (n0 [73,Pk,Px,PG,Paz,Pap,Pc,PI] 106 524222)
def p245 : Plan := .next 3 [(Pb,.exit),(PZ,.tail 3),(PS,.tail 2)]
def s246 : Node := (n0 [73,Pk,Px,PG,Paz,Pap,Pc,PD] 105 PcQ)
def p246 : Plan := .next 5 [(PI,.exit),(Pb,.tail 5)]
def s247 : Node := (n0 [73,Pk,Px,PG,Paz,Pv,Pap,Pc] 100 Pcb)
def p247 : Plan := .next 6 [(PO,.exit),(PD,.exit),(Pb,.tail 6)]
def s248 : Node := (n0 [Px,PG,Paz,Pv,Pap,PcA] 86 74168)
def p248 : Plan := .next 5 [(PD,.tail 3),(Pb,.next 6 [(PZ,.tail 6),(Pi,.tail 5),(Pd,.tail 3),(Paw,.tail 2)]),(PZ,.tail 5),(Pi,.tail 3)]
def s249 : Node := (n0 [73,Pk,Px,PG,Paz,Pv,Pap] 83 31232)
def p249 : Plan := .next 4 [(Pbk,.tail 4),(PcA,.exit),(Pc,.exit),(PO,.next 4 [(PD,.next 6 [(PI,.tail 6),(Pb,.tail 5)]),(Pb,.tail 4)]),(PD,.tail 4)]
def s250 : Node := (n0 [61,73,PG,Paz,Pv,Pbk] 75 53594)
def p250 : Plan := .next 3 [(Pc,.next 7 [(PO,.tail 7),(PD,.tail 4)]),(PO,.tail 3)]
def s251 : Node := (n0 [61,Px,PG,Paz,Pv,PcA] 77 74168)
def p251 : Plan := .tail 6
def s252 : Node := (n0 [61,Pk,Px,PG,Pw,Ps] 70 24572)
def p252 : Plan := .next 6 [(49141,.composite),(Pbk,.tail 6),(PaD,.tail 6),(Pc,.tail 4)]
def s253 : Node := (n0 [Pk,Paz,Pw,PaB,Pc,PM] 98 12535808)
def p253 : Plan := .next 8 [(PA,.tail 4),(49930303,.tail 3),(Pl,.tail 8),(Pcp,.tail 3)]
def s254 : Node := (n0 [Pk,PG,Paz,Pw,PaB,Pc] 87 Pcb)
def p254 : Plan := .next 3 [(PM,.exit),(Pcq,.tail 3)]
def s255 : Node := (n0 [Pk,PG,Paz,Pw,PaB] 70 51482)
def p255 : Plan := .next 4 [(Pc,.exit),(Pb,.tail 4)]
def s256 : Node := (n0 [Pk,PG,Paz,Pw,Pav] 69 25742)
def p256 : Plan := .next 1 [(PaB,.exit)]
def s257 : Node := (n0 [Pk,Px,PG,Paz,Pw,Pap] 77 31232)
def p257 : Plan := .tail 7
def s258 : Node := (n0 [Px,Paz,15493,PH,Pc,PO] 94 149504)
def p258 : Plan := .next 4 [(Pb,.next 1 [(Pe,.next 6 [(Pg,.tail 6),(Pcq,.tail 3),(Ph,.tail 2)])]),(Paw,.tail 4),(Pf,.tail 3)]
def s259 : Node := (n0 [73,Px,Paz,15493,PH,Pc] 83 Pcb)
def p259 : Plan := .next 3 [(PO,.exit),(Pb,.tail 3)]
def s260 : Node := (n0 [73,Px,Paz,15493,PH] 66 97928)
def p260 : Plan := .next 2 [(Pc,.exit),(PO,.tail 2)]
def s261 : Node := (n0 [73,Px,Paz,Paa,15493,Pc] 80 Pcb)
def p261 : Plan := .tail 7
def s262 : Node := (n0 [61,Px,Paz,Paa,Pbj] 63 18542)
def p262 : Plan := .next 4 [(Pap,.next 8 [(PW,.next 6 [(Pb,.tail 5),(PV,.tail 6),(Paw,.tail 3)]),(Pb,.tail 8)]),(PH,.tail 4),(PaD,.tail 3)]
def s263 : Node := (n0 [73,Pk,Px,Ps,PK,Pg,Pq,Pbz] 151 802193408)
def p263 : Plan := .tail 5
def s264 : Node := (n0 [73,Pk,Px,Pah,Ps,PK,Pg,Pq] 136 PcG)
def p264 : Plan := .next 4 [(Pbz,.exit),(PdE,.tail 3),(PF,.tail 4),(PaK,.tail 2),(Pa,.tail 2)]
def s265 : Node := (n0 [73,Pk,Px,Ps,PK,Pg,Pl,PaH] 146 200548352)
def p265 : Plan := .tail 4
def s266 : Node := (n0 [73,Pk,Px,Pah,Ps,PK,Pg,Pl] 133 Pcf)
def p266 : Plan := .next 4 [(PaH,.exit),(Pbc,.tail 4),(Pq,.exit),(Pbz,.tail 4),(PdE,.tail 2),(PF,.tail 2)]
def s267 : Node := (n0 [73,Pk,Px,Pah,Ps,Pc,PK,Pg] 124 PbH)
def p267 : Plan := .next 2 [(Pl,.exit),(PaH,.tail 2)]
def s268 : Node := (n0 [73,Pk,Px,Pah,Ps,Pc,Pb,PK] 119 15990782)
def p268 : Plan := .next 3 [(Pg,.exit),(Pbd,.tail 3),(PA,.tail 3),(PE,.tail 2)]
def s269 : Node := (n0 [Pk,Px,Ps,Pc,Paf,PK,PbW] 135 4898937728)
def p269 : Plan := .tail 4
def s270 : Node := (n0 [73,Pk,Px,Ps,Pc,Pb,Paf,PK] 128 15990782)
def p270 : Plan := .next 3 [(3027736903,.tail 3),(Pbi,.tail 3),(4061658373,.tail 2),(Pn,.tail 2),(PbW,.exit),(7320014263,.tail 2)]
def s271 : Node := (n0 [73,Pk,Px,Ps,Pc,Pt,Paf,Pg] 132 PbH)
def p271 : Plan := .tail 4
def s272 : Node := (n0 [73,Pk,Px,Ps,Pc,Pb,Pt,Paf] Pk 12534272)
def p272 : Plan := .next 6 [(PK,.exit),(Pg,.exit),(Pbd,.tail 6),(PA,.tail 5),(PE,.tail 5)]
def s273 : Node := (n0 [Pk,Px,Pah,Pc,Pb,Pt,Pau] 121 14349464)
def p273 : Plan := .next 3 [(PK,.tail 3),(Pg,.next 7 [(PaH,.tail 7),(PL,.tail 5)])]
def s274 : Node := (n0 [73,Pk,Pah,Pc,Pb,Pt,PaY] 119 10368962)
def p274 : Plan := .next 6 [(PA,.tail 6),(PE,.tail 5),(Pl,.tail 4)]
def s275 : Node := (n0 [Pk,Px,Ps,Pc,Pb,Pt,PbZ] 121 14296904)
def p275 : Plan := .next 5 [(PK,.tail 5),(Pg,.tail 4),(PA,.tail 2),(Pl,.tail 2)]
def s276 : Node := (n0 [73,Pk,Px,Pah,Ps,Pc,Pb,Pt] 118 Pbn)
def p276 : Plan := .next 6 [(PaY,.exit),(Paf,.exit),(PbZ,.exit),(Pau,.exit),(PK,.exit),(Pg,.tail 6),(Pbd,.tail 2),(PA,.tail 2)]
def s277 : Node := (n0 [Pk,Px,Ps,Pe,PE,Pbz,PbU] 145 1023408224)
def p277 : Plan := .tail 5
def s278 : Node := (n0 [61,Pk,Px,Ps,Pb,Pe,PE,Pbz] 140 802193408)
def p278 : Plan := .next 4 [(PbU,.exit),(Pbm,.tail 3),(PF,.tail 4),(Pax,.tail 4),(Pa,.tail 3)]
def s279 : Node := (n0 [Pk,Pah,Pb,Pe,PE,632506681] 126 632506682)
def p279 : Plan := .tail 4
def s280 : Node := (n0 [61,Pk,Px,Pah,Ps,Pb,Pe,PE] 125 Pch)
def p280 : Plan := .next 4 [(380703073,.tail 3),(632506681,.exit),(Pbz,.exit),(PbU,.tail 4),(Pbm,.tail 2),(PF,.tail 4),(Pax,.tail 3),(Pa,.tail 2)]
def s281 : Node := (n0 [73,Pk,Px,Pah,Pb,Pe,PbG] 111 47962592)
def p281 : Plan := .next 5 [(PaH,.next 5 [(Pbc,.tail 2),(PdE,.tail 4),(PaS,.tail 5),(1534802911,.tail 5),(PF,.tail 3)]),(Pbc,.tail 5),(Pbz,.tail 3)]
def s282 : Node := (n0 [61,73,Pk,Px,Pah,Ps,Pb,Pe] 106 PbM)
def p282 : Plan := .next 4 [(PE,.exit),(47786911,.tail 3),(PbG,.exit),(PaC,.tail 4),(PaL,.tail 3),(120266623,.tail 2),(191147647,.tail 2),(Pdv,.tail 3),(PaH,.tail 2)]
def s283 : Node := (n0 [61,Px,Pah,Pc,Paq,Pg,PE] 126 Pch)
def p283 : Plan := .next 3 [(47786911,.tail 2),(Pl,.next 5 [(191147647,.tail 3),(PaH,.tail 4),(Pq,.tail 5),(Pbz,.tail 3)]),(PaL,.tail 2),(PaH,.tail 3)]
def s284 : Node := (n0 [73,Px,Pah,Pc,Paq,Pg,PC] 126 PdD)
def p284 : Plan := .tail 7
def s285 : Node := (n0 [61,73,Px,Pah,Pc,Paq,Pg] 107 PbH)
def p285 : Plan := .next 4 [(Pbd,.tail 4),(PC,.exit),(PE,.exit),(47786911,.tail 3),(Pl,.tail 3)]
def s286 : Node := (n0 [61,Px,Pc,Pb,Paq,Paf,PE] 130 Pch)
def p286 : Plan := .next 6 [(PbU,.tail 6),(Pbm,.tail 2),(PF,.tail 5),(Pax,.tail 2),(Pa,.tail 2)]
def s287 : Node := (n0 [61,73,Px,Pc,Pb,Paq,Paf] 111 12534272)
def p287 : Plan := .next 5 [(PE,.exit),(Pl,.tail 5)]
def s288 : Node := (n0 [61,73,Px,Pah,Pc,Pb,Paq] 102 6241034)
def p288 : Plan := .next 6 [(Paf,.exit),(PbZ,.tail 6),(Pg,.exit),(Pbd,.tail 3),(PC,.tail 3),(PE,.tail 3),(Pl,.tail 2)]
def s289 : Node := (n0 [61,73,Pk,Pc,PaY,Paf,Pg] 116 PbH)
def p289 : Plan := .next 4 [(PC,.tail 4),(PA,.tail 4),(PE,.tail 4),(PaC,.tail 4),(Pl,.tail 2),(Pao,.tail 2)]
def s290 : Node := (n0 [61,73,Pk,Pc,Pb,PaY,Paf] 111 12534272)
def p290 : Plan := .next 3 [(Pg,.exit),(PC,.tail 3),(PA,.tail 2),(PE,.tail 3),(PaC,.tail 2)]
def s291 : Node := (n0 [61,73,Pk,Pah,Pc,Pb,PaY] 102 10368962)
def p291 : Plan := .next 7 [(Paf,.exit),(PbZ,.tail 7),(Pg,.tail 5),(PC,.tail 3),(PA,.tail 3),(PE,.tail 2)]
def s292 : Node := (n0 [61,73,Pk,Px,Ps,Pc,Paf,Pg] 115 PbH)
def p292 : Plan := .tail 4
def s293 : Node := (n0 [61,73,Pk,Px,Ps,Pc,Pb,Paf] 110 12534272)
def p293 : Plan := .next 5 [(Pau,.tail 5),(Pg,.exit),(Pbd,.tail 3),(PC,.tail 3),(PA,.tail 3),(PE,.tail 2)]
def s294 : Node := (n0 [61,73,Pk,Px,Pah,Ps,Pc,Pg] 106 PbH)
def p294 : Plan := .tail 4
def s295 : Node := (n0 [61,73,Pk,Px,Pah,Ps,Pc,Pb] 101 PaO)
def p295 : Plan := .next 4 [(Pe,.exit),(Paq,.exit),(Pt,.exit),(PaY,.exit),(Paf,.exit),(PbZ,.tail 4),(Pau,.tail 4),(Pg,.exit),(Pbd,.tail 3),(PC,.tail 2),(PA,.tail 3),(PE,.tail 2)]
def s296 : Node := (n0 [73,Pk,Pah,PQ,PC,Ph,Pr] 135 PcH)
def p296 : Plan := .tail 5
def s297 : Node := (n0 [73,Pk,Pah,PQ,PC,Ph,Po] 132 Pcg)
def p297 : Plan := .next 5 [(PaH,.tail 5),(Pbc,.tail 5),(Pr,.exit),(PdZ,.tail 4),(Pbz,.tail 3),(Pu,.tail 2)]
def s298 : Node := (n0 [73,Pk,Pah,PQ,Pf,PC,Ph] Pk PcD)
def p298 : Plan := .next 2 [(Po,.exit),(PaH,.tail 2)]
def s299 : Node := (n0 [73,Pk,Pah,PQ,Pf,Pe,PC] 124 PdD)
def p299 : Plan := .next 6 [(Ph,.exit),(PE,.tail 6),(Po,.tail 3)]
def s300 : Node := (n0 [61,73,Pk,Pah,PQ,Pf,Ph] 108 PcD)
def p300 : Plan := .next 5 [(PE,.next 4 [(Po,.next 6 [(191147647,.tail 5),(PaH,.tail 6),(Pr,.tail 3)]),(PaC,.tail 4),(PaH,.tail 2)]),(47786911,.tail 4),(Po,.tail 5)]
def s301 : Node := (n0 [61,73,Pk,Pah,PQ,Pf,Pe] 105 PbM)
def p301 : Plan := .next 6 [(Paf,.tail 6),(PbZ,.tail 5),(PC,.exit),(Ph,.exit),(PE,.tail 4),(47786911,.tail 2),(Po,.tail 2)]
def s302 : Node := (n0 [73,Pk,Pah,Pc,PQ,Pf,Pt] 117 Pbn)
def p302 : Plan := .next 6 [(Paf,.tail 6),(PbZ,.tail 6),(PK,.tail 4),(PA,.tail 2)]
def s303 : Node := (n0 [61,73,Pk,Pah,Pc,PQ,Pf] 100 PbL)
def p303 : Plan := .next 3 [(Pe,.exit),(Pt,.exit),(Paf,.tail 3),(PbZ,.tail 3),(PC,.tail 2)]
def s304 : Node := (n0 [61,73,Pk,Px,Pah,Pc,PQ] 87 786272)
def p304 : Plan := .next 4 [(Pf,.exit),(Pe,.tail 4)]
def s305 : Node := (n0 [73,Pk,Px,Ps,Pc,PJ,Paf] 104 12534272)
def p305 : Plan := .next 6 [(Pau,.tail 6),(Pbd,.tail 4),(PA,.tail 4),(PE,.tail 4),(PB,.tail 2)]
def s306 : Node := (n0 [73,Pk,Px,Pah,Ps,Pc,PJ] 95 Pdn)
def p306 : Plan := .next 7 [(Paq,.tail 2),(PaY,.tail 7),(Paf,.exit),(PbZ,.tail 4),(Pau,.tail 3),(Pbd,.tail 2),(PA,.tail 2)]
def s307 : Node := (n0 [61,73,Pk,Px,Pah,Ps,Pc] 82 Pcb)
def p307 : Plan := .next 4 [(PJ,.exit),(Pb,.exit),(569983,.tail 4),(PQ,.exit),(Pf,.tail 3)]
def s308 : Node := (n0 [61,Pk,Px,Pah,Ps,PO,Pb] 95 PaO)
def p308 : Plan := .next 6 [(Pd,.next 6 [(Paq,.tail 6),(Pt,.tail 4),(PaY,.tail 4),(Paf,.tail 2)]),(Pf,.tail 6)]
def s309 : Node := (n0 [61,Pk,Px,Pah,Ps,PO] 76 149504)
def p309 : Plan := .next 3 [(PJ,.tail 3),(Pb,.exit),(PQ,.tail 2)]
def s310 : Node := (n0 [61,73,Pk,Px,Pah,Ps] 65 24572)
def p310 : Plan := .next 4 [(PaD,.tail 3),(Pc,.exit),(PO,.exit),(PJ,.tail 4),(Pb,.tail 4)]
def s311 : Node := (n0 [73,Pk,Px,Paz,Pah,Pap] 72 31232)
def p311 : Plan := .next 5 [(PcA,.tail 5),(Pc,.next 1 [(PO,.next 2 [(Pb,.next 7 [(Pd,.tail 7),(Paw,.tail 3),(Pf,.tail 3)]),(Paw,.tail 2)])]),(PO,.tail 2)]
def s312 : Node := (n0 [61,73,Pk,Px,Paz,Pah] 63 24482)
def p312 : Plan := .next 8 [(Ps,.exit),(Pav,.tail 8),(Pap,.exit),(Pbk,.tail 4),(PcA,.tail 3),(PaD,.tail 3),(Pc,.tail 2)]
def s313 : Node := (n0 [Pk,Pc,Pd,PE,Pae,PaQ,Pcu] 163 1610283008)
def p313 : Plan := .tail 7
def s314 : Node := (n0 [Pk,Pc,PQ,Pd,PE,Pae,PaQ] 152 210870272)
def p314 : Plan := .next 5 [(Pcu,.exit),(Pp,.tail 5),(Pa,.tail 5),(Pn,.tail 2),(PdF,.tail 2)]
def s315 : Node := (n0 [Pk,Pav,Pc,PQ,Pd,PE,Pae] 139 100278272)
def p315 : Plan := .next 2 [(PaQ,.exit),(Pcu,.tail 2)]
def s316 : Node := (n0 [Pk,Paa,Pav,Pc,PQ,Pd,PE] 126 Pch)
def p316 : Plan := .next 4 [(Pl,.tail 4),(Pae,.exit)]
def s317 : Node := (n0 [73,Pk,Paa,Pav,Pc,PQ,Pd] 107 Pdl)
def p317 : Plan := .next 7 [(PA,.tail 7),(PE,.exit),(Pl,.tail 5),(Pae,.tail 3),(PaQ,.tail 2)]
def s318 : Node := (n0 [73,Pk,Paa,Pav,Pc,Pb,PQ] 106 786272)
def p318 : Plan := .next 9 [(Pd,.exit),(PN,.tail 9),(PbF,.tail 2)]
def s319 : Node := (n0 [73,Pk,Paa,Ps,Pav,Pc,Pb] 101 PaO)
def p319 : Plan := .next 4 [(PQ,.exit),(Pd,.tail 4),(PN,.tail 3)]
def s320 : Node := (n0 [73,Pk,Paa,Ps,Pav,Pc] 82 Pcb)
def p320 : Plan := .next 2 [(PW,.next 4 [(PV,.next 8 [(Pe,.tail 7),(Paq,.tail 8),(PP,.tail 3)]),(PQ,.tail 4)]),(Pb,.exit),(PQ,.tail 2)]
def s321 : Node := (n0 [73,Pk,Paa,Ps,Pav] 65 25742)
def p321 : Plan := .next 8 [(PH,.tail 2),(Pc,.exit),(PO,.tail 8),(PW,.tail 5)]
def s322 : Node := (n0 [Pk,Px,Paa,Ps,Pap,Pc,PO,Pb] 120 PaO)
def p322 : Plan := .next 6 [(PQ,.tail 6),(Pd,.tail 6),(PN,.tail 4),(Pf,.tail 3)]
def s323 : Node := (n0 [Pk,Px,Paa,Ps,Pap,Pc,PO] 101 149504)
def p323 : Plan := .next 7 [(PW,.tail 7),(Pb,.exit),(PQ,.tail 3),(PN,.tail 2)]
def s324 : Node := (n0 [73,Pk,Px,Paa,Ps,Pap,Pc] 90 Pcb)
def p324 : Plan := .next 6 [(PO,.exit),(PW,.tail 6),(Pb,.tail 3)]
def s325 : Node := (n0 [73,Pk,Px,Ps,Pap,PH] 76 97928)
def p325 : Plan := .next 3 [(Pc,.next 3 [(Pf,.next 7 [(Paq,.tail 7),(Pau,.tail 3),(18238903,.tail 3),(PA,.tail 2),(PE,.tail 2)]),(Pe,.tail 3)]),(PO,.tail 3),(Pb,.tail 3)]
def s326 : Node := (n0 [73,Pk,Px,Paa,Ps,Pap] 73 31232)
def p326 : Plan := .next 6 [(PcA,.tail 6),(PH,.exit),(Pc,.exit),(PO,.tail 6),(PW,.tail 2)]
def s327 : Node := (n0 [61,73,Pk,Px,Paa,Ps] 64 24572)
def p327 : Plan := .next 6 [(Pav,.exit),(Pap,.exit),(49141,.composite),(Pbk,.next 8 [(PH,.tail 8),(Pc,.tail 7)]),(PcA,.tail 6),(PH,.tail 5),(PaD,.tail 3),(Pc,.tail 2)]
def s328 : Node := (n0 [73,Pk,Paz,Paa,Pav] 63 25742)
def p328 : Plan := .next 7 [(PaB,.tail 7),(PcA,.tail 3),(PH,.tail 3),(Pc,.tail 2)]
def s329 : Node := (n0 [73,Pk,Px,Paz,Paa,Pap] 71 31232)
def p329 : Plan := .tail 5
def s330 : Node := (n0 [61,Px,PG,Paz,Pbj] 62 18542)
def p330 : Plan := .tail 7
def s331 : Node := (n0 [61,73,Pk,Px,PG,Ps] 63 24572)
def p331 : Plan := .tail 6
def s332 : Node := (n0 Kai 123 Pai)
def p332 : Plan := .jump 51342474750 1 [Po,PB,Pae,PT,Pm,Pr,Pbl,PbY,Pz,Pa,6391207951,6417809407,12233924701,Pag] []
def s333 : Node := (n0 KT 131 Pai)
def p333 : Plan := .jump 21073586172 1 [Pai,Pm,PaM,661209433,1317099103,PF,Pp,Pa,5289675463,Pbe,10536793087] []
def s334 : Node := (n0 Kaj 124 Pai)
def p334 : Plan := .jump 16374529662 1 [Po,PB,PT,Pm,Pr,Pz,Pa,Pbe] []
def s335 : Node := (n0 Kq 154 Pai)
def p335 : Plan := .jump 137422045182 1 [Po,Pm,Pr,Pa,Pbe] []
def s336 : Node := (n0 Kap 109 Pai)
def p336 : Plan := .jump 1769773470 1 [Pai,Pm,661209433,1317099103] []
def s337 : Node := (n0 Kw 147 Pai)
def p337 : Plan := .jump 6417809406 1 [Po,Pae,Pm,Pr,PbY,Pa] []
def s338 : Node := (n0 Kad 124 Pai)
def p338 : Plan := .jump 1317099102 1 [Pai,Pae,Pm] []
def s339 : Node := (n0 Kas 102 Pai)
def p339 : Plan := .jump 761545470 1 [Pai,PaL,190386367,191154967,210852721,Pm,Pbl] []
def s340 : Node := (n0 Kaq 111 Pai)
def p340 : Plan := .jump 1604445942 1 [Pak,Pm,Pbl] []
def s341 : Node := (n0 Kam 112 Pai)
def p341 : Plan := .jump 442444632 1 [Pai,PaL,190386367,Pm] []
def s342 : Node := (n0 Kau 90 Pai)
def p342 : Plan := .jump Peb 1 [Pai,PaL,190386367] []
def s343 : Node := (n0 Kae 123 Pai)
def p343 : Plan := .jump 255852510 1 [Pai,Pae] []
def s344 : Node := (n0 [61,Px,Pv,Pw,Paa,Pcm] 78 48768)
def p344 : Plan := .jump 41159346 1 [PD,PW,PJ,PI,Pb,PV,Pi,Pd,PN,Pf,Pj,PcE,PP,Pt,PK,Pg,PC] [((n0 Kap 109 Pai),.exit),((n0 Kau 90 Pai),.exit),((n0 Kas 102 Pai),.exit),((n0 Kaq 111 Pai),.exit),((n0 Kai 123 Pai),.exit),((n0 Kaj 124 Pai),.exit),((n0 KT 131 Pai),.exit),((n0 Kam 112 Pai),.exit),((n0 Kad 124 Pai),.exit),((n0 Kae 123 Pai),.exit),((n0 Kq 154 Pai),.exit),((n0 Kw 147 Pai),.exit)]
def s345 : Node := (n1 [61,Pw,Pbk,PW,Pb,Pi] 103 Pbt)
def p345 : Plan := .next 2 [(Pj,.jump 20579710 1 [Pbo,Par,Pt,Pca,PK,Pg] [((n0 [Pw,Pbk,PW,Pj,Pbo,Pt] 122 PbI),.jump 28098166782 1 [PbA,Pdw,PL,Pm,PU,PbB,PX,Pa,4005755191,Pbu] []),((n0 [Pbk,PW,Pb,Pj,Par,PK] 129 PbI),.jump 224757573096 1 [PbB,Pa,Pdz,51342344191,167943740983] []),((n0 [Pbk,PW,Pj,Par,Pt,Pg] 133 PbI),.jump 16374560766 1 [PL,PU,PbB,PX,Pa] [])]),(Pbo,.tail 2),(Par,.tail 2)]
def s346 : Node := (n1 [61,Pv,Pw,Pbk,PW,Pb] 96 PaO)
def p346 : Plan := .next 3 [(PV,.jump 20579710 1 [Pbo,Par,PP,Pt,PK,Pg] [((n0 [Pv,Pw,Pbk,Pbo,PP,Pt] 118 PbI),.jump 64092083052 1 [PbA,Pak,Pdw,PL,Pm,PU,Pbl,PX,Pbf,Pa,4005755191,Pbu,Pdz,32046041527,PcZ] [])]),(Pac,.tail 3),(Pas,.jump 109758462 1 [PaF,Pt,PK,Pg,PC] []),(Pi,.exit),(Pd,.jump 31981566 1 [Par,PbN,Pt,PK,PbI,23983247] [])]
def s347 : Node := (n1 [61,Pv,Pw,Pbk,PW] 77 391712)
def p347 : Plan := .next 3 [(PJ,.jump 37604200 1 [PV,Pac,Pas,Pi,Pj,PaF,Par,5381561,PP,Pcw,9437171,Pca,18874343,PbI,21526243,21526247] []),(Pb,.exit),(PV,.jump 20579710 1 [Pac,Pas,Pi,Pj,PaF,Par,5381561,PP,Pcw,Pt,9437171,Pca,PK,18874343] [((n0 [Pw,Pbk,Pac,Pi,PP,Pt] 123 PbI),.jump 32046041526 1 [PbA,Pak,PL,Pm,PU,PX,Pbf,Pa,4005755191,Pbe,Pbu,Pdz] []),((n0 [61,Pbk,Pi,PaF,PP] 95 PbI),.jump 107124260862 1 [PbA,Pbp,Pak,Pbf,Pax,Pa,Pbe,Pdz] [])]),(Pac,.tail 3),(Pas,.jump 7995390 1 [Pi,Pj,PaF] []),(Pi,.tail 2)]
def s348 : Node := (n1 [Pv,Pw,Paa,Pbk,PJ,Pb] 104 PaO)
def p348 : Plan := .jump 20579710 1 [Pac,Pas,Pi,Pd,PN,Pj,Pbo,PaF,Par,5381561,Pcw,PbN,9437171,Pca,Pg,18874343] [((n0 [Paa,Pbk,PJ,Pi,PaF,Pg] 123 PbI),.jump 51342474750 1 [PB,Pae,PbA,Pbp,PT,PbY,Pz,Pa,6417809407,Pbe,12233924701,Pag,Pdz] []),((n1 [Pw,Paa,Pbk,PJ,Pd,Pj] 113 PbI),.next 2 [(PbI,.jump 12233924700 1 [PB,82318843,Pae,PT,Pm,PbY,Pz,Pp,Pa,6417809407] []),(37604351,.jump 4005755190 1 [PB,PbA,PT,Pm,Pz,Pp,Pa] []),(41159423,.jump 2046816222 1 [PB,Pae,PT,164637691,Pm,PbY] []),(PB,.jump 686205976 1 [Pae,PbA,PT,Pm,329275391,Pec] []),(Pae,.tail 2)]),((n0 [Pw,Pbk,PJ,PN,Pj,Pbo] 120 PbI),.jump 2046816222 1 [PB,PbA,PT,Pdw,Pm] []),((n0 [Pbk,PJ,PN,Pj,Par,Pg] 131 PbI),.jump 2046816222 1 [PB,PbA,PT] [])]
def s349 : Node := (n1 [Pv,Pw,Paa,Pbk,PJ] 85 Pdn)
def p349 : Plan := .next 3 [(Pb,.exit),(Pac,.jump PdH 1 [Pi,PN,Pj] []),(Pas,.jump PdH 1 [Pi,PN,Pj,PaF] []),(Pi,.tail 3)]
def s350 : Node := (n1 [61,Pv,Pw,Paa,Pbk,Pb] 91 PaO)
def p350 : Plan := .next 2 [(Pac,.jump 255852510 1 [Pi,Pd,PN,Pj,Pt,PK,Pg,PC,Pae,PbA] []),(Pas,.jump 511703622 1 [Pi,Pd,PN,Pj,PaF,Pt,PK,Pg,PC,Pae,PbA,Pbp,PL] []),(Pi,.jump 15990780 1 [Pd,PN,Pj,Pbo,Par,Pcw,PbN,Pt,Pca] []),(Pd,.tail 2)]
def s351 : Node := (n1 [61,Pv,Pw,Paa,Pbk] 72 53594)
def p351 : Plan := .next 3 [(Pbg,.jump 100278270 1 [PN,PcV,Pt,PK,PC] []),(PD,.jump PdH 1 [PJ,PI,Pb,Pac,Pas,Pd,PN,Pbo,PaF,Par,5381561,PbN,Pt,9437171,PK,Pg,17920823,18874343,PbI,21526243,21526247,PC,37604327,37604351,37748651,41159423,PdI] []),(Pdo,.jump 612228102 1 [PW,Pb,PV,Pi,Pd,PN,Pj,5996527,PP,Pg,23986111,Pae,PbA,191888863,191888887,Pak,Pm] [((n0 [PW,Pi,PbA,191888863,Pm] 130 Pbl),.jump 1642955014110 1 [Pa,Pbe,24561774463,51342344191,Pdp,PdR] [])]),(PW,.exit),(PJ,.exit),(Pb,.exit),(Pac,.tail 3),(Pas,.tail 2)]
def s352 : Node := (n0 Kz 145 Pdc)
def p352 : Plan := .jump 168590065662 1 Kv []
def s353 : Node := (n0 Kaa 130 Pdc)
def p353 : Plan := .jump 9720307710 1 Kv []
def s354 : Node := (n0 KL 140 Pdc)
def p354 : Plan := .tail 2
def s355 : Node := (n0 [61,Pk,Pv,Pw,Paa,PcK] 78 81024)
def p355 : Plan := .jump 658554942 1 [PH,Pc,PD,PW,PJ,PI,Pb,PV,Pi,Pd,PN,Pj,PbF,Pe,PP,Pt,PK,Pg,PC,PA,Ph,Py,PdI,PaC,PB,Pl,82967551,Pae,PT,165935101,191154967,Pak,Pao,PL,Pm,PcI,PbC,Ped,PU,PY,Pq,Pbl] [((n0 Kz 145 Pdc),.exit),((n0 Kaa 130 Pdc),.exit),((n0 KL 140 Pdc),.exit)]
def s356 : Node := (n1 [Pw,PH,Pd,Pj,Pr,Pu,Pz,Pa,Pn] 234 PbV)
def p356 : Plan := .next 1 [(Pda,.jump 160511517711366 1 [PcB,8796067856383,12575638873087,35184094183423] []),(Pck,.jump 7495122624510 1 [PbP,Pbs] []),(25769730047,.jump PdS 1 [Pbb,103078920187,PaZ,206157840373,1649262722983] []),(Pbb,.jump 824633720830 1 [42479885471,51539200463,51539607551,206158430111] [])]
def s357 : Node := (n0 [Pk,Pw,PH,Pd,Pr,Pu,Pz,Pa,Paj] 218 3220827648)
def p357 : Plan := .jump 9953595097086 1 [PaZ,Pee,Pby,PbP,Pdq,Pbs,PcB,8796067856383] []
def s358 : Node := (n1 [PH,Pd,Pj,Pr,Pu,Pz,Pa,Pad] 222 9720307712)
def p358 : Plan := .tail 2
def s359 : Node := (n1 [Pk,Pw,PH,Pd,Pj,Pr,Pu,Pz,Pa] 209 Pay)
def p359 : Plan := .next 2 [(Pde,.jump 160511517711366 1 [PbP,Pbs,PcB,8796067856383,35184094183423] []),(3196050503,.tail 2),(Paj,.exit),(Pn,.exit),(Pcx,.tail 2),(PdJ,.jump PdS 1 [Pem,Pbb,Pef,PaZ,Peg] []),(Pbw,.jump 232392718092 1 [Pad,Pen,Pbb,PbQ,PaZ] []),(Pad,.exit),(Pcy,.tail 2),(Pda,.tail 2),(Pck,.tail 2),(25769730047,.tail 2),(Pbb,.tail 2)]
def s360 : Node := (n1 [Pw,PH,Pj,Pr,Pu,Pz,Pp,Pn] 214 PbV)
def p360 : Plan := .next 1 [(Pda,.jump 70368542818302 1 [PcB,12575638873087,35184094183423] []),(Pbb,.jump 824633720830 1 [42479885471,51539200463,51539607551] [])]
def s361 : Node := (n1 [Pk,Pw,PH,Pj,Pr,Pu,Pz,Pp] 189 Pbv)
def p361 : Plan := .next 2 [(Paj,.jump 9953595097086 1 [PaZ,Pee,Pdq,Pbs,PcB] []),(Pn,.exit),(Pcx,.tail 2),(Pad,.tail 2),(Pcy,.tail 2),(Pda,.tail 2),(Pck,.tail 2)]
def s362 : Node := (n1 [Pk,Pw,PH,Pd,Pj,Pr,Pu,Pz] 178 PbX)
def p362 : Plan := .next 3 [(Pp,.exit),(Pa,.exit),(Paj,.jump 155524923390 1 Kn []),(Pn,.tail 3),(Pbw,.tail 2),(Pad,.tail 2)]
def s363 : Node := (n1 [Pk,Pd,Pj,Pr,Pu,PR,Pz] 179 PbX)
def p363 : Plan := .next 4 [(Pn,.tail 4),(Pcx,.tail 2),(PdJ,.jump 6545511430902 1 [Pat,Pem,Pef,Peg,Pbs] []),(Pbw,.jump 34905182830590 1 [Pat,Pen,Pbs,7436566974943,PdB] []),(Pcy,.tail 2),(Pda,.tail 2),(Pck,.tail 2),(Pat,.tail 2)]
def s364 : Node := (n1 [Pk,Pd,Pj,PB,Pr,Pu,PR,Pa] 205 Pay)
def p364 : Plan := .next 3 [(Pn,.tail 3),(Pcx,.tail 2),(PdJ,.jump 35184094183422 1 [Pat,Pem,Pef,Peg,6545511430903] []),(Pbw,.jump 35184094183422 1 [Pat,Pen,7436566974943,PdB,34905182830591] []),(Pcy,.tail 2),(Pck,.tail 2),(Pat,.tail 2)]
def s365 : Node := (n1 [Pk,Pd,Pj,PB,Pr,Pu,PR] 174 PdK)
def p365 : Plan := .next 3 [(Pz,.exit),(Pp,.tail 3),(Pa,.exit),(Paj,.jump 7436566974942 1 [Pn,Pat,Pcj,Pcn,Pby] []),(Pn,.tail 3)]
def s366 : Node := (n1 [Pw,PH,Pj,PB,Pr,Pu,Pp,Pa,Pn] 240 PbV)
def p366 : Plan := .tail 3
def s367 : Node := (n1 [Pk,Pw,PH,Pj,PB,Pr,Pu,Pp,Pa] 215 Pay)
def p367 : Plan := .next 2 [(Pde,.tail 2),(Paj,.jump 13192510041726 1 [Pcj,Pcn,PbQ,PaZ,Pee,Pdq,PcB,9953595097087] []),(Pn,.exit),(Pcx,.tail 2),(Pad,.tail 2),(Pcy,.tail 2),(Pck,.tail 2),(24561794687,.tail 2),(Pbb,.tail 2)]
def s368 : Node := (n1 [Pk,Pw,PH,Pj,PB,Pr,Pu,Pp] 184 Pbv)
def p368 : Plan := .next 2 [(Pa,.exit),(Paj,.jump 155524923390 1 Kn []),(Pn,.tail 2),(Pad,.tail 2)]
def s369 : Node := (n1 [Pk,Pw,PH,Pd,Pj,PB,Pr,Pu] 173 PcO)
def p369 : Plan := .next 4 [(PR,.exit),(Pz,.exit),(Pp,.exit),(Pa,.tail 4),(Paj,.tail 2),(Pn,.tail 2)]
def s370 : Node := (n1 [Pj,Ph,Pr,PR,Pz,Pp,Pa,Pn] 241 PbV)
def p370 : Plan := .tail 4
def s371 : Node := (n1 [Pk,Pj,Ph,Pr,PR,Pz,Pp,Pa] 216 Pay)
def p371 : Plan := .next 3 [(Pn,.exit),(Pcx,.tail 2),(PaE,.tail 3),(Pcy,.tail 2),(Pda,.tail 2),(Pck,.tail 2),(Pat,.tail 2)]
def s372 : Node := (n1 [Pk,Pj,Ph,Pr,PR,Pz,Pp] 185 Pbv)
def p372 : Plan := .next 3 [(Pa,.exit),(Paj,.jump 4191879624702 1 Ka []),(Pn,.tail 3),(PaE,.tail 2)]
def s373 : Node := (n1 [Pk,Pd,Pj,Ph,Pr,PR,Pz] 174 PbX)
def p373 : Plan := .next 2 [(Pp,.exit),(Pa,.next 4 [(Pde,.tail 2),(3196050503,.tail 2),(Paj,.jump Peh 1 Ka []),(Pn,.tail 4),(Pbw,.tail 3),(PaE,.tail 2)]),(Paj,.jump Peh 1 Ka []),(Pn,.tail 2),(Pbw,.tail 2)]
def s374 : Node := (n1 [Pk,Pd,Pj,Ph,PB,Pr,PR] 169 PdK)
def p374 : Plan := .next 6 [(Pz,.exit),(Pp,.tail 6),(Pa,.tail 3),(Paj,.tail 2)]
def s375 : Node := (n1 [Pk,Pw,PH,Pj,Ph,Pr,Pz,Pp] 184 Pbv)
def p375 : Plan := .next 4 [(Pa,.tail 4),(Paj,.jump 103066484700 1 [Pn,PaE,Pad,Pbb,Pcj] []),(Pn,.tail 2),(PaE,.tail 2)]
def s376 : Node := (n1 [Pk,Pw,PH,Pd,Pj,Ph,Pr,Pz] 173 PbX)
def p376 : Plan := .next 3 [(Pp,.exit),(Pa,.tail 3),(Paj,.tail 2),(Pn,.tail 2)]
def s377 : Node := (n0 [Pk,Pw,PH,Pd,Pj,PB,Pr,Pdx] 171 805300008)
def p377 : Plan := .jump 7436566974942 1 [PR,Pz,Pp,Pa,Pn,Pad,Pat,Pbb,PbQ,PaZ,Pee,Pby,PbP,Pdq,824627207167,PdT,Pbs] []
def s378 : Node := (n1 [Pw,PH,Pd,Ph,PB,Pr,PY] 169 Pea)
def p378 : Plan := .tail 5
def s379 : Node := (n1 [Pk,Pw,PH,Pj,Ph,PB,Pr,Pp] 179 Pbv)
def p379 : Plan := .tail 4
def s380 : Node := (n1 [Pk,Pw,PH,Pd,Pj,Ph,PB,Pr] 168 PcH)
def p380 : Plan := .next 3 [(PY,.exit),(596962991,.jump PdS 1 [Pz,Pp,Pa,PbP,611290102783] []),(Pcr,.jump 7495122624510 1 [Pu,PR,Pz,Pp,Pa,Pat,Pbb,PaZ,PbP,818191268863,PdT,Pbs] []),(Pdx,.exit),(Pu,.exit),(PR,.exit),(Pz,.exit),(Pp,.exit),(Pa,.tail 3)]
def s381 : Node := (n1 [PH,Pd,Pj,Ph,Po,Pm,Pz,Pa,Pn] 241 PbV)
def p381 : Plan := .tail 5
def s382 : Node := (n1 [Pk,PH,Pd,Pj,Ph,Po,Pm,Pz,Pa] 216 Pay)
def p382 : Plan := .next 3 [(Pn,.exit),(PdJ,.jump 6545511430902 1 [Pem,Pef,PaZ,Peg,Pbs] []),(Pbw,.jump 4191879624702 1 [Pen,PaZ,Pdq,PcC,3596630311423] []),(PaE,.tail 3)]
def s383 : Node := (n1 [Pk,PH,Pj,Ph,Po,Pm,Pz,Pp] 196 Pbv)
def p383 : Plan := .next 4 [(Pn,.tail 4),(PaE,.tail 3)]
def s384 : Node := (n1 [Pk,PH,Pd,Pj,Ph,Po,Pm,Pz] 185 PbX)
def p384 : Plan := .next 2 [(Pp,.exit),(Pa,.exit),(Paj,.jump Peh 1 Km []),(Pn,.tail 2),(Pbw,.tail 2),(PaE,.tail 2)]
def s385 : Node := (n1 [Pk,PH,Pj,Ph,Po,PB,Pm,Pp] 191 Pbv)
def p385 : Plan := .next 4 [(Pa,.tail 4),(Paj,.jump 407526735870 1 Km []),(Pn,.tail 2)]
def s386 : Node := (n1 [Pk,PH,Pd,Pj,Po,PB,Pm,Pu] 185 PcO)
def p386 : Plan := .tail 4
def s387 : Node := (n1 [Pk,PH,Pd,Pj,Ph,Po,PB,Pm] 180 306151424)
def p387 : Plan := .next 3 [(Pu,.exit),(Pz,.exit),(Pp,.exit),(Pa,.tail 3),(Paj,.tail 2),(Pn,.tail 2),(Pbw,.tail 2)]
def s388 : Node := (n1 [Pd,Po,PY,Pu,PR,Pz,Pa] 208 Pay)
def p388 : Plan := .tail 5
def s389 : Node := (n1 [Pd,Po,PY,Pu,PR,Pz] 177 PbX)
def p389 : Plan := .next 5 [(Pp,.tail 5),(Pa,.exit),(Pbw,.tail 2)]
def s390 : Node := (n1 [Pd,Po,PB,PY,Pu,PR] 172 PdK)
def p390 : Plan := .next 6 [(Pz,.exit),(Pp,.tail 6),(Pa,.tail 4)]
def s391 : Node := (n1 [Pw,PH,Pd,Po,PY,Pu,Pz] 176 PbX)
def p391 : Plan := .next 5 [(Pp,.tail 5),(Pa,.tail 3)]
def s392 : Node := (n1 [Pw,PH,Pd,Po,PB,PY,Pu] 171 PcO)
def p392 : Plan := .next 3 [(PR,.exit),(Pz,.exit),(Pp,.tail 3),(Pa,.tail 2)]
def s393 : Node := (n1 [Pw,PH,Pd,Ph,Po,PB,PY] 166 Pea)
def p393 : Plan := .next 6 [(Pdx,.jump 17043546270 1 [PR,Pz,Pp,Pa,Pat] []),(Pu,.exit),(PR,.tail 6),(Pz,.tail 4),(Pp,.tail 2)]
def s394 : Node := (n1 [Pk,Pd,Pj,Po,PB,Pu,PR] 171 PdK)
def p394 : Plan := .next 5 [(Pz,.tail 5),(Pp,.tail 3),(Pa,.tail 2)]
def s395 : Node := (n1 [Pk,Pw,PH,Pd,Pj,Po,PB,Pu] 170 PcO)
def p395 : Plan := .next 5 [(PR,.exit),(Pz,.tail 5),(Pp,.tail 3),(Pa,.tail 2)]
def s396 : Node := (n1 [Pk,Pd,Pj,Ph,Po,PB,PR] 166 PdK)
def p396 : Plan := .tail 5
def s397 : Node := (n0 [Pk,Pw,PH,Pd,Pj,Ph,Po,Pec] 166 383778042)
def p397 : Plan := .jump 29277822750 1 [Pu,PR,Pp,Pa,Pn,PaE,Pad,Pat] []
def s398 : Node := (n1 [Pk,Pw,PH,Pd,Pj,Ph,Po,PB] 165 63963008)
def p398 : Plan := .next 4 [(Pm,.exit),(Pec,.exit),(Pr,.exit),(PY,.exit),(596962991,.jump 611290102782 1 [Pu,Pz,Pp,Pa,PbP] []),(Pcr,.jump 14638911366 1 [Pu,PR,Pz,Pp,Pa] []),(Pdx,.jump 9720307710 1 [PR,Pz,Pp,Pa,Pn] []),(Pu,.exit),(PR,.exit),(Pz,.tail 4),(Pp,.tail 3),(Pa,.tail 2)]
def s399 : Node := (n1 [Pk,Pw,PH,PJ,Pd,Pj,Ph,Po] 158 Pcg)
def p399 : Plan := .next 3 [(PB,.exit),(Pei,.jump 2147477502 1 [Pm,Pr,PY,805300003,PR] []),(Pm,.tail 3),(Pr,.tail 2)]
def s400 : Node := (n1 [Pw,Pf,Pj,Py,Pu,Pz,Pp,Pa,Pn] 246 PbV)
def p400 : Plan := .next 1 [(206158430111,.jump 35184094183422 1 [Pan,PbO,PdT,Pbs] []),(Pan,.jump 4191879624702 1 [824633720831,940497174527,PdT,3143909718527,3272765078783,3298525444607,3298534881791] [])]
def s401 : Node := (n1 [Pk,Pw,Pf,Pj,Py,Pu,Pz,Pp,Pa] 221 Pay)
def p401 : Plan := .next 2 [(Pn,.exit),(Pad,.tail 2)]
def s402 : Node := (n1 [Pk,Pw,Pf,Pj,Py,Pu,Pz,Pp] 190 Pbv)
def p402 : Plan := .next 2 [(Pa,.exit),(PbJ,.jump 1222580182722 1 [Pn,Pad,PbQ,Pan,PbO] []),(Paj,.jump 203763363870 1 [Pn,Pad,Pcj,Pcn,PbQ] []),(Pn,.tail 2),(Pad,.tail 2)]
def s403 : Node := (n1 [Pk,Pw,Pd,Pf,Pj,Py,Pu,Pz,Pa] 210 Pay)
def p403 : Plan := .tail 3
def s404 : Node := (n1 [Pk,Pw,Pd,Pf,Pj,Py,Pu,Pz] 179 PbX)
def p404 : Plan := .next 2 [(Pp,.exit),(Pa,.exit),(PbJ,.tail 2),(Paj,.tail 2),(Pn,.tail 2),(Pbw,.tail 2)]
def s405 : Node := (n1 [Pk,Pw,Pf,Pj,Py,PB,Pu,Pp] 185 Pbv)
def p405 : Plan := .tail 4
def s406 : Node := (n1 [Pk,Pw,Pd,Pf,Pj,Py,PB,Pu] 174 PcO)
def p406 : Plan := .next 3 [(1327496447,.jump 84959772606 1 Kr []),(Pz,.exit),(Pp,.exit),(Pa,.tail 3),(PbJ,.tail 2),(Paj,.tail 2)]
def s407 : Node := (n1 [Pw,Pd,Pf,Ph,Py,PB,PY,Pa] 201 Pay)
def p407 : Plan := .tail 4
def s408 : Node := (n1 [Pw,Pd,Pf,Ph,Py,PB,PY] 170 Pea)
def p408 : Plan := .next 4 [(Pz,.tail 4),(Pp,.tail 3),(Pa,.exit),(PbJ,.tail 2)]
def s409 : Node := (n1 [Pk,Pw,Pd,Pf,Pj,Ph,Py,Pz] 174 PbX)
def p409 : Plan := .next 4 [(Pp,.tail 4),(Pa,.tail 3),(PbJ,.tail 2),(Paj,.tail 2)]
def s410 : Node := (n1 [Pk,Pw,Pd,Pf,Pj,Ph,Py,PB] 169 63963008)
def p410 : Plan := .next 4 [(PY,.exit),(Pcr,.jump 313498161246 1 [Pu,Pz,Pp,Pa,Pan] []),(Pdx,.jump 155524923390 1 Kr []),(Pu,.exit),(1327496447,.jump 203763363870 1 [Pz,Pp,Pa,Pn,PaE,Pad,84959772607,PbQ] []),(Pz,.exit),(Pp,.tail 4),(Pa,.tail 3)]
def s411 : Node := (n1 [Pk,Pw,PJ,Pd,Pf,Pj,Ph,Py] 162 50138624)
def p411 : Plan := .next 4 [(Po,.tail 4),(PB,.exit),(Pei,.jump PdL 1 [Pm,PY,805300003,Pp,Pa] []),(Pm,.tail 2)]
def s412 : Node := (n1 [Pk,Pw,PH,Pd,Pf,Pj,Ph,PB] 160 63963008)
def p412 : Plan := .next 7 [(PT,.tail 7),(Pei,.jump 2147477502 1 [Pm,PY,805300003,PR,Pz] []),(Pm,.tail 3),(Pec,.tail 2)]
def s413 : Node := (n1 [Pk,Pw,PH,PJ,Pd,Pf,Pj,Ph] 153 PcD)
def p413 : Plan := .next 1 [(Pci,.jump PdS 1 [Po,PB,PT,Pm,Pr,Pu,PR,Pz,Pp,Pa,Pat,Pag,Pbb,PaZ,Pan,PbP,PbO] []),(Py,.exit),(Po,.exit),(PB,.exit)]
def s414 : Node := (n1 [Pk,Pj,Pe,Py,PT,Pm,Pr,Pp,Pa] 232 Pay)
def p414 : Plan := .next 3 [(29390536607,.jump 34905182830590 1 [PbD,Pdr,13040855287807,PdB,33273044277247] []),(42479885471,.jump 34905182830590 1 [PbD,Pdr,PcC,13040855287807,33273044277247] []),(51136954367,.tail 2),(51539607551,.jump 28773042426366 1 [PbD,Pdr,PcC,13040855287807,26182120635907] []),(77012924927,.tail 2),(PbD,.tail 3)]
def s415 : Node := (n1 [Pk,Pj,Pe,Py,PT,Pm,Pr,Pp] 201 Pbv)
def p415 : Plan := .next 3 [(Pa,.exit),(PbJ,.jump 33273044277246 1 [Pag,PbD,1222580182723,PcC,PdB] []),(Pde,.tail 2),(Paj,.tail 2),(PdM,.tail 2),(Pn,.tail 3),(Pcx,.tail 2)]
def s416 : Node := (n1 [Pd,Pj,Pe,Py,PT,Pm,Pr,Pa,Pn] 246 PbV)
def p416 : Plan := .tail 5
def s417 : Node := (n1 [Pk,Pd,Pj,Pe,Py,PT,Pm,Pr,Pa] 221 Pay)
def p417 : Plan := .next 2 [(PbJ,.jump PdU 1 [Pag,PbD,Pby,1222580182723,PcC] []),(Pde,.tail 2),(3196050503,.tail 2),(Paj,.jump Peh 1 [Pag,Pcj,Pcn,PbD,Pdr] []),(PdM,.tail 2),(Pn,.exit),(Pcx,.tail 2),(PdJ,.tail 2),(Pbw,.tail 2),(Pcy,.tail 2),(Pck,.tail 2),(Pag,.tail 2)]
def s418 : Node := (n1 [Pk,Pd,Pj,Pe,Py,PT,Pm,Pr] 190 PcH)
def p418 : Plan := .next 2 [(PcR,.jump PdU 1 [Pn,Pag,Pdr,Pby,PcC] []),(Pp,.exit),(Pa,.exit),(PbJ,.jump 1244199383070 1 [Pn,Pag,PbD,Pby,1222580182723] []),(Paj,.tail 2),(PdM,.tail 2),(Pn,.tail 2)]
def s419 : Node := (n1 [Pd,Pe,Py,Po,PT,Pm,PY] 188 Pea)
def p419 : Plan := .next 4 [(PcR,.jump PdU 1 [Pp,Pa,Pag,17043546271,4363147845631] []),(Pp,.tail 4),(Pa,.tail 3)]
def s420 : Node := (n1 [Pk,Pd,Pj,Pe,Py,Po,PT,Pm] 187 306151424)
def p420 : Plan := .next 4 [(Pr,.exit),(PY,.exit),(Pcr,.jump PdU 1 [Pp,Pa,Pag,PbD,818191268863] []),(PcR,.tail 4),(Pp,.tail 3),(Pa,.tail 2)]
def s421 : Node := (n1 [Pk,Pw,Pd,Pj,Pe,Py,PT,Pr] 175 PcH)
def p421 : Plan := .next 4 [(PY,.tail 4),(Pcr,.tail 3),(PcR,.tail 3),(Pp,.tail 3),(Pa,.tail 2)]
def s422 : Node := (n1 [Pk,Pw,Pd,Pj,Pe,Py,Po,PT] 172 127926014)
def p422 : Plan := .next 4 [(Pm,.exit),(Pr,.exit),(PY,.tail 4),(Pcr,.tail 2),(PcR,.tail 2),(Pp,.tail 2)]
def s423 : Node := (n1 [Pk,Pw,Pd,Pj,Pe,Py,Po,PB] 171 63963008)
def p423 : Plan := .next 6 [(PT,.exit),(Pm,.tail 6),(Pec,.jump 9720307710 1 [Pr,PY,Pp,Pa,Pn] []),(Pr,.tail 2)]
def s424 : Node := (n1 [Pk,Pw,PJ,Pd,Pj,Pe,Py,Po] 164 Pcg)
def p424 : Plan := .next 2 [(PB,.exit),(Pm,.tail 2)]
def s425 : Node := (n1 [Pk,Pw,PJ,Pd,Pf,Pj,Pe,Py] 159 50138624)
def p425 : Plan := .next 4 [(Po,.exit),(PB,.tail 4)]
def s426 : Node := (n1 [Pk,Pw,PH,PJ,Pd,Pf,Pj,Pe] 150 PbM)
def p426 : Plan := .next 6 [(Ph,.exit),(Pci,.jump 29277822750 1 [Py,Po,PB,PT,Pm,Pr,PR,Pz,Pp,Pa,Pat,Pag] []),(Py,.exit),(Po,.tail 6),(PB,.tail 2)]
def s427 : Node := (n1 [Pk,Pw,PH,Pc,PJ,Pd,Pf,Pj] 145 2096894)
def p427 : Plan := .next 1 [(Par,.jump 2046816222 1 [Py,Po,PB,Pl,PT,Pr,PY,Pq] []),(Pe,.exit),(PbN,.jump 127926012 1 Kaf []),(Pca,.jump 127926012 1 Kaf [])]
def s428 : Node := (n1 [Pk,Pw,PH,Pc,PJ,Pi,Pd,Pf] 144 PbL)
def p428 : Plan := .next 3 [(Pj,.exit),(Par,.tail 3),(Pe,.tail 2)]
def s429 : Node := (n0 Kx 143 PB)
def p429 : Plan := .jump 1099376361462 5 [PB,PT,Pm,PaM,601662847,Pu,PF,PdN,Pz,Pp,Pa,Pcv,Pn,PaE,Pbe,9626605567,Pad,Pcl,Pag,31737715231,53984778751,Pdp,PbQ,226557735583,251918114653,253901721847,272696870911,Pby,PbP,453117753343,616102756351,906238099033] [((n0 [Pk,Pd,PT,Pm,601662847,Pu,PF,Pdp] 218 PdR),.tail 5),((n0 [Pk,Ph,PT,Pm,601662847,PF,Pp,Pa,Pdp] 255 PdR),.tail 4)]
def s430 : Node := (n0 KF 134 PB)
def p430 : Plan := .jump 253901775870 1 [PB,Pl,PT,Pm,PY,Pq,PF,PdN,Pz,Pp,Pa,3967215247,Pn,PaX,Pad,Pcl,15868860991,Pag,17043546271,PdA,53984778751,PaI,113278896487,PbQ] []
def s431 : Node := (n0 [Pk,Px,Pw,Pc,PJ,Pi,Pd,PaU] 133 1175124)
def p431 : Plan := .jump PdH 1 [Pj,Pe,PcF,PA,Ph] [((n0 [Px,Pw,PJ,Pd,PaU,Pj,PA] 135 PB),.jump 53984778750 1 [Pm,PF,Pp,Pa,3967215247,Pcl,15868860991,PdA] []),((n0 KF 134 PB),.exit),((n0 Kx 143 PB),.exit)]
def s432 : Node := (n1 [Pk,Px,Pw,PH,Pc,PJ,Pi,Pd] 131 Pdl)
def p432 : Plan := .next 3 [(PaU,.exit),(Pf,.exit),(Pj,.tail 3),(Par,.tail 2),(Pe,.tail 2)]
def s433 : Node := (n1 [Pk,Px,Pw,PH,Pc,PJ,Pb,Pi] 130 Pbt)
def p433 : Plan := .next 4 [(Pd,.exit),(PaU,.jump PdH 1 [Pf,Pj,Pe,PcF,Pg,PA,Ph,Po] []),(Pf,.tail 4),(Pj,.tail 3)]
def s434 : Node := (n0 Kl 198 Pag)
def p434 : Plan := .tail 4
def s435 : Node := (n0 Kg 217 Pag)
def p435 : Plan := .tail 5
def s436 : Node := (n0 Kh 224 Pag)
def p436 : Plan := .tail 4
def s437 : Node := (n0 [Pk,Px,Pv,PH,Pc,PJ,Pb,Pas] 128 896928)
def p437 : Plan := .jump 16374529662 1 [Pi,Pd,Pf,Pj,PaF,Pe,Pg,PA,Ph,Py,Po,PB,Pl,Pbp,PT,PaM,Pr,PY,Pq,Pu,PF,Pz,PaT,Pp,Pa,Pcv,Pn,Pdf,PaE,PaX,Pbe,Pcl] [((n0 Kg 217 Pag),.exit),((n0 Kl 198 Pag),.exit),((n0 Kh 224 Pag),.exit)]
def s438 : Node := (n0 [Pk,Pv,Pw,PH,Pc,PJ,Pb,PbR] 133 648192)
def p438 : Plan := .jump 24224194050 1 [Pi,Pd,Pj,2592763,Pe,Pg,20742103,PA,Ph,Py,PB,Pl,PT,Pm,PY,Pq,Pbl,Pu,PR,Pz,PaT,Pp,Pa,Pcv,Pn,PaE,PaX,Pbe,Pad,Pat,Pag,17043546271] []
def s439 : Node := (n0 [Px,Pv,Pw,PH,Pc,PJ,Pb,Pba] 134 780288)
def p439 : Plan := .jump 612228102 1 [Pi,Pd,Pf,Pj,Pe,Pg,Ph,Py,Po,PB,Pl,PT,PbT,Pm,PaM,Pr,Pq] []
def s440 : Node := (n1 [Pk,Px,Pv,Pw,PH,Pc,PJ,Pb] 123 PaO)
def p440 : Plan := .next 3 [(PbR,.exit),(Pba,.exit),(Pac,.jump Pdy 1 [Pi,Pd,Pf,Pj,Pe,Pg,PA,Ph,Py,Po,PB,Pl,PT,Pm,PaM,Pr,PY] []),(Pas,.exit),(Pi,.exit),(Pd,.next 3 [(PaU,.jump 55312350 1 [Pf,Pe,PcF,PA,Ph] []),(Pf,.tail 3)]),(PaU,.tail 3),(Pf,.tail 2)]
def s441 : Node := (n1 [Pk,Px,Pv,Pw,PH,Pc,PJ] 104 Pdn)
def p441 : Plan := .next 4 [(Pb,.exit),(PbR,.tail 4),(Pba,.tail 4),(Pac,.tail 4),(Pas,.jump Pcs 1 [Pi,Pf,Pj,PaF,Pe] []),(Pi,.tail 4)]
def s442 : Node := (n0 KU Pk PF)
def p442 : Plan := .tail 5
def s443 : Node := (n0 KV 132 PF)
def p443 : Plan := .tail 4
def s444 : Node := (n0 Ko 155 PF)
def p444 : Plan := .tail 4
def s445 : Node := (n0 KR 137 PF)
def p445 : Plan := .tail 4
def s446 : Node := (n0 Kp 160 PF)
def p446 : Plan := .tail 3
def s447 : Node := (n0 KA 144 PF)
def p447 : Plan := .tail 3
def s448 : Node := (n0 KM 142 PF)
def p448 : Plan := .tail 3
def s449 : Node := (n0 [61,Pk,Px,PH,Pc,PD,Pb,Pas] 120 896928)
def p449 : Plan := .jump 1769996286 1 [PaF,Pe,Pt,PK,Pg,PC,PA,Ph,Py,PaC,Pl,PaL,Pbp,Pao,PL,PcI,PbC,PU,Pq,PbU,PX,Pu,Pbm,Pce] [((n0 KA 144 PF),.exit),((n0 KV 132 PF),.exit),((n0 KU Pk PF),.exit),((n0 Kp 160 PF),.exit),((n0 Ko 155 PF),.exit),((n0 KM 142 PF),.exit),((n0 KR 137 PF),.exit)]
def s450 : Node := (n1 [Pk,Px,Pw,PH,PD,Pd,PK,Ph] 142 PcD)
def p450 : Plan := .next 3 [(Pci,.jump 14638911366 1 [Py,Pm,Pu,Pce,PF,PR,Pp,Pa] []),(Py,.tail 3)]
def s451 : Node := (n1 [Pk,Px,Pw,PH,PD,Pd,Pe,PK] 139 15990782)
def p451 : Plan := .next 2 [(Ph,.exit),(Pci,.tail 2),(Py,.tail 2)]
def s452 : Node := (n1 [Pk,Px,Pw,PH,PD,Pd,Pe,Pt] 138 Pbn)
def p452 : Plan := .next 3 [(11828237,.jump Pdg 1 [Ph,Py,189251791,PL,PU,PX,Pu,Pp] []),(PK,.exit),(Ph,.tail 3),(Pci,.tail 2),(Py,.tail 2)]
def s453 : Node := (n1 [61,Pk,Px,Pw,PH,PD,Pd,Pe] 121 PbM)
def p453 : Plan := .next 3 [(PbN,.jump Peb 1 [PC,Ph,Py,PaC,PaL] []),(Pt,.exit),(11828237,.jump 507707382 1 [PC,Ph,Py,PaC,189251791] []),(PC,.tail 3),(Ph,.tail 2)]
def s454 : Node := (n1 [61,Pk,Px,Pw,PH,Pc,PD,Pd] 116 Pdl)
def p454 : Plan := .next 4 [(Par,.jump 511703622 2 [Pt,PK,PC,PA,Py,PaC,Pl,PaL,Pao,PL,PcI,PbC] [((n0 [Pk,Px,PD,Pd,Par,PK,Py,Pl] 159 Ped),.tail 2)]),(Pe,.exit),(PbN,.jump 63463422 1 [Pt,PK,PC,PA,Py] []),(Pt,.tail 4)]
def s455 : Node := (n0 Ks 150 Pr)
def p455 : Plan := .tail 6
def s456 : Node := (n0 KN 140 Pr)
def p456 : Plan := .tail 5
def s457 : Node := (n0 Kt 155 Pr)
def p457 : Plan := .tail 4
def s458 : Node := (n0 Ku 155 Pr)
def p458 : Plan := .tail 5
def s459 : Node := (n0 KO 135 Pr)
def p459 : Plan := .tail 3
def s460 : Node := (n0 [61,Pk,Px,Pw,Pc,PD,Pb,PaU] 117 1175124)
def p460 : Plan := .jump 442498806 3 [Pf,Pe,PcF,Pt,PK,Pg,PC,PA,Ph,Po,PaC,Pl,PaL,PbK,Pao,PL,Pm] [((n0 Kt 155 Pr),.exit),((n0 KN 140 Pr),.exit),((n0 Ks 150 Pr),.exit),((n0 KO 135 Pr),.exit),((n0 Ku 155 Pr),.exit),((n0 [61,Pk,PD,Pb,PaU,Pf,Pl,Pm] 154 Pr),.tail 3)]
def s461 : Node := (n0 Ke 232 Pbu)
def p461 : Plan := .tail 3
def s462 : Node := (n0 [61,Px,Pw,PH,Pc,PD,Pb,Pba] 126 780288)
def p462 : Plan := .jump 16374560766 2 [Pt,PK,Pg,PC,Py,Pl,PaL,PbT,Pao,PL,Pm,PbC,PU,Pq,658562227,PbU,PX,Pbm,Pce,PF,PR,Pdh,Pax,Pa,3046240447,Pdi,PcS,8187265783,10536995647,13496195953,Pat,Peo] [((n0 [Px,Pw,PD,Pb,Py,PbT,Pq,PX] 179 Pbu),.tail 2),((n0 Ke 232 Pbu),.exit)]
def s463 : Node := (n1 [61,Pk,Pw,PH,Pc,PD,Pb,Pf] 128 PbL)
def p463 : Plan := .next 4 [(Pbo,.jump 63463422 1 [Pe,Pt,PK,PC,PA,Ph,Py,Po] []),(Par,.jump 55312350 1 [Pe,Pt,PK,Pg,PC,PA,Ph,Py] []),(Pe,.tail 4)]
def s464 : Node := (n1 [61,Pk,Px,Pw,PH,Pc,PD,Pb] 115 PaO)
def p464 : Plan := .next 2 [(743711,.jump 1769773470 1 [Pg,Py,Pl,Pm,Pq] []),(Pba,.exit),(Pac,.jump 8187265782 1 [Pt,PK,Pg,PC,PA,Py,PaC,Pl,PaL,Pao,PL,Pm,PcI,PbC,PU,Pq,PbU,PX,Pbm,Pce,PF,PR,Pdh,PdN,Pax,Pa,3070226623,4061658373,Pn,6069123751,Pdi,PcS] []),(Pas,.exit),(Pd,.exit),(PaU,.exit),(Pf,.exit),(Pbo,.tail 2),(Par,.tail 2),(Pe,.tail 2)]
def s465 : Node := (n0 [61,Pk,Px,PH,Pc,PI,Pas] 102 896928)
def p465 : Plan := .jump 13390782462 2 [PaF,Pe,Pt,PK,PC,PA,Ph,Py,PaC,Pl,PaL,Pbp,Pao,PL,PcI,PbC,PU,Pq,Pdj,PX,Pu,Pbm,PF,Pdh,Pax,PdO,Pa,4061658373,Pn,6069123751,Pdf,Pdi,PcS,PaE,PaX] [((n0 [Px,PH,PI,PaF,PC,PA] 124 13390782463),.tail 2),((n0 [Px,PI,Py,Pl,Pbp,PcI] 143 13390782463),.tail 2)]
def s466 : Node := (n0 [61,Pk,Px,Pw,Pc,PI,PaU] 99 1175124)
def p466 : Plan := .jump 55312350 1 [Pf,Pe,PcF,Pt,PK,PC,PA,Ph] [((n0 [61,Pk,Pw,Pc,PI,PaU,Pf] 112 Po),.jump 68718952446 2 [Po,PaC,Pl,PbK,Pao,Pm,Pr,PcI,PbC,Pq,Pdj,Pax,PdO,Pa,Pn,Pdi,PcS,PaX,Pad,PdA,26992427647,Pdb,64986545023,65489881087] [((n0 [PI,PbK,Pm,Pq,Pa,Pn,PdA] 210 PaI),.tail 2)])]
def s467 : Node := (n0 [61,Px,Pw,PH,Pc,PI,Pba] 108 780288)
def p467 : Plan := .jump 39182374422 1 [Pt,PK,PC,Py,Pl,PaL,PbT,Pao,PL,Pm,PbC,PU,Pq,658562227,Pdj,PX,Pbm,PF,PR,Pdh,Pax,Pa,3046240447,Pdi,PcS,10536995647,Pat,Peo,Pbu,Pbb,31214004511,PcZ] []
def s468 : Node := (n1 [61,Pk,Px,Pw,PH,Pc,PI] 97 524222)
def p468 : Plan := .next 2 [(743711,.tail 2),(Pba,.exit),(Pac,.jump 255850590 1 [Pt,PK,PC,PA,Py,PaC,Pl,PaL] [((n0 [Px,Pw,PI,Pac,Pt,PA,Py] 142 Pao),.jump 32749121310 1 [PL,Pm,PU,PX,PF,Pa,Pbu] [])]),(Pas,.exit),(PaU,.exit),(Pf,.jump 31981566 1 [Par,Pe,Pt,PK] []),(Par,.tail 2)]
def s469 : Node := (n1 [Pk,Px,Pw,PH,Pc,PD,PJ] 109 Pdn)
def p469 : Plan := .next 2 [(Pba,.jump 1769773470 1 [Py,PB,Pl,PT,PbT,Pm,Pq,658562227] []),(Pac,.jump 1769773470 1 [PA,Py,PB,Pl,PT,Pm,Pq] []),(Pas,.jump Pct 1 [Pe,PA] []),(PaU,.jump 53984778750 1 [Pe,PcF,PA,Ph,PB,Pl,PT,Pm,Pq,601662847,Pu,Pce,PF,PdN,Pz,Pa,3967215247,Pn,Pdf,PaE,PaX,9626605567,Pad,Pcl,15868860991,Pag,PdA,31737715231] []),(Pf,.jump Pcs 1 [Par,Pe] []),(Par,.tail 2)]
def s470 : Node := (n1 [61,Pk,Px,Pw,PH,Pc,PD] 96 PcQ)
def p470 : Plan := .next 3 [(Pdo,.jump 6140444382 1 [Pf,Pe,5996527,23986111,PA,Ph,Py,Po,Pl,191888863,191888887,Pm,316316851,Pr,Pq,Pu,Pce,PF,PR,PdN,Pa,3070221823,Pn,6092471431] []),(PJ,.exit),(PI,.exit),(Pb,.exit),(PbR,.tail 3),(743711,.tail 2),(Pba,.tail 3),(Pac,.tail 3),(Pas,.jump 31981566 1 [Pf,PaF,Pe,Pt,PK] []),(PaU,.tail 3)]
def s471 : Node := (n0 [61,Pv,PH,Pc,PaW,Pg,Pm,PF] 168 1769996288)
def p471 : Plan := .tail 3
def s472 : Node := (n0 [61,Px,Pv,PH,Pc,PaW,Pg,Pm] 145 306151424)
def p472 : Plan := .next 3 [(Pbm,.tail 3),(PF,.exit),(Pax,.tail 2),(PaT,.tail 3),(Pa,.tail 2)]
def s473 : Node := (n0 [Px,Pv,Pw,PH,PaW,Pg,Pao] 135 255850592)
def p473 : Plan := .tail 3
def s474 : Node := (n0 [61,Px,Pv,Pw,PH,Pc,PaW,Pg] 130 PbH)
def p474 : Plan := .next 5 [(Pao,.exit),(Pm,.exit),(Pbl,.tail 4),(Pbm,.tail 4),(PF,.tail 5),(PR,.tail 4),(Pax,.tail 3),(PaT,.tail 2)]
def s475 : Node := (n0 [61,Px,Pv,Pw,PH,Pc,Pb,PaW] 125 12484544)
def p475 : Plan := .next 4 [(Pg,.exit),(PC,.tail 4),(Py,.tail 4),(Pl,.tail 2)]
def s476 : Node := (n0 [Px,Pv,Pw,PH,PaJ,Pb,Pt,Pq] 148 PcG)
def p476 : Plan := .tail 5
def s477 : Node := (n0 [Px,Pv,Pw,PH,PaJ,Pb,Pt,Pl] 145 Pcf)
def p477 : Plan := .next 3 [(PL,.tail 2),(Pm,.tail 3),(Pq,.exit),(Pbl,.tail 3),(PF,.tail 3),(PR,.tail 2)]
def s478 : Node := (n0 [Px,Pv,Pw,PH,Pc,PaJ,Pb,Pt] 136 Pbn)
def p478 : Plan := .next 4 [(Pl,.exit),(PL,.tail 4)]
def s479 : Node := (n0 [61,Px,Pv,Pw,PH,Pc,PaJ,Pb] 119 PaO)
def p479 : Plan := .next 6 [(Pt,.exit),(PaW,.exit),(Pg,.tail 6),(PC,.tail 3),(Py,.tail 2)]
def s480 : Node := (n0 [61,Pw,Pc,PaJ,Pf,Pj,Py] 130 50138624)
def p480 : Plan := .next 5 [(Po,.tail 5),(Pl,.tail 5),(PbK,.tail 2),(Pao,.tail 2)]
def s481 : Node := (n0 [61,Pw,PH,Pc,PaJ,Pf,Pj] 121 2096894)
def p481 : Plan := .next 7 [(PC,.tail 2),(Py,.exit),(Po,.tail 7),(Pl,.tail 2)]
def s482 : Node := (n0 [Pw,PH,Pi,Pf,Pe,Pt,PaW] 148 12484544)
def p482 : Plan := .next 2 [(PK,.tail 2),(Ph,.next 4 [(Py,.next 6 [(Po,.tail 6),(PL,.tail 2)]),(Po,.tail 4)]),(Py,.tail 2)]
def s483 : Node := (n0 [Pw,PH,PaJ,Pi,Pf,Pe,Pt] 142 Pbn)
def p483 : Plan := .next 5 [(PaW,.exit),(PK,.tail 5),(Ph,.tail 3)]
def s484 : Node := (n0 [61,Pw,PH,PaJ,Pi,Pf,Pe] 125 PbM)
def p484 : Plan := .next 4 [(Pt,.exit),(PaW,.tail 4)]
def s485 : Node := (n0 [61,Pw,PH,Pc,PaJ,Pi,Pf] 120 PbL)
def p485 : Plan := .next 3 [(Pj,.exit),(Pe,.exit),(Pt,.tail 3)]
def s486 : Node := (n0 [61,Px,Pw,PH,Pc,PaJ,Pi] 107 Pbt)
def p486 : Plan := .next 7 [(Pf,.exit),(Pj,.tail 7),(Pe,.tail 2)]
def s487 : Node := (n0 [61,Px,Pv,Pw,PH,Pc,PaJ] 100 195072)
def p487 : Plan := .next 8 [(PJ,.tail 8),(Pb,.exit),(Pi,.exit),(Pf,.tail 2)]
def s488 : Node := (n1 [61,Pk,Px,Pw,PH,Pc,Pb,Pi] 117 Pbt)
def p488 : Plan := .next 3 [(Pd,.next 3 [(PaU,.jump 15990780 1 [Pf,Pj,Pe,PcF,Pt] []),(Pf,.tail 3),(Pj,.tail 2)]),(PaU,.tail 3),(Pf,.tail 3)]
def s489 : Node := (n1 [61,Pk,Px,Pv,Pw,PH,Pc,Pb] 110 PaO)
def p489 : Plan := .next 3 [(PbR,.jump 7995390 1 [Pi,Pd,Pj,2592763,Pe] []),(743711,.jump PbS 1 Kc []),(Pba,.jump 7995390 1 Kc []),(Pac,.jump 7995390 1 Kc []),(Pas,.jump 4194270 1 [Pi,Pd,Pf,Pj,PaF] []),(Pi,.exit),(Pd,.tail 3)]
def s490 : Node := (n0 KG 145 Pm)
def p490 : Plan := .tail 5
def s491 : Node := (n0 [61,Pk,Px,Pw,PH,Pc,Pbg] 94 196584)
def p491 : Plan := .jump Peb 5 [PJ,Pb,Pd,Pf,PcV,Pe,Pt,PK,Pg,PC,PA,Ph,Py,Po,PdI,PaC,PB,Pl,PaL,PT,191865007,PbK,Pao,PL] [((n0 KG 145 Pm),.exit),((n0 [Px,Pw,Pbg,Pb,Pt,PA,Py] 140 Pm),.tail 5),((n0 [Pk,Px,Pw,Pbg,Pb,Py,Pl,PL] 153 Pm),.tail 5)]
def s492 : Node := (n0 KH 144 PF)
def p492 : Plan := .tail 3
def s493 : Node := (n0 [Pk,Px,Pv,Pw,PH,Pc,Pdo] 102 374784)
def p493 : Plan := .jump 1769996286 5 [Pb,Pi,Pd,Pf,Pj,Pe,5996527,Pg,23986111,PA,Ph,Py,Po,Pl,191888863,191888887,Pm,316316851,PaM,Pr,PY,Pq,Pbl,Pu] [((n0 [Pw,Pi,Pd,PA,Py,Po,191888887] 166 PF),.tail 5),((n0 [Pi,Pd,23986111,PA,Py,Pm,Pr] 181 PF),.tail 4),((n0 KH 144 PF),.exit)]
def s494 : Node := (n1 [61,Pk,Px,Pv,Pw,PH,Pc] 91 Pcb)
def p494 : Plan := .next 3 [(Pds,.jump 31981566 1 [Pi,Pj,Pe,Pt,PK] [((n0 [61,Pw,PH,Pc,Pds,Pi] 99 PC),.jump 2015334526332 1 [Pao,Pm,PbC,PR,Pax,Pa,PcS,Pbe,Pat,Pbb,42147774463,PaI,Pdp,PaZ,337182195703,998840705311,998848331287,1007667263167,PdR,1099503239167] [])]),(PaJ,.exit),(Pbg,.exit),(PD,.exit),(Pdo,.exit),(PJ,.exit),(Pb,.exit),(PbR,.tail 2),(743711,.tail 2),(Pba,.tail 2),(Pac,.tail 3),(Pas,.tail 2),(Pi,.tail 2)]
def s495 : Node := (n1 [Pk,Pv,Pw,PH,PaD] 77 102968)
def p495 : Plan := .next 3 [(Pbg,.jump 6695326206 1 [Pm,PbE,PR,Pa,Pn] []),(PD,.tail 3),(Pb,.next 5 [(Pdt,.jump Peb 1 Kan []),(Pba,.jump 199753470 1 Kan []),(Pac,.jump 1829863920 1 [Pi,Pd,Pj,Pg,Py,Pm,PY,Pbl] []),(Pas,.jump 50138622 1 [Pi,Pd,Pj,PaF,Pg] []),(Pi,.tail 5),(Pd,.tail 2)]),(Pdt,.tail 2),(Pba,.tail 2),(Pac,.tail 2),(Pas,.tail 2),(Pi,.tail 2)]
def s496 : Node := (n1 [61,Pk,Px,Pw,PH,PD] 79 PcQ)
def p496 : Plan := .next 4 [(Pdo,.jump PbS 1 [PI,Pb,Pd,Pf,5996527] []),(PJ,.next 5 [(PI,.tail 5),(Pb,.tail 3)]),(PI,.tail 4),(Pb,.tail 2)]
def s497 : Node := (n0 [61,Pv,Pw,PH,Pds] 75 160782)
def p497 : Plan := .jump 1048572 1 [PD,PJ,PI,Pb,Pi] [((n0 [61,Pw,PH,Pds,PI,Pb] 100 Pd),.jump 261959524092 1 [Pd,Pt,PK,Pg,PC,Py,PL,Pm,Ped,PU,Pdj,PbU,PX,PR,Pdh,Pax,Pp,Pa,8187265783,Pat,Peo,Pbu,Pbb,31214004511,PcZ,Pdb,42147774463,65489881087,102670779733,130979762047,Pcc,PaZ] [])]
def s498 : Node := (n1 [61,Pk,Px,Pv,Pw,PH] 74 97928)
def p498 : Plan := .next 4 [(PaD,.exit),(Pc,.exit),(Pds,.exit),(PaJ,.jump 442498806 1 [PD,PJ,PI,Pb,Pi,Pd,Pf,Pj,Pt,PaW,PK,Pg,PC,Py,Po,PdI,PB,PaL,PT,210852721,PbK,PL,Pm,PaM] []),(Pbg,.tail 4),(PD,.exit),(Pdo,.tail 2),(PJ,.tail 4),(Pb,.tail 2)]
def s499 : Node := (n1 [Pk,Pw,PaD,Pb,PV,Pj,Pe] 129 PbM)
def p499 : Plan := .next 3 [(PP,.jump 3221219326 1 [Pca,Pg,Ph,37604201,PdP,Pci,Pej,Pak,Pei,Pm,316314623,PY,799013387,Pcr,805300003,Pdx,805304831,Pu,1203334463,Pbf,PcR,1897887737,Pa,2530516927,Pde,Paj,PdM] []),(Pca,.tail 3),(Pg,.jump 100663096 1 [Ph,37604207,PdP,Pci] []),(Ph,.tail 2)]
def s500 : Node := (n1 [Pk,Pw,PaD,Pc,Pb,PV,Pj] 124 2096894)
def p500 : Plan := .next 2 [(PcJ,.jump 17043546270 1 [9884827,Pg,PcX,PA,Pl,Pm,PY,Pq,Pek,Pa,Pn,PaX,Pad] []),(Pbo,.jump 17043546270 1 [PP,PA,Pl,Pak,Pdw,Pm,PY,Pq,Pbf,Pa,Pn,6695326207,PaX,Pad] []),(Par,.jump PdL 1 [PP,Pg,PA,Pl,Pak,PY,Pq,Pbf,Pa] []),(Pe,.exit),(PP,.jump 100663096 1 [Pca,Pg,PA,37604201,PdP,Pci,Pl] []),(Pca,.tail 2)]
def s501 : Node := (n1 [Pw,PaD,PV,Pi,Pd,PA] 125 33292034)
def p501 : Plan := .tail 6
def s502 : Node := (n1 [Pk,Pw,PaD,Pc,PV,Pi,Pd] 124 Pdl)
def p502 : Plan := .next 4 [(PA,.exit),(37604207,.jump PdL 1 [Pm,Pp,Pa,2406669247,Pcv] []),(PdP,.jump PdL 1 [Pm,Pp,Pa,2530516927,Pcv] []),(Pci,.tail 2),(Pl,.tail 4),(Pm,.tail 2)]
def s503 : Node := (n1 [Pk,Pw,PaD,Pc,Pb,PV,Pi] 123 Pbt)
def p503 : Plan := .next 2 [(Pd,.exit),(Pj,.exit),(PcJ,.jump 8522758416 1 [Pe,PP,9884827,Pg,PcX,PA,Ph,Pl,Pak,Pm,Pq,Pek,Pu,Pbf,Pa,Pcv,Pn] []),(Pbo,.jump Pcs 1 [Pe,PP] []),(Par,.jump Pdu 1 Kal []),(Pe,.jump Pct 1 [PP,Pcw,Pg] []),(PP,.tail 2)]
def s504 : Node := (n1 [Pk,Pv,Pw,PaD,Pc,Pb,PV] 116 783422)
def p504 : Plan := .next 2 [(Pac,.jump Pdu 1 Kal []),(Pas,.jump Pct 1 [PaF,Pe,PP,Pg,PA] []),(Pi,.exit),(Pd,.next 3 [(PcJ,.jump 80343869790 2 [Pe,PP,9884827,PcX,PA,Ph,Pl,Pak,Pm,Pq,Pbl,Pek,Pu,Pbf,PaT,Pp,Pa,Pn,PaE,PaX,Pad,20244127711,40171936927,PaI] [((n0 [Pk,PP,PcX,Pbl,Pu,Pp] 153 80343869791),.tail 2),((n0 [Pk,Pd,PP,PcX,Pbl,Pu,Pa] 173 80343869791),.tail 2)]),(Par,.jump 200555742 1 [Pe,PP,PA,Ph,Pl] []),(Pe,.tail 3),(PP,.tail 2)]),(PcJ,.tail 2),(Pbo,.tail 2),(Par,.tail 2)]
def s505 : Node := (n1 [Pk,Pw,PaD,Pc,PW,Pb,Pi] 122 Pbt)
def p505 : Plan := .next 3 [(Pd,.next 2 [(Pj,.next 2 [(PcJ,.jump 9720307710 1 [Pe,9884827,PcX,PA,Ph,Pl,Pm,PY,Pq,Pek,PbB,Pu,Pp,Pa,Pn,PaE,PaX] []),(Par,.tail 2),(Pe,.jump 39539326 1 [PbN,Pca,Ph] [])]),(PcJ,.tail 2),(Par,.tail 2),(Pe,.tail 2)]),(Pj,.tail 3)]
def s506 : Node := (n1 [Pk,Pv,Pw,PaD,Pc,PW,Pb] 115 PaO)
def p506 : Plan := .next 2 [(Pdt,.jump Pct 1 [PV,Pi,Pd,Pj,Pe,PP,Pg,PA] []),(Pba,.jump Pdy 1 [PV,Pi,Pd,Pj,Pe,PP,Pg,Ph,Pl,PbT,Pak,Pm] [((n0 [PaD,PW,Pi,Pd,Pl,PbT,Pm] 166 Pq),.jump 8588877822 1 [Pq,PbB,Pp,Pa] [])]),(PV,.exit),(Pac,.jump 802224126 1 [Pi,Pd,Pj,Pe,Pg,PA,Ph,Pl,Pm,PY,Pq,Pbl] []),(Pas,.jump Pdu 1 [Pi,Pd,Pj,PaF,Pe,Pg,PA,Ph] []),(Pi,.exit),(Pd,.tail 2)]
def s507 : Node := (n1 [Pk,Pv,Pw,PaD,Pc,PW] 96 391712)
def p507 : Plan := .next 3 [(Pb,.exit),(Pdt,.jump Pcs 1 Kar []),(Pba,.jump Pct 1 Kar []),(PV,.next 3 [(Pac,.jump Pct 1 [Pi,Pj,Pe,PP,PA] []),(Pas,.jump Pcs 1 [Pi,Pj,PaF,Pe,PP] []),(Pi,.tail 3)]),(Pac,.tail 3),(Pas,.tail 3),(Pi,.tail 2)]
def s508 : Node := (n1 [Pk,Pw,Paa,PaD,Pc,PD,Pd] 116 Pdl)
def p508 : Plan := .next 4 [(PN,.tail 4),(PcJ,.jump 6417760440 1 [PbF,Pe,9884827,PcX,PA,Ph,Pl,Pae,Pm,Pq,Pek,Pu,PbY,Pp,Pa,3208880221,Pn] []),(PbF,.tail 3),(Par,.tail 2),(Pe,.tail 2)]
def s509 : Node := (n1 [Pk,Pw,Paa,PaD,Pc,PD,Pb] 115 PaO)
def p509 : Plan := .next 4 [(Pdt,.jump Pdy 1 [PbF,Pe,Pg,PA,Ph,Pl,Pae,Pm] []),(Pba,.jump Pdy 1 [PN,Pe,Pg,Ph,Pl,Pae,PbT,Pm] []),(Pac,.jump Peb 1 [PN,PbF,Pe,Pg,PA,Ph,Pl,Pae] []),(Pas,.jump Pcs 1 [PN,PbF,PaF,Pe,Pg] []),(Pd,.exit),(PN,.tail 4),(PcJ,.jump Pcs 1 [PbF,Pe,9884827,Pg,PcX] []),(PbF,.tail 2)]
def s510 : Node := (n1 [Pk,Pw,Paa,PaD,Pc,PI,Pb] 116 PaO)
def p510 : Plan := .next 3 [(PA,.jump 6417809406 1 [Pae,Pm,316314623,686205977,805304831,PbY,1897887737,Pa,2406678503,3221219327] []),(37604351,.jump 38506855422 1 [Pl,Pm,Pq,PdO,Pa,Pn,6695326207,PaX,Pad] []),(PdP,.jump 39182374422 1 [Pl,Pae,Pm,Pq,PbY,PdO,Pa,2530516927,3208880221,Pn,6417760441,6417809407,PaX,Pad] []),(Pci,.jump 6417760440 1 [Pl,Pae,Pm,Pq,PbY,Pa,3208880221] []),(Pl,.jump 1604452350 1 [Pae,Pm,316314623,399456401,Pq,686205977,799013387,Pcr,805300211,805304831] []),(Pae,.tail 3)]
def s511 : Node := (n1 [Pk,Pw,Paa,PaD,Pc,PI] 97 524222)
def p511 : Plan := .next 3 [(Pb,.exit),(Pdt,.jump 100278270 1 [PbF,Pe,PA,Ph,Pl] []),(Pba,.jump 1073733342 1 [PN,Pe,Ph,Pl,Pae,PbT,Pm,Pq] []),(Pac,.jump Pdu 1 [PN,PbF,Pe,PA,Ph] []),(Pas,.jump Pct 1 [PN,PbF,PaF,Pe,PA] []),(PN,.tail 3),(PcJ,.tail 2),(PbF,.tail 2)]
def s512 : Node := (n1 [Pk,Pw,Paa,PaD,Pc,PD] 96 PcQ)
def p512 : Plan := .next 2 [(PW,.next 2 [(Pba,.jump Pdg 1 [Pl,PbT,Pm,Pq,PbB] []),(PV,.jump PdL 1 [PA,37604207,PdP,Pci,Pl,100650623,150416831,Pm,316314623,402650111,Pq,798914327,Pcr,805300211,1193933603,1610409967,1897887737,Pa,2406669247,2530516927,3196035263] []),(Pac,.jump 6695326206 1 [PA,Pl,Pm,Pq,PbB,Pa,Pn] []),(Pas,.tail 2),(PcJ,.tail 2),(Par,.tail 2)]),(PI,.exit),(Pb,.exit),(Pdt,.tail 2),(Pba,.tail 2),(Pac,.tail 2),(Pas,.tail 2),(PN,.tail 2)]
def s513 : Node := (n1 [Pk,Pv,Pw,Paa,PaD,Pc,Pb] 110 PaO)
def p513 : Plan := .next 5 [(Pdt,.jump 4194270 1 Kd []),(Pba,.jump PbS 1 [Pi,Pd,PN,Pj,Pe] []),(Pac,.jump 4194270 1 Kd []),(Pas,.jump 3587706 1 Kd []),(Pi,.tail 5),(Pd,.tail 2)]
def s514 : Node := (n1 [Pk,Pv,Pw,Paa,PaD,Pc] 91 Pcb)
def p514 : Plan := .next 2 [(146891,.tail 2),(PaJ,.jump 2147477502 1 [Pb,Pi,Pd,PN,Pj,Pe,PaW,Pg,Ph,Pl,Pae,Pm,Pq,Pbl,Pu,PbY,PaT] []),(Pbg,.jump 802224126 4 [PW,Pb,PV,Pd,PN,PbF,PcV,Pe,PP,Pg,PA,Ph,Pl,Pae,Pak,Pm,Pq] [((n0 [PaD,Pbg,PW,PA,Pm] 115 PbB),.tail 4)]),(PD,.exit),(PW,.exit),(Pb,.exit),(Pdt,.tail 2),(Pac,.tail 2)]
def s515 : Node := (n1 [Pk,Pw,Paa,PaD,PD] 79 PcQ)
def p515 : Plan := .next 4 [(PW,.next 5 [(PI,.tail 5),(Pb,.tail 4),(PV,.tail 2)]),(PI,.tail 4),(Pb,.tail 2)]
def s516 : Node := (n1 [Pk,Pv,Pw,Paa,PaD] 74 102968)
def p516 : Plan := .next 5 [(Pc,.exit),(146891,.jump PbS 1 [PD,PI,Pb,587563,Pi,Pd,Pj,9401023] []),(PaJ,.jump 2096892 1 [PD,PW,PI,Pb,PV,Pi,Pd,PN] []),(Pbg,.jump 3109212 1 [PW,Pb,PV,Pd,PN] []),(PD,.exit),(PW,.tail 5),(Pb,.tail 2)]
def s517 : Node := (n0 Ki 210 PaI)
def p517 : Plan := .jump 1636361666622 1 [Pan,274842779647,818187075583,PbO,1099503239167] []
def s518 : Node := (n0 Kk 209 PaI)
def p518 : Plan := .jump 13090967459970 1 [274842779647,410738229247,818187075583,6544660140223,8383775112703] []
def s519 : Node := (n0 Kj 217 PaI)
def p519 : Plan := .jump 26287246671870 1 [Pcc,261992970493,274842779647,410738229247,523985940991,2199006445567,4191887527903,13143623335903] []
def s520 : Node := (n0 Kab 128 PN)
def p520 : Plan := .jump 68718952446 1 [Pf,Pe,PP,Pt,PaW,PK,Pg,PC,Ph,Po,Pl,PaL,Pak,PbK,Pao,PL,Pm,Pr,PbC,PU,Pq,Pdj,PbU,PX,Pu,Pbf,Pbm,PF,Pdh,Pax,Pa,6092456983,Pdf,PdC,Pdi,PcS,8187265783,10043035363,13496195953,Peo,Pbu,23341812121,24467804671,26992427647,31214004511,32748867967,PcZ,Pdb,42317261983,44495355481,48935609341,51454344727,53984474911,56632643071,65489881087] [((n0 Ki 210 PaI),.exit),((n0 Kj 217 PaI),.exit),((n0 Kk 209 PaI),.exit)]
def s521 : Node := (n0 KI 140 PN)
def p521 : Plan := .jump 23341812120 3 [Pf,Pe,PP,PaW,Pg,Ph,Po,PB,Pl,PT,Pak,Pm,Pr,Pq,Pu,Pbf,Pce,PF,Pz,Pa,Pdf,PdC,Pcl,Pag] [((n0 [Pw,PD,Pb,PV,PaW,Po,Pq,Pz,Pa] 219 23341812121),.tail 3)]
def s522 : Node := (n0 Kak 122 PN)
def p522 : Plan := .jump 42317261982 1 [Pf,Pe,PP,PaW,Ph,Po,PB,Pl,PT,Pak,Pm,Pr,Pq,Pu,Pbf,PF,Pz,Pa,Pdf,PdC,Pcl,Pag,23341812121,Pdb] []
def s523 : Node := (n0 KJ 140 PN)
def p523 : Plan := .jump 16374529662 1 [Pg,PB,Pl,PT,Pm,Pq,PbB,PF,Pz,Pa,PdC,Pcl] []
def s524 : Node := (n0 KW 128 PN)
def p524 : Plan := .jump 511703622 1 [Pf,Pe,Pt,PaW,PK,PC,Ph,Po,Pl,PaL,191154967,PbK,Pao,PL,Pm,Pr,PbC] []
def s525 : Node := (n0 KB 140 PN)
def p525 : Plan := .jump PdH 1 [Pf,Pe,PaW,Ph,Po] []
def s526 : Node := (n0 KX 128 PN)
def p526 : Plan := .jump 15990780 1 [Pf,Pe,PP,Pt,PaW] []
def s527 : Node := (n0 KK 136 PN)
def p527 : Plan := .jump 55312350 1 [PN,Pf,Pe,PaW,Ph] []
def s528 : Node := (n0 KP 135 PN)
def p528 : Plan := .jump Pct 1 [PN,Pf,Pe,PaW,Pg] []
def s529 : Node := (n0 Ky 143 PN)
def p529 : Plan := .jump Pct 1 [Pf,Pj,Pe,PP,PaW] []
def s530 : Node := (n0 Kac Pk PN)
def p530 : Plan := .jump PbS 1 [Pf,Pe,Pt,PaW,PK] []
def s531 : Node := (n0 [61,Px,Pv,Pw,Paa,Pc,PaJ] 97 195072)
def p531 : Plan := .jump 1566846 1 [PD,PW,PJ,PI,Pb,PV,Pi,Pd] [((n0 KJ 140 PN),.exit),((n0 Kak 122 PN),.exit),((n0 KI 140 PN),.exit),((n0 KB 140 PN),.exit),((n0 Kab 128 PN),.exit),((n0 KW 128 PN),.exit),((n0 Kac Pk PN),.exit),((n0 KX 128 PN),.exit),((n0 KK 136 PN),.exit),((n0 KP 135 PN),.exit),((n0 Ky 143 PN),.exit)]
def s532 : Node := (n1 [Pk,Px,Pw,Pc,PW,PJ,PI] 112 524222)
def p532 : Plan := .next 2 [(Pb,.next 3 [(PbR,.jump PbS 1 Kf []),(Pba,.jump PbS 1 Kb []),(PV,.next 3 [(Pac,.jump Pcs 1 [Pd,Pf,Pe,PP,Pg] []),(Pas,.jump PbS 1 [Pd,Pf,PaF,Pe,PP] []),(Pd,.tail 3),(Pf,.tail 2)]),(Pac,.tail 3),(Pas,.jump Pcs 1 [Pd,Pf,PaF,Pe,Pg] []),(Pd,.tail 2)]),(PbR,.tail 2),(Pba,.tail 2),(PV,.tail 2)]
def s533 : Node := (n1 [Pk,Px,Pw,Pc,PD,PW,PJ] 111 Pdn)
def p533 : Plan := .next 2 [(PI,.exit),(Pb,.next 4 [(PbR,.jump PbS 1 Kf []),(Pba,.jump PbS 1 Kb []),(PV,.tail 4),(Pac,.tail 2),(Pas,.tail 2)]),(PbR,.tail 2),(Pba,.tail 2),(PV,.tail 2)]
def s534 : Node := (n1 [61,Pk,Px,Pw,Pc,PD,PW] 98 391712)
def p534 : Plan := .next 4 [(PJ,.exit),(PI,.next 2 [(Pb,.next 4 [(PbR,.jump 7995390 1 Kf []),(743711,.jump PbS 1 Kb []),(Pba,.jump 7995390 1 Kb []),(PV,.tail 4),(Pac,.tail 2),(Pas,.tail 2)]),(PbR,.tail 2),(Pba,.tail 2),(PV,.tail 2)]),(Pb,.tail 4),(PV,.tail 2)]
def s535 : Node := (n1 [61,Pk,Px,Pw,Paa,Pc,PD] 93 PcQ)
def p535 : Plan := .next 4 [(Pdo,.jump 4194270 1 [PW,PI,Pb,PV,Pd,PN,Pf,PbF] []),(PW,.exit),(PJ,.next 5 [(PI,.tail 5),(Pb,.tail 3)]),(PI,.tail 4),(Pb,.tail 2)]
def s536 : Node := (n0 KC 141 Pj)
def p536 : Plan := .jump 274842779646 1 [Pe,9401023,Pg,PA,Ph,Po,PB,Pl,PT,Pm,Pr,Pq,Pu,1203330943,Pz,PdO,Pa,2406662143,Pn,PaE,PaX,9551439367,9626647543,Pad,Pag,19253297143,21958441807,Pdb,PaI,PbD,PbQ,Pan] []
def s537 : Node := (n0 Kag 118 Pj)
def p537 : Plan := .jump 1023279390 1 [Pe,Pt,PK,PC,PA,Ph,PaC,Pl,PaL,Pao,PL,Pm,PcI,PbC,Ped,PU,Pq] []
def s538 : Node := (n0 KY 130 Pj)
def p538 : Plan := .jump 210878340 1 [Pe,Pt,PK,Pg,PC,PA,Ph,Po,PaC,Pl] []
def s539 : Node := (n0 KD 142 Pj)
def p539 : Plan := .jump Pcs 1 [Pe,Pg] []
def s540 : Node := (n0 Kah 124 Pj)
def p540 : Plan := .jump Pdu 1 [Pe,PA,Ph,Po,PB] []
def s541 : Node := (n0 [61,Pk,Px,Pv,Pw,Pc,146891] 90 146892)
def p541 : Plan := .jump 2096892 1 [PD,PJ,PI,Pb,587563,Pi,Pd,Pf] [((n0 KC 141 Pj),.exit),((n0 Kah 124 Pj),.exit),((n0 KD 142 Pj),.exit),((n0 Kag 118 Pj),.exit),((n0 KY 130 Pj),.exit)]
def s542 : Node := (n1 [61,Pk,Px,Pv,Pw,Pc,PW] 93 391712)
def p542 : Plan := .next 4 [(PJ,.next 2 [(Pb,.next 4 [(PbR,.tail 4),(Pba,.tail 4),(PV,.tail 4),(Pac,.tail 3),(Pas,.tail 2)]),(PV,.tail 2)]),(Pb,.tail 4)]
def s543 : Node := (n1 [61,Pk,Px,Pv,Pw,Paa,Pc] 88 Pcb)
def p543 : Plan := .next 6 [(146891,.exit),(Pds,.jump 60964740 1 [PD,PW,PJ,PI,Pb,PV,Pi,Pd,PN,Pj,Pe,PP,Pt,PK,Pg,PC,Ph] [((n0 [Pw,Pc,Pds,PW,PI,Pd,PC] 139 PdI),.jump 274842779646 1 [PbB,Pp,Pa,Pdb,42147774463,51342344191,PaI] []),((n0 [61,Pw,Pc,Pds,PW,PI,Pd] 120 PdI),.jump 2046820350 1 [Pl,191154967,Pao,Pm,PbC,Ped,Pq,PbB,Pdj] [])]),(PaJ,.exit),(Pbg,.jump 1566846 1 [PW,PJ,Pb,PV,Pd] []),(PD,.exit),(Pdo,.tail 6),(PW,.exit),(PJ,.tail 3),(Pb,.tail 2)]
def s544 : Node := (n0 [61,Pk,Px,Pv,Pw,146891] 73 146892)
def p544 : Plan := .jump 1048446 1 [PD,PJ,PI,Pb,587563] []
def s545 : Node := (n0 [61,Pv,Pw,Paa,Pds] 72 160782)
def p545 : Plan := .tail 7
def s546 : Node := (n0 [61,Px,Pv,Pw,Paa,PaJ] 80 195072)
def p546 : Plan := .tail 8
def s547 : Node := (n1 [61,Pk,Px,Pw,Paa,PD] 76 PcQ)
def p547 : Plan := .next 4 [(Pdo,.tail 4),(PW,.next 5 [(PJ,.tail 5),(PI,.tail 3),(Pb,.tail 2)]),(PJ,.tail 4),(PI,.tail 3)]
def s548 : Node := (n1 [61,Pk,Px,Pv,Pw,PW] 76 391712)
def p548 : Plan := .tail 4
def s549 : Node := (n1 [Pk,PG,Pv,Pw,Pav] 71 25742)
def p549 : Plan := .tail 7
def s550 : Node := (n1 [Pk,Px,PG,Pv,Pw,Pap] 79 31232)
def p550 : Plan := .tail 3
def s551 : Node := (n0 [73,Pv,15493,Pah,PcK] 73 81024)
def p551 : Plan := .jump 802193406 4 [Pc,PO,PD,PI,Pb,Pi,Pd,1983103,Pj,Pe,9047911,Paf,PbZ,Pg,18095821,Ph,36191641,36191647,PE,Pl,82967551,114375223,165935101,PaH,Pq,Pdd] [((n0 [73,15493,PcK,Pc,PD,Pd,PaH] 128 Pbz),.tail 4)]
def s552 : Node := (n1 [73,Px,Pv,15493,Pah] 66 24482)
def p552 : Plan := .next 2 [(PcK,.exit),(92957,.jump 802193406 1 [Pc,PO,PD,PI,Pb,Pi,Pd,Pf,Pj,Pe,5949247,Paf,PbZ,Pg,Pbd,Ph,PE,Po,Pl,114375223,190375903,PaH,252361063,PaM,Pr,Pq,Pdd] []),(Pc,.jump 12534270 5 [PO,Pbg,PD,371831,PI,Pb,PbR,Pac,Pi,Pd,Pf,1983103,Pj,2592763,PcV,Pbo,3587657,Pe,4461971,4700351,5914751,5949311,Pcw,PbN,7778291,9047911,9437171] [((n0 [Pah,PO,371831,PI,Pd,Pf,Pe] 141 Paf),.tail 5)]),(PO,.jump 1728510 1 [Pbg,PD,371831,PI,Pb,PbR,Pac,Pi,Pd] []),(PD,.tail 2)]
def s553 : Node := (n0 [Px,Pv,Paa,15493,28031] 72 28032)
def p553 : Plan := .tail 8
def s554 : Node := (n0 [73,Pv,Paa,15493,PcK] 72 81024)
def p554 : Plan := .jump 524220 1 Kat []
def s555 : Node := (n0 [73,Px,Pv,Paa,92957] 66 92958)
def p555 : Plan := .jump 524220 1 Kat []
def s556 : Node := (n1 [73,Px,Pv,15493,PH] 68 97928)
def p556 : Plan := .tail 4
def s557 : Node := (n1 [PaB,Pc,PI,Pb,Pal,PP] 125 6267368)
def p557 : Plan := .next 7 [(Pam,.tail 7),(Pg,.tail 4)]
def s558 : Node := (n1 [PaB,PI,Pb,PV,Pal,Pe] Pk PbM)
def p558 : Plan := .tail 6
def s559 : Node := (n1 [PaB,Pc,PI,Pb,PV,Pal] 122 2373248)
def p559 : Plan := .next 7 [(Pbo,.jump 215926964220 1 [PaR,Pdw,Pa,PaI,107963482111] []),(Pe,.exit),(PaG,.tail 7),(PP,.exit),(Pam,.tail 3),(Pg,.tail 2)]
def s560 : Node := (n1 [Pbj,PI,Pb,Pe,PP,Pam] 130 6589568)
def p560 : Plan := .next 3 [(Pdm,.jump Pdg 1 [Pg,PdQ,Ph,56957941,113915881,Pak,Pu,Pbf] []),(PaA,.next 7 [(Pg,.tail 7),(Ph,.tail 2)]),(Pg,.tail 3)]
def s561 : Node := (n1 [Pbj,PaB,PI,Pb,Pe,PP] 123 6267368)
def p561 : Plan := .next 4 [(Pam,.exit),(Pdm,.jump 113915880 1 [Pg,PdQ,Ph,56957941,PaR] []),(PaA,.tail 4),(Pg,.tail 2)]
def s562 : Node := (n1 [Pbj,PaB,PI,Pb,PV,Pe] 120 PbM)
def p562 : Plan := .next 3 [(PP,.exit),(Pam,.next 4 [(Pdm,.jump 1073733342 1 [Pg,PdQ,Ph,56957941,113915881] []),(PaA,.tail 4)]),(Pdm,.tail 2),(PaA,.tail 3)]
def s563 : Node := (n1 [Pbj,PaB,Pc,PI,Pb,PV] 115 783422)
def p563 : Plan := .next 4 [(Pal,.exit),(PcY,.jump 38883294846 1 [Pe,PP,PaA,Pg,Ph,Pl,PaN,Pak,Pbq,Pq,Pbx,Pu,Pbf,Pa,Pdk,PcT,PcU] []),(Pbo,.jump 2430205950 1 [Pe,PP,Pam,PaA,Ph,Pl,PaR,PaN,Pak,Pdw,Pbq,Pq,Pbx,Pu,Pbf,Pa,Pdk] []),(Pe,.exit),(PP,.tail 4),(Pam,.tail 2)]
def s564 : Node := (n1 [Pbj,PaB,Pc,PW,PI,Pb] 114 PaO)
def p564 : Plan := .next 1 [(PV,.exit),(Pac,.jump Pdy 1 [Pal,Pe,PaG,Pam,PaA,Pg,Ph,Pl,PaR,PaN,Pbq] []),(Pd,.next 2 [(Pal,.jump 300834046 1 [PcY,Pe,PaG,PbN,Pam,14826521,19768703,Ph,Pl,79074811,PaR,118612217,Pei] [((n0 [PW,PI,PaG,PbN,Ph,PaR] 143 300834047),.jump 51342344190 1 [402651967,Pco,PbB,Pu,Pa,6442431487,12884862973] [])]),(PcY,.jump Pdu 1 [Pe,PaA,Ph] []),(Pe,.jump Pct 1 [PbN,Pam,Pdm,PaA,19768703,PdQ] []),(PbN,.tail 2)]),(Pal,.jump PbS 1 [PcY,Pbo,Pe,PaG,Pam,14826521] [])]
def s565 : Node := (n1 [Pbj,PaB,Pc,PW,PI] 95 524222)
def p565 : Plan := .next 7 [(Pb,.exit),(PV,.tail 7)]
def s566 : Node := (n1 [Pbj,PaB,Pc,PD,Pb,PV] 114 783422)
def p566 : Plan := .next 3 [(Pac,.jump 38883294846 1 [Pd,Pal,Pe,PaG,PP,Pam,PaA,Pg,Ph,Pl,PaR,PaN,Pak,Pbq,Pq,Pco,Pbx,Pu,Pbf,Pp,Pa,Pdk,PcT,PcU] []),(Pd,.next 3 [(Pal,.next 5 [(PcY,.jump 200555742 1 [Pe,PaG,PP,Ph,Pl] []),(Pe,.tail 5),(PaG,.tail 4),(PP,.tail 2)]),(PcY,.tail 2),(Pe,.tail 3),(PP,.tail 2)]),(Pal,.tail 3)]
def s567 : Node := (n1 [Pbj,PaB,Pc,PD,PW,Pb] 113 PaO)
def p567 : Plan := .next 3 [(PV,.exit),(Pac,.jump 9492990 1 [Pd,Pal,Pe,PaG,Pam] []),(Pd,.tail 3),(Pal,.tail 2)]
def s568 : Node := (n1 [Pbj,PaB,Pc,PD,PW] 94 391712)
def p568 : Plan := .next 2 [(PI,.exit),(Pb,.exit),(PV,.tail 2)]
def s569 : Node := (n1 [Paa,Pbj,PaB,Pc,PD] 89 PcQ)
def p569 : Plan := .next 4 [(PW,.exit),(PI,.next 8 [(Pb,.tail 8)]),(Pb,.tail 4)]
def s570 : Node := (n0 KS 142 PbE)
def p570 : Plan := .tail 6
def s571 : Node := (n0 KQ 147 PbE)
def p571 : Plan := .tail 4
def s572 : Node := (n0 KE 151 PbE)
def p572 : Plan := .tail 5
def s573 : Node := (n0 KZ 139 PbE)
def p573 : Plan := .tail 5
def s574 : Node := (n0 [Paa,Pbj,PaB,Pc,Pbg] 87 196584)
def p574 : Plan := .jump 805203966 6 [PW,Pb,PV,Pd,PN,Pal,PcV,Pe,PaG,PP,Pam,PaA,Pg,Ph,Pl,Pae,PaR,PaN,Pak,Pbq,Pq,Pco,Pbx,PbB] [((n0 [Pc,Pbg,PV,Pd,Pal,PaR] 131 PbE),.tail 4),((n0 KZ 139 PbE),.exit),((n0 [Pbj,PaB,Pbg,Pd,PP,Ph] 124 PbE),.tail 6),((n0 KS 142 PbE),.exit),((n0 [Pbg,Pd,PP,Pam,PaA,Pl] 141 PbE),.tail 3),((n0 KQ 147 PbE),.exit),((n0 [PaB,Pb,PcV,PaG,Ph,Pak] 140 PbE),.tail 5),((n0 KE 151 PbE),.exit)]
def s575 : Node := (n1 [Pv,Paa,Pbj,PaB,Pc] 84 Pcb)
def p575 : Plan := .next 8 [(146891,.jump 151887870 1 [PD,PI,Pb,587563,Pi,Pd,Pj,Pal,Pe,PaG,Pam,9401023,PaA,Pg,Ph,Pl,PaR] []),(Pbg,.exit),(PD,.exit),(PW,.tail 8),(Pb,.tail 3)]
def s576 : Node := (n1 [Pv,PaB,Pc,Pg,Py,PaN] 133 151887872)
def p576 : Plan := .next 5 [(Pbq,.tail 5),(402650111,.jump 412313713662 1 [Pel,Pa,107950302847,107963482111,215926964221] []),(Pel,.tail 2)]
def s577 : Node := (n1 [Pv,Pbj,PaB,Pc,Pg,Py] 120 50138624)
def p577 : Plan := .next 3 [(Pej,.jump 107950302846 1 [Pbx,Pel,PaT,Pa,PcT,PcU,25769752831,PaI] []),(PaR,.next 6 [(Pbx,.tail 6),(1610416127,.jump 68718952446 1 [Pa,PcT,PcU,6441664507] []),(1822431971,.tail 2),(PaT,.jump 40486305406 1 [Pa,PbJ,PcT,PcU,14439923417,20243152703] []),(Pa,.tail 4),(PbJ,.tail 2)]),(PaN,.exit),(402650111,.tail 3),(Pbx,.tail 2)]
def s578 : Node := (n1 [Pv,Pbj,PaB,PH,Pg,Pl] 120 Pcf)
def p578 : Plan := .next 5 [(Pej,.jump Pdg 1 [PaN,Pbq,Pq,Pbx,Pel] []),(PaR,.tail 5),(PaN,.tail 5),(Pq,.tail 2)]
def s579 : Node := (n1 [Pv,Pbj,PaB,PH,Pc,Pg] 111 PbH)
def p579 : Plan := .next 4 [(Py,.exit),(Pl,.exit),(Pej,.jump 2430205950 1 [PaR,PaN,Pbq,Pbx,Pel,PaT,Pa,Pdk] []),(PaR,.tail 4),(PaN,.tail 2)]
def s580 : Node := (n1 [Pv,Pbj,PaB,PH,Pc,Pb] 106 PaO)
def p580 : Plan := .next 3 [(Pg,.exit),(19768703,.jump 38883294846 1 [Py,Pl,79074811,PaN,Pbq,Pq,Pbx,PaT,Pa,Pdk,PcT,PcU] []),(Py,.tail 3)]
def s581 : Node := (n1 [PaB,PH,Pc,Pi,Pal] 101 2373248)
def p581 : Plan := .next 4 [(PcY,.tail 3),(Pe,.next 1 [(PaG,.next 3 [(Pcw,.tail 3),(Pam,.next 1 [(Py,.jump 51539607550 1 [402603647,Pco,PcR,Pa,PbJ,2415621881,PdM,Pbe,14439923417] [])]),(19768703,.jump Pdg 1 [Ph,Py,79074811,Pco,Pu] [])]),(Pcw,.jump Pdg 1 [Pam,Ph,Py,PaR,Pu] [])]),(PaG,.tail 4),(Pcw,.tail 2)]
def s582 : Node := (n1 [Pbj,PaB,PH,Pc,Pi] 94 Pbt)
def p582 : Plan := .next 3 [(PaU,.jump 303775740 1 [Pam,PaA,Pl,PaR,PaN] []),(Pj,.next 6 [(Pal,.tail 5),(PcY,.jump Pdy 1 [PaA,Py,Pl,PaN,Pbq] []),(Pe,.tail 6),(Pam,.tail 3),(PaA,.tail 2)]),(Pal,.exit),(PcY,.jump 151887870 1 [Pe,PaA,Ph,Py,Pl] []),(Pe,.tail 3),(Pcw,.tail 2)]
def s583 : Node := (n1 [Pv,Pbj,PaB,PH,Pc] 87 Pcb)
def p583 : Plan := .next 4 [(Pb,.exit),(Pac,.jump 607551102 1 [Pal,Pe,PaG,Pam,PaA,Ph,Py,Pl,PaR,PaN,Pbq,Pq] []),(Pi,.exit),(PaU,.jump 105433086 1 [Pal,Pe,PcF,PaG,Pam,PaA,Ph,Pl] []),(Pal,.tail 4)]
def s584 : Node := (n1 [Pv,Pbj,PaB,PH] 70 97928)
def p584 : Plan := .next 4 [(Pc,.exit),(Pbg,.jump 6589566 1 [Pb,Pd,Pal,PcV,PaG] []),(PD,.next 5 [(PI,.next 1 [(Pb,.next 5 [(Pac,.jump 303775740 1 [Pal,PaG,Pam,PaA,Pg,Py,PaR,PaN] []),(Pd,.tail 5),(PaU,.jump PbS 1 [Pal,PcF,PaG,Pam,PaA] []),(Pal,.tail 3)])]),(Pb,.tail 5)]),(Pb,.tail 4)]
def s585 : Node := (n1 [Pv,Paa,Pbj,PaB] 67 51482)
def p585 : Plan := .next 6 [(PH,.exit),(Pc,.exit),(146891,.tail 6),(Pbg,.tail 3),(PD,.tail 6)]
def s586 : Node := (n1 [Pv,Paa,Pbj,Pav] 66 25742)
def p586 : Plan := .next 5 [(PaB,.exit),(PH,.tail 5),(Pc,.tail 3)]
def s587 : Node := (n1 [Px,Pbj,Pah,Pap,Pb,Pi] 101 Pbt)
def p587 : Plan := .jump 200548350 1 [Pd,Pf,Pj,Pal,Pbo,4700351,PaG,Pcw,PbN,Pdm,PaA,11992703,Paf,Pca,Pg,18801403,PdQ,37748651,PdG,Po,56957941,71956217,Pej,113915881,150411263,150994603,PaN] []
def s588 : Node := (n1 [Px,Pv,Pbj,Pah,Pap,Pb] 94 PaO)
def p588 : Plan := .next 3 [(PbR,.jump 151887870 1 [Pi,Pd,Pj,Pal,2592763,PaG,PaA,Paf,Pg,20742103] []),(749543,.jump 1769996286 1 [Pi,Pd,Pf,Pj,Pal,PaG,PaA,Paf,Pg,47970751,Po,PaN,PaH,Pbq,PaM,Pr,Pco,Pbx,Pbz] []),(Pac,.jump 200548350 1 [Pi,Pd,Pf,Pj,Pal,PaG,PaA,Paf,Pg,PdG,Po,PaN] [((n0 [Px,Pah,Pap,Pb,Pac,Pj,PaG] 128 PaH),.jump 24466115550 1 [Pco,Pbz,1529132221,PF,Pa,3058264441] [])]),(Pi,.exit),(Pd,.jump 11992702 1 [Pf,Pal,4700351,PaG,PbN,Pdm,PaA] []),(Pf,.tail 3)]
def s589 : Node := (n1 [Px,Pv,Pbj,Pah,Pap] 75 31232)
def p589 : Plan := .next 5 [(Pbg,.jump 200548350 1 [PaA,Paf,PdG,PaN] []),(PD,.jump 55312350 1 [749543,Pac,Pf,Pal,4700351,PaG,Pdm,9437171,PaA,11992703,Paf,18801403,18874343,PdQ,47970751,PdG] []),(374771,.jump 23341812120 1 [Pb,Pi,Pd,Pf,Pj,Pal,PaG,PaA,Paf,Pg,Po,PaN,PaH,Pbq,316306723,PaM,Pr,Pco,Pbx,Pbz,PF,Pp,Pa,Pdk,PcT,PcU,Pbe] []),(Pb,.exit),(PbR,.tail 5),(749543,.jump 9492990 1 Kao []),(Pac,.jump 9492990 1 Kao []),(Pi,.tail 2)]
def s590 : Node := (n1 [61,Px,Pv,Pbj,Pah] 66 24482)
def p590 : Plan := .next 6 [(Pap,.exit),(PcK,.jump 1048446 1 [Pc,PD,PJ,PI,Pb] []),(PaD,.tail 6),(Pc,.tail 3)]
def s591 : Node := (n1 [61,Px,Pv,Paa,Pbj] 65 18542)
def p591 : Plan := .next 7 [(Pah,.exit),(Pav,.exit),(Pap,.tail 7),(PcK,.tail 3),(PH,.tail 3),(PaD,.tail 2)]
def s592 : Node := (n1 [73,Pk,Pv,Pah,PaB] 67 51482)
def p592 : Plan := .next 6 [(PcA,.next 3 [(Pc,.next 3 [(Pbg,.tail 3),(PD,.next 4 [(445001,.jump 200548350 3 [PI,Pb,Pd,1780003,Pe,Pam,Paf,Pg,28480063,Ph,Pl,PaR] [((n0 [Pah,PI,Pd,1780003,Pam,Ph] 131 PaH),.tail 3)]),(PI,.tail 4),(Pb,.tail 3)]),(445001,.tail 3),(Pb,.tail 2)]),(PD,.tail 3)]),(Pc,.tail 6),(PO,.tail 4)]
def s593 : Node := (n0 [73,Pv,Pah,Pav,Pcm] 73 48768)
def p593 : Plan := .jump 612366630 3 [PaB,Pc,PO,PD,PI,Pb,Pi,Pd,Pj,PcE,Pe,Pam,Paf,PbZ,Pg,Ph,PE,Pl,PaR,114375223,PaH,PaQ,455678701,Pq] [((n0 [Pah,Pc,Pd,Pj,PcE,Pam,PE] 151 Pdd),.tail 3),((n0 [73,Pd,Pj,PcE,Pam,PaH,Pq] 157 Pdd),.tail 3),((n0 [73,Pd,Pj,PcE,Pam,Pl,PaH] 154 Pdd),.tail 2),((n0 [73,Pah,Pd,Pj,PcE,Pam,Pq] 144 Pdd),.tail 3),((n0 [Pcm,Pd,Pj,Pam,Ph,114375223] 140 Pdd),.tail 2)]
def s594 : Node := (n1 [73,Pk,Pv,Pah,Pav] 66 25742)
def p594 : Plan := .next 3 [(28031,.jump Pdu 1 [Pc,PD,PI,Pb,Pi,Pd,1793983,Pj,Pe,Paf,14239747,14351863,Pg,28703743,PA,Ph,56958991] []),(Pcm,.exit),(PaB,.exit),(PcA,.tail 3),(Pc,.tail 3),(PO,.tail 2)]
def s595 : Node := (n1 [61,73,Pk,Px,Pv,Pah] 65 24482)
def p595 : Plan := .next 7 [(Pav,.exit),(26717,.tail 7),(28031,.jump 12561972 1 [Pap,Pbk,PaD,Pc,PD,PJ,PI,Pb,Pi,Pd,Pf,1793983,Pj,3810181,Pe,Pt,Paf] []),(Pap,.next 6 [(Pcm,.jump 1048446 1 [Pc,PO,PD,PI,Pb] []),(Pbk,.tail 6),(PcA,.tail 4),(PcK,.tail 4),(Pc,.tail 3),(PO,.tail 2)]),(Pcm,.tail 3),(Pbk,.tail 2),(PcA,.tail 3),(PcK,.tail 2),(PaD,.tail 2),(Pc,.tail 2)]
def s596 : Node := (n1 [73,Pk,Pv,Paa,Pav] 65 25742)
def p596 : Plan := .next 5 [(28031,.jump 524220 1 [PaB,PH,Pc,PD,PW] []),(Pcm,.jump 391710 1 [PaB,PH,Pc,PO,PD] []),(PaB,.tail 5),(PcA,.tail 2),(PH,.tail 2)]
def s597 : Node := (n0 [Pk,Px,Pv,Paa,26717] 65 26718)
def p597 : Plan := .jump 391710 1 [Pbk,PH,106867,Pc,PD] []
def s598 : Node := (n0 [61,Pk,Px,Pv,Paa,28031] 71 28032)
def p598 : Plan := .jump 262110 1 [Pap,Pbk,PH,PaD,Pc] []
def s599 : Node := (n1 [73,Pk,Px,Pv,Paa,Pap] 73 31232)
def p599 : Plan := .next 4 [(Pcm,.tail 3),(Pbk,.tail 3),(PcA,.tail 4),(PcK,.tail 3),(PH,.tail 4)]
def s600 : Node := (n1 [61,Pk,Px,Pw,Pah] 59 24482)
def p600 : Plan := .tail 5
def s601 : Node := (n1 [Pk,Pw,Paa,Pav] 59 25742)
def p601 : Plan := .tail 4
def s602 : Node := (n1 [61,73,Pk,Px,Pah] 52 24482)
def p602 : Plan := .tail 4
def s603 : Node := (n0 [73,191,421,PG,15607,Pc] 75 Pcb)
def p603 : Plan := .next 7 [(3448831,.tail 7),(3933823,.tail 3),(Pe,.next 5 [(9114487,.tail 5),(PM,.tail 5),(Ph,.tail 3),(PE,.tail 2)]),(9114487,.tail 2),(PM,.tail 2)]
def s604 : Node := (n0 [421,PG,15607,223087] 62 223088)
def p604 : Plan := .tail 6
def s605 : Node := (n0 [191,PG,15607,245863] 61 245864)
def p605 : Plan := .tail 6
def s606 : Node := (n0 [73,191,421,PG,499423] 63 499424)
def p606 : Plan := .tail 7
def s607 : Node := (n0 [73,191,421,PG,15607,Pb] 77 PaO)
def p607 : Plan := .tail 6
def s608 : Node := (n0 [73,191,1951,PG,53887] 62 53888)
def p608 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c0 : PLift (validate [] 1 s0 p0=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c1 : PLift (validate [s0] 2 s1 p1=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c2 : PLift (validate [] 2 s2 p2=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c3 : PLift (validate [s1,s2] 2 s3 p3=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c4 : PLift (validate [] 2 s4 p4=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c5 : PLift (validate [] 2 s5 p5=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c6 : PLift (validate [] 1 s6 p6=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c7 : PLift (validate [s3,s4,s5,s6] 2 s7 p7=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c8 : PLift (validate [] 2 s8 p8=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c9 : PLift (validate [s7,s8] 2 s9 p9=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c10 : PLift (validate [] 1 s10 p10=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c11 : PLift (validate [s10] 2 s11 p11=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c12 : PLift (validate [s11] 2 s12 p12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c13 : PLift (validate [] 1 s13 p13=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c14 : PLift (validate [s13] 2 s14 p14=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c15 : PLift (validate [] 1 s15 p15=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c16 : PLift (validate [s12,s14,s15] 2 s16 p16=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c17 : PLift (validate [] 1 s17 p17=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c18 : PLift (validate [] 1 s18 p18=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c19 : PLift (validate [s9,s16,s17,s18] 2 s19 p19=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c20 : PLift (validate [] 1 s20 p20=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c21 : PLift (validate [] 1 s21 p21=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c22 : PLift (validate [s20,s21] 2 s22 p22=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c23 : PLift (validate [] 1 s23 p23=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c24 : PLift (validate [s19,s22,s23] 2 s24 p24=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c25 : PLift (validate [s24] 2 s25 p25=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c26 : PLift (validate [] 1 s26 p26=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c27 : PLift (validate [] 1 s27 p27=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c28 : PLift (validate [s26,s27] 2 s28 p28=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c29 : PLift (validate [] 2 s29 p29=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c30 : PLift (validate [] 1 s30 p30=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c31 : PLift (validate [] 1 s31 p31=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c32 : PLift (validate [s28,s29,s30,s31] 2 s32 p32=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c33 : PLift (validate [] 2 s33 p33=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c34 : PLift (validate [] 1 s34 p34=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c35 : PLift (validate [] 1 s35 p35=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c36 : PLift (validate [s33,s34,s35] 2 s36 p36=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c37 : PLift (validate [] 2 s37 p37=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c38 : PLift (validate [s37] 2 s38 p38=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c39 : PLift (validate [s38] 2 s39 p39=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c40 : PLift (validate [s39] 2 s40 p40=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c41 : PLift (validate [] 2 s41 p41=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c42 : PLift (validate [s32,s36,s40,s41] 2 s42 p42=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c43 : PLift (validate [s25,s42] 2 s43 p43=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c44 : PLift (validate [] 1 s44 p44=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c45 : PLift (validate [s44] 2 s45 p45=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c46 : PLift (validate [] 2 s46 p46=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c47 : PLift (validate [s45,s46] 2 s47 p47=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c48 : PLift (validate [s47] 2 s48 p48=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c49 : PLift (validate [s48] 2 s49 p49=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c50 : PLift (validate [] 2 s50 p50=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c51 : PLift (validate [s50] 2 s51 p51=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c52 : PLift (validate [] 2 s52 p52=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c53 : PLift (validate [s52] 2 s53 p53=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c54 : PLift (validate [s51,s53] 2 s54 p54=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c55 : PLift (validate [] 1 s55 p55=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c56 : PLift (validate [] 1 s56 p56=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c57 : PLift (validate [s55,s56] 2 s57 p57=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c58 : PLift (validate [] 1 s58 p58=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c59 : PLift (validate [s49,s54,s57,s58] 2 s59 p59=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c60 : PLift (validate [] 2 s60 p60=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c61 : PLift (validate [s60] 2 s61 p61=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c62 : PLift (validate [] 1 s62 p62=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c63 : PLift (validate [s61,s62] 2 s63 p63=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c64 : PLift (validate [] 1 s64 p64=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c65 : PLift (validate [s64] 2 s65 p65=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c66 : PLift (validate [s65] 2 s66 p66=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c67 : PLift (validate [s63,s66] 2 s67 p67=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c68 : PLift (validate [s67] 2 s68 p68=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c69 : PLift (validate [] 4 s69 p69=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c70 : PLift (validate [s69] 2 s70 p70=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c71 : PLift (validate [] 2 s71 p71=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c72 : PLift (validate [s70,s71] 2 s72 p72=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c73 : PLift (validate [s43,s59,s68,s72] 2 s73 p73=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c74 : PLift (validate [] 3 s74 p74=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c75 : PLift (validate [s74] 2 s75 p75=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c76 : PLift (validate [s75] 2 s76 p76=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c77 : PLift (validate [] 2 s77 p77=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c78 : PLift (validate [s76,s77] 2 s78 p78=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c79 : PLift (validate [s78] 2 s79 p79=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c80 : PLift (validate [s79] 2 s80 p80=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c81 : PLift (validate [] 1 s81 p81=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c82 : PLift (validate [s81] 2 s82 p82=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c83 : PLift (validate [s80,s82] 2 s83 p83=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c84 : PLift (validate [] 1 s84 p84=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c85 : PLift (validate [s84] 2 s85 p85=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c86 : PLift (validate [s85] 2 s86 p86=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c87 : PLift (validate [s86] 2 s87 p87=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c88 : PLift (validate [s87] 2 s88 p88=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c89 : PLift (validate [] 1 s89 p89=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c90 : PLift (validate [] 1 s90 p90=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c91 : PLift (validate [s88,s89,s90] 2 s91 p91=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c92 : PLift (validate [] 2 s92 p92=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c93 : PLift (validate [s73,s83,s91,s92] 2 s93 p93=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c94 : PLift (validate [] 3 s94 p94=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c95 : PLift (validate [] 2 s95 p95=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c96 : PLift (validate [s94,s95] 2 s96 p96=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c97 : PLift (validate [s96] 2 s97 p97=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c98 : PLift (validate [s97] 2 s98 p98=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c99 : PLift (validate [] 2 s99 p99=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c100 : PLift (validate [s99] 2 s100 p100=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c101 : PLift (validate [s100] 2 s101 p101=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c102 : PLift (validate [s101] 2 s102 p102=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c103 : PLift (validate [s102] 2 s103 p103=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c104 : PLift (validate [s103] 2 s104 p104=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c105 : PLift (validate [s98,s104] 2 s105 p105=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c106 : PLift (validate [s105] 2 s106 p106=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c107 : PLift (validate [] 4 s107 p107=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c108 : PLift (validate [s107] 2 s108 p108=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c109 : PLift (validate [s108] 2 s109 p109=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c110 : PLift (validate [s106,s109] 2 s110 p110=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c111 : PLift (validate [] 2 s111 p111=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c112 : PLift (validate [s111] 2 s112 p112=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c113 : PLift (validate [s112] 2 s113 p113=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c114 : PLift (validate [] 2 s114 p114=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c115 : PLift (validate [s114] 2 s115 p115=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c116 : PLift (validate [s115] 2 s116 p116=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c117 : PLift (validate [s113,s116] 2 s117 p117=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c118 : PLift (validate [s117] 2 s118 p118=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c119 : PLift (validate [s118] 2 s119 p119=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c120 : PLift (validate [] 1 s120 p120=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c121 : PLift (validate [s119,s120] 2 s121 p121=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c122 : PLift (validate [s121] 2 s122 p122=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c123 : PLift (validate [] 2 s123 p123=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c124 : PLift (validate [s122,s123] 2 s124 p124=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c125 : PLift (validate [] 2 s125 p125=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c126 : PLift (validate [] 1 s126 p126=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c127 : PLift (validate [s125,s126] 2 s127 p127=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c128 : PLift (validate [s127] 2 s128 p128=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c129 : PLift (validate [] 2 s129 p129=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c130 : PLift (validate [] 1 s130 p130=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c131 : PLift (validate [s128,s129,s130] 2 s131 p131=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c132 : PLift (validate [s131] 2 s132 p132=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c133 : PLift (validate [s132] 2 s133 p133=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c134 : PLift (validate [] 2 s134 p134=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c135 : PLift (validate [] 1 s135 p135=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c136 : PLift (validate [s133,s134,s135] 2 s136 p136=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c137 : PLift (validate [s136] 2 s137 p137=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c138 : PLift (validate [] 2 s138 p138=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c139 : PLift (validate [s138] 2 s139 p139=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c140 : PLift (validate [] 3 s140 p140=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c141 : PLift (validate [s139,s140] 2 s141 p141=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c142 : PLift (validate [s141] 2 s142 p142=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c143 : PLift (validate [s142] 2 s143 p143=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c144 : PLift (validate [] 1 s144 p144=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c145 : PLift (validate [s144] 2 s145 p145=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c146 : PLift (validate [s145] 2 s146 p146=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c147 : PLift (validate [s146] 2 s147 p147=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c148 : PLift (validate [s147] 4 s148 p148=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c149 : PLift (validate [s143,s148] 2 s149 p149=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c150 : PLift (validate [s93,s110,s124,s137,s149] 2 s150 p150=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c151 : PLift (validate [] 1 s151 p151=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c152 : PLift (validate [] 1 s152 p152=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c153 : PLift (validate [s151,s152] 2 s153 p153=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c154 : PLift (validate [] 1 s154 p154=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c155 : PLift (validate [s154] 2 s155 p155=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c156 : PLift (validate [s153,s155] 2 s156 p156=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c157 : PLift (validate [] 2 s157 p157=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c158 : PLift (validate [s157] 2 s158 p158=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c159 : PLift (validate [s156,s158] 2 s159 p159=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c160 : PLift (validate [s159] 2 s160 p160=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c161 : PLift (validate [s160] 2 s161 p161=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c162 : PLift (validate [s161] 2 s162 p162=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c163 : PLift (validate [s162] 2 s163 p163=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c164 : PLift (validate [s163] 2 s164 p164=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c165 : PLift (validate [s164] 2 s165 p165=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c166 : PLift (validate [] 2 s166 p166=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c167 : PLift (validate [] 1 s167 p167=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c168 : PLift (validate [s166,s167] 2 s168 p168=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c169 : PLift (validate [] 1 s169 p169=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c170 : PLift (validate [s169] 2 s170 p170=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c171 : PLift (validate [] 3 s171 p171=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c172 : PLift (validate [s168,s170,s171] 2 s172 p172=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c173 : PLift (validate [s165,s172] 2 s173 p173=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c174 : PLift (validate [] 2 s174 p174=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c175 : PLift (validate [s174] 2 s175 p175=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c176 : PLift (validate [] 3 s176 p176=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c177 : PLift (validate [s173,s175,s176] 3 s177 p177=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c178 : PLift (validate [] 4 s178 p178=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c179 : PLift (validate [s178] 2 s179 p179=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c180 : PLift (validate [s179] 2 s180 p180=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c181 : PLift (validate [s180] 2 s181 p181=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c182 : PLift (validate [] 1 s182 p182=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c183 : PLift (validate [s182] 2 s183 p183=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c184 : PLift (validate [s181,s183] 2 s184 p184=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c185 : PLift (validate [s184] 2 s185 p185=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c186 : PLift (validate [] 2 s186 p186=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c187 : PLift (validate [s186] 2 s187 p187=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c188 : PLift (validate [s187] 5 s188 p188=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c189 : PLift (validate [] 3 s189 p189=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c190 : PLift (validate [s189] 2 s190 p190=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c191 : PLift (validate [s190] 2 s191 p191=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c192 : PLift (validate [s191] 2 s192 p192=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c193 : PLift (validate [s192] 2 s193 p193=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c194 : PLift (validate [s188,s193] 2 s194 p194=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c195 : PLift (validate [] 2 s195 p195=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c196 : PLift (validate [s185,s194,s195] 2 s196 p196=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c197 : PLift (validate [] 3 s197 p197=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c198 : PLift (validate [] 3 s198 p198=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c199 : PLift (validate [s150,s177,s196,s197,s198] 2 s199 p199=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c200 : PLift (validate [] 1 s200 p200=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c201 : PLift (validate [s200] 2 s201 p201=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c202 : PLift (validate [s201] 2 s202 p202=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c203 : PLift (validate [s202] 2 s203 p203=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c204 : PLift (validate [s203] 3 s204 p204=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c205 : PLift (validate [s204] 2 s205 p205=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c206 : PLift (validate [] 2 s206 p206=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c207 : PLift (validate [s205,s206] 2 s207 p207=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c208 : PLift (validate [] 2 s208 p208=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c209 : PLift (validate [s208] 2 s209 p209=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c210 : PLift (validate [s209] 2 s210 p210=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c211 : PLift (validate [] 4 s211 p211=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c212 : PLift (validate [s207,s210,s211] 3 s212 p212=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c213 : PLift (validate [] 5 s213 p213=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c214 : PLift (validate [s213] 2 s214 p214=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c215 : PLift (validate [s212,s214] 2 s215 p215=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c216 : PLift (validate [] 2 s216 p216=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c217 : PLift (validate [s216] 2 s217 p217=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c218 : PLift (validate [s217] 2 s218 p218=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c219 : PLift (validate [s218] 2 s219 p219=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c220 : PLift (validate [s219] 3 s220 p220=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c221 : PLift (validate [s215,s220] 2 s221 p221=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c222 : PLift (validate [] 3 s222 p222=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c223 : PLift (validate [s222] 2 s223 p223=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c224 : PLift (validate [s223] 2 s224 p224=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c225 : PLift (validate [s221,s224] 2 s225 p225=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c226 : PLift (validate [] 3 s226 p226=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c227 : PLift (validate [s225,s226] 2 s227 p227=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c228 : PLift (validate [] 2 s228 p228=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c229 : PLift (validate [s228] 2 s229 p229=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c230 : PLift (validate [s229] 2 s230 p230=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c231 : PLift (validate [] 2 s231 p231=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c232 : PLift (validate [s230,s231] 2 s232 p232=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c233 : PLift (validate [s232] 2 s233 p233=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c234 : PLift (validate [s233] 2 s234 p234=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c235 : PLift (validate [] 2 s235 p235=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c236 : PLift (validate [s235] 2 s236 p236=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c237 : PLift (validate [] 2 s237 p237=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c238 : PLift (validate [s234,s236,s237] 2 s238 p238=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c239 : PLift (validate [] 2 s239 p239=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c240 : PLift (validate [s239] 2 s240 p240=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c241 : PLift (validate [s238,s240] 2 s241 p241=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c242 : PLift (validate [] 2 s242 p242=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c243 : PLift (validate [s241,s242] 2 s243 p243=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c244 : PLift (validate [] 2 s244 p244=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c245 : PLift (validate [s244] 2 s245 p245=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c246 : PLift (validate [s245] 2 s246 p246=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c247 : PLift (validate [s243,s246] 2 s247 p247=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c248 : PLift (validate [] 3 s248 p248=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c249 : PLift (validate [s247,s248] 4 s249 p249=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c250 : PLift (validate [] 3 s250 p250=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c251 : PLift (validate [] 1 s251 p251=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c252 : PLift (validate [] 2 s252 p252=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c253 : PLift (validate [] 2 s253 p253=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c254 : PLift (validate [s253] 2 s254 p254=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c255 : PLift (validate [s254] 2 s255 p255=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c256 : PLift (validate [s255] 2 s256 p256=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c257 : PLift (validate [] 1 s257 p257=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c258 : PLift (validate [] 4 s258 p258=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c259 : PLift (validate [s258] 2 s259 p259=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c260 : PLift (validate [s259] 2 s260 p260=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c261 : PLift (validate [] 1 s261 p261=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c262 : PLift (validate [] 4 s262 p262=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c263 : PLift (validate [] 1 s263 p263=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c264 : PLift (validate [s263] 2 s264 p264=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c265 : PLift (validate [] 1 s265 p265=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c266 : PLift (validate [s264,s265] 2 s266 p266=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c267 : PLift (validate [s266] 2 s267 p267=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c268 : PLift (validate [s267] 2 s268 p268=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c269 : PLift (validate [] 1 s269 p269=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c270 : PLift (validate [s269] 2 s270 p270=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c271 : PLift (validate [] 1 s271 p271=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c272 : PLift (validate [s270,s271] 2 s272 p272=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c273 : PLift (validate [] 3 s273 p273=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c274 : PLift (validate [] 2 s274 p274=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c275 : PLift (validate [] 2 s275 p275=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c276 : PLift (validate [s268,s272,s273,s274,s275] 2 s276 p276=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c277 : PLift (validate [] 1 s277 p277=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c278 : PLift (validate [s277] 2 s278 p278=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c279 : PLift (validate [] 1 s279 p279=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c280 : PLift (validate [s278,s279] 2 s280 p280=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c281 : PLift (validate [] 3 s281 p281=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c282 : PLift (validate [s280,s281] 2 s282 p282=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c283 : PLift (validate [] 3 s283 p283=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c284 : PLift (validate [] 1 s284 p284=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c285 : PLift (validate [s283,s284] 2 s285 p285=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c286 : PLift (validate [] 2 s286 p286=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c287 : PLift (validate [s286] 2 s287 p287=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c288 : PLift (validate [s285,s287] 2 s288 p288=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c289 : PLift (validate [] 2 s289 p289=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c290 : PLift (validate [s289] 2 s290 p290=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c291 : PLift (validate [s290] 2 s291 p291=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c292 : PLift (validate [] 1 s292 p292=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c293 : PLift (validate [s292] 2 s293 p293=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c294 : PLift (validate [] 1 s294 p294=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c295 : PLift (validate [s276,s282,s288,s291,s293,s294] 2 s295 p295=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c296 : PLift (validate [] 1 s296 p296=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c297 : PLift (validate [s296] 2 s297 p297=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c298 : PLift (validate [s297] 2 s298 p298=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c299 : PLift (validate [s298] 2 s299 p299=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c300 : PLift (validate [] 4 s300 p300=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c301 : PLift (validate [s299,s300] 2 s301 p301=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c302 : PLift (validate [] 2 s302 p302=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c303 : PLift (validate [s301,s302] 2 s303 p303=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c304 : PLift (validate [s303] 2 s304 p304=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c305 : PLift (validate [] 2 s305 p305=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c306 : PLift (validate [s305] 2 s306 p306=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c307 : PLift (validate [s295,s304,s306] 2 s307 p307=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c308 : PLift (validate [] 3 s308 p308=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c309 : PLift (validate [s308] 2 s309 p309=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c310 : PLift (validate [s307,s309] 2 s310 p310=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c311 : PLift (validate [] 5 s311 p311=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c312 : PLift (validate [s310,s311] 2 s312 p312=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c313 : PLift (validate [] 1 s313 p313=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c314 : PLift (validate [s313] 2 s314 p314=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c315 : PLift (validate [s314] 2 s315 p315=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c316 : PLift (validate [s315] 2 s316 p316=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c317 : PLift (validate [s316] 2 s317 p317=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c318 : PLift (validate [s317] 2 s318 p318=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c319 : PLift (validate [s318] 2 s319 p319=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c320 : PLift (validate [s319] 4 s320 p320=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c321 : PLift (validate [s320] 2 s321 p321=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c322 : PLift (validate [] 2 s322 p322=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c323 : PLift (validate [s322] 2 s323 p323=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c324 : PLift (validate [s323] 2 s324 p324=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c325 : PLift (validate [] 4 s325 p325=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c326 : PLift (validate [s324,s325] 2 s326 p326=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c327 : PLift (validate [s321,s326] 3 s327 p327=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c328 : PLift (validate [] 2 s328 p328=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c329 : PLift (validate [] 1 s329 p329=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c330 : PLift (validate [] 1 s330 p330=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c331 : PLift (validate [] 1 s331 p331=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c332 : PLift (validate [] 1 s332 p332=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c333 : PLift (validate [] 1 s333 p333=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c334 : PLift (validate [] 1 s334 p334=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c335 : PLift (validate [] 1 s335 p335=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c336 : PLift (validate [] 1 s336 p336=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c337 : PLift (validate [] 1 s337 p337=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c338 : PLift (validate [] 1 s338 p338=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c339 : PLift (validate [] 1 s339 p339=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c340 : PLift (validate [] 1 s340 p340=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c341 : PLift (validate [] 1 s341 p341=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c342 : PLift (validate [] 1 s342 p342=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c343 : PLift (validate [] 1 s343 p343=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c344 : PLift (validate [s332,s333,s334,s335,s336,s337,s338,s339,s340,s341,s342,s343] 2 s344 p344=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c345 : PLift (validate [] 3 s345 p345=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c346 : PLift (validate [s345] 3 s346 p346=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c347 : PLift (validate [s346] 3 s347 p347=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c348 : PLift (validate [] 3 s348 p348=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c349 : PLift (validate [s348] 2 s349 p349=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c350 : PLift (validate [] 2 s350 p350=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c351 : PLift (validate [s347,s349,s350] 3 s351 p351=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c352 : PLift (validate [] 1 s352 p352=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c353 : PLift (validate [] 1 s353 p353=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c354 : PLift (validate [] 1 s354 p354=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c355 : PLift (validate [s352,s353,s354] 2 s355 p355=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c356 : PLift (validate [] 2 s356 p356=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c357 : PLift (validate [] 1 s357 p357=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c358 : PLift (validate [] 1 s358 p358=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c359 : PLift (validate [s356,s357,s358] 2 s359 p359=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c360 : PLift (validate [] 2 s360 p360=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c361 : PLift (validate [s360] 2 s361 p361=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c362 : PLift (validate [s359,s361] 2 s362 p362=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c363 : PLift (validate [] 2 s363 p363=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c364 : PLift (validate [] 2 s364 p364=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c365 : PLift (validate [s363,s364] 2 s365 p365=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c366 : PLift (validate [] 1 s366 p366=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c367 : PLift (validate [s366] 2 s367 p367=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c368 : PLift (validate [s367] 2 s368 p368=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c369 : PLift (validate [s362,s365,s368] 2 s369 p369=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c370 : PLift (validate [] 1 s370 p370=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c371 : PLift (validate [s370] 2 s371 p371=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c372 : PLift (validate [s371] 2 s372 p372=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c373 : PLift (validate [s372] 3 s373 p373=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c374 : PLift (validate [s373] 2 s374 p374=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c375 : PLift (validate [] 2 s375 p375=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c376 : PLift (validate [s375] 2 s376 p376=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c377 : PLift (validate [] 1 s377 p377=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c378 : PLift (validate [] 1 s378 p378=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c379 : PLift (validate [] 1 s379 p379=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c380 : PLift (validate [s369,s374,s376,s377,s378,s379] 2 s380 p380=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c381 : PLift (validate [] 1 s381 p381=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c382 : PLift (validate [s381] 2 s382 p382=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c383 : PLift (validate [] 2 s383 p383=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c384 : PLift (validate [s382,s383] 2 s384 p384=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c385 : PLift (validate [] 2 s385 p385=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c386 : PLift (validate [] 1 s386 p386=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c387 : PLift (validate [s384,s385,s386] 2 s387 p387=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c388 : PLift (validate [] 1 s388 p388=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c389 : PLift (validate [s388] 2 s389 p389=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c390 : PLift (validate [s389] 2 s390 p390=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c391 : PLift (validate [] 2 s391 p391=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c392 : PLift (validate [s390,s391] 2 s392 p392=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c393 : PLift (validate [s392] 2 s393 p393=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c394 : PLift (validate [] 2 s394 p394=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c395 : PLift (validate [s394] 2 s395 p395=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c396 : PLift (validate [] 1 s396 p396=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c397 : PLift (validate [] 1 s397 p397=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c398 : PLift (validate [s380,s387,s393,s395,s396,s397] 2 s398 p398=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c399 : PLift (validate [s398] 2 s399 p399=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c400 : PLift (validate [] 2 s400 p400=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c401 : PLift (validate [s400] 2 s401 p401=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c402 : PLift (validate [s401] 2 s402 p402=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c403 : PLift (validate [] 1 s403 p403=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c404 : PLift (validate [s402,s403] 2 s404 p404=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c405 : PLift (validate [] 1 s405 p405=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c406 : PLift (validate [s404,s405] 2 s406 p406=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c407 : PLift (validate [] 1 s407 p407=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c408 : PLift (validate [s407] 2 s408 p408=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c409 : PLift (validate [] 2 s409 p409=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c410 : PLift (validate [s406,s408,s409] 2 s410 p410=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c411 : PLift (validate [s410] 2 s411 p411=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c412 : PLift (validate [] 2 s412 p412=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c413 : PLift (validate [s399,s411,s412] 2 s413 p413=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c414 : PLift (validate [] 2 s414 p414=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c415 : PLift (validate [s414] 2 s415 p415=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c416 : PLift (validate [] 1 s416 p416=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c417 : PLift (validate [s416] 2 s417 p417=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c418 : PLift (validate [s415,s417] 2 s418 p418=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c419 : PLift (validate [] 2 s419 p419=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c420 : PLift (validate [s418,s419] 2 s420 p420=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c421 : PLift (validate [] 2 s421 p421=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c422 : PLift (validate [s420,s421] 2 s422 p422=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c423 : PLift (validate [s422] 2 s423 p423=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c424 : PLift (validate [s423] 2 s424 p424=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c425 : PLift (validate [s424] 2 s425 p425=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c426 : PLift (validate [s413,s425] 2 s426 p426=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c427 : PLift (validate [s426] 2 s427 p427=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c428 : PLift (validate [s427] 2 s428 p428=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c429 : PLift (validate [] 2 s429 p429=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c430 : PLift (validate [] 1 s430 p430=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c431 : PLift (validate [s429,s430] 2 s431 p431=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c432 : PLift (validate [s428,s431] 2 s432 p432=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c433 : PLift (validate [s432] 2 s433 p433=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c434 : PLift (validate [] 1 s434 p434=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c435 : PLift (validate [] 1 s435 p435=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c436 : PLift (validate [] 1 s436 p436=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c437 : PLift (validate [s434,s435,s436] 2 s437 p437=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c438 : PLift (validate [] 1 s438 p438=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c439 : PLift (validate [] 1 s439 p439=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c440 : PLift (validate [s433,s437,s438,s439] 3 s440 p440=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c441 : PLift (validate [s440] 2 s441 p441=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c442 : PLift (validate [] 1 s442 p442=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c443 : PLift (validate [] 1 s443 p443=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c444 : PLift (validate [] 1 s444 p444=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c445 : PLift (validate [] 1 s445 p445=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c446 : PLift (validate [] 1 s446 p446=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c447 : PLift (validate [] 1 s447 p447=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c448 : PLift (validate [] 1 s448 p448=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c449 : PLift (validate [s442,s443,s444,s445,s446,s447,s448] 2 s449 p449=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c450 : PLift (validate [] 2 s450 p450=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c451 : PLift (validate [s450] 2 s451 p451=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c452 : PLift (validate [s451] 2 s452 p452=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c453 : PLift (validate [s452] 2 s453 p453=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c454 : PLift (validate [s453] 3 s454 p454=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c455 : PLift (validate [] 1 s455 p455=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c456 : PLift (validate [] 1 s456 p456=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c457 : PLift (validate [] 1 s457 p457=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c458 : PLift (validate [] 1 s458 p458=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c459 : PLift (validate [] 1 s459 p459=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c460 : PLift (validate [s455,s456,s457,s458,s459] 2 s460 p460=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c461 : PLift (validate [] 1 s461 p461=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c462 : PLift (validate [s461] 2 s462 p462=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c463 : PLift (validate [] 2 s463 p463=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c464 : PLift (validate [s449,s454,s460,s462,s463] 2 s464 p464=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c465 : PLift (validate [] 2 s465 p465=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c466 : PLift (validate [] 3 s466 p466=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c467 : PLift (validate [] 1 s467 p467=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c468 : PLift (validate [s465,s466,s467] 3 s468 p468=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c469 : PLift (validate [] 2 s469 p469=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c470 : PLift (validate [s464,s468,s469] 2 s470 p470=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c471 : PLift (validate [] 1 s471 p471=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c472 : PLift (validate [s471] 2 s472 p472=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c473 : PLift (validate [] 1 s473 p473=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c474 : PLift (validate [s472,s473] 2 s474 p474=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c475 : PLift (validate [s474] 2 s475 p475=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c476 : PLift (validate [] 1 s476 p476=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c477 : PLift (validate [s476] 2 s477 p477=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c478 : PLift (validate [s477] 2 s478 p478=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c479 : PLift (validate [s475,s478] 2 s479 p479=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c480 : PLift (validate [] 2 s480 p480=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c481 : PLift (validate [s480] 2 s481 p481=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c482 : PLift (validate [] 4 s482 p482=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c483 : PLift (validate [s482] 2 s483 p483=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c484 : PLift (validate [s483] 2 s484 p484=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c485 : PLift (validate [s481,s484] 2 s485 p485=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c486 : PLift (validate [s485] 2 s486 p486=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c487 : PLift (validate [s479,s486] 2 s487 p487=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c488 : PLift (validate [] 3 s488 p488=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c489 : PLift (validate [s488] 2 s489 p489=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c490 : PLift (validate [] 1 s490 p490=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c491 : PLift (validate [s490] 2 s491 p491=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c492 : PLift (validate [] 1 s492 p492=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c493 : PLift (validate [s492] 2 s493 p493=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c494 : PLift (validate [s441,s470,s487,s489,s491,s493] 3 s494 p494=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c495 : PLift (validate [] 3 s495 p495=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c496 : PLift (validate [] 3 s496 p496=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c497 : PLift (validate [] 2 s497 p497=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c498 : PLift (validate [s494,s495,s496,s497] 2 s498 p498=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c499 : PLift (validate [] 2 s499 p499=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c500 : PLift (validate [s499] 2 s500 p500=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c501 : PLift (validate [] 1 s501 p501=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c502 : PLift (validate [s501] 2 s502 p502=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c503 : PLift (validate [s500,s502] 2 s503 p503=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c504 : PLift (validate [s503] 4 s504 p504=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c505 : PLift (validate [] 4 s505 p505=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c506 : PLift (validate [s504,s505] 3 s506 p506=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c507 : PLift (validate [s506] 3 s507 p507=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c508 : PLift (validate [] 2 s508 p508=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c509 : PLift (validate [s508] 2 s509 p509=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c510 : PLift (validate [] 2 s510 p510=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c511 : PLift (validate [s510] 2 s511 p511=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c512 : PLift (validate [s509,s511] 3 s512 p512=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c513 : PLift (validate [] 2 s513 p513=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c514 : PLift (validate [s507,s512,s513] 3 s514 p514=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c515 : PLift (validate [] 3 s515 p515=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c516 : PLift (validate [s514,s515] 2 s516 p516=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c517 : PLift (validate [] 1 s517 p517=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c518 : PLift (validate [] 1 s518 p518=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c519 : PLift (validate [] 1 s519 p519=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c520 : PLift (validate [s517,s518,s519] 2 s520 p520=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c521 : PLift (validate [] 2 s521 p521=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c522 : PLift (validate [] 1 s522 p522=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c523 : PLift (validate [] 1 s523 p523=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c524 : PLift (validate [] 1 s524 p524=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c525 : PLift (validate [] 1 s525 p525=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c526 : PLift (validate [] 1 s526 p526=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c527 : PLift (validate [] 1 s527 p527=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c528 : PLift (validate [] 1 s528 p528=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c529 : PLift (validate [] 1 s529 p529=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c530 : PLift (validate [] 1 s530 p530=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c531 : PLift (validate [s520,s521,s522,s523,s524,s525,s526,s527,s528,s529,s530] 2 s531 p531=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c532 : PLift (validate [] 4 s532 p532=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c533 : PLift (validate [s532] 3 s533 p533=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c534 : PLift (validate [s533] 4 s534 p534=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c535 : PLift (validate [s534] 3 s535 p535=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c536 : PLift (validate [] 1 s536 p536=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c537 : PLift (validate [] 1 s537 p537=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c538 : PLift (validate [] 1 s538 p538=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c539 : PLift (validate [] 1 s539 p539=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c540 : PLift (validate [] 1 s540 p540=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c541 : PLift (validate [s536,s537,s538,s539,s540] 2 s541 p541=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c542 : PLift (validate [] 4 s542 p542=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c543 : PLift (validate [s531,s535,s541,s542] 3 s543 p543=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c544 : PLift (validate [] 1 s544 p544=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c545 : PLift (validate [] 1 s545 p545=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c546 : PLift (validate [] 1 s546 p546=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c547 : PLift (validate [] 3 s547 p547=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c548 : PLift (validate [] 1 s548 p548=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c549 : PLift (validate [] 1 s549 p549=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c550 : PLift (validate [] 1 s550 p550=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c551 : PLift (validate [] 2 s551 p551=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c552 : PLift (validate [s551] 3 s552 p552=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c553 : PLift (validate [] 1 s553 p553=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c554 : PLift (validate [] 1 s554 p554=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c555 : PLift (validate [] 1 s555 p555=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c556 : PLift (validate [] 1 s556 p556=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c557 : PLift (validate [] 2 s557 p557=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c558 : PLift (validate [] 1 s558 p558=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c559 : PLift (validate [s557,s558] 2 s559 p559=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c560 : PLift (validate [] 3 s560 p560=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c561 : PLift (validate [s560] 2 s561 p561=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c562 : PLift (validate [s561] 3 s562 p562=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c563 : PLift (validate [s559,s562] 2 s563 p563=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c564 : PLift (validate [s563] 4 s564 p564=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c565 : PLift (validate [s564] 2 s565 p565=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c566 : PLift (validate [] 4 s566 p566=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c567 : PLift (validate [s566] 2 s567 p567=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c568 : PLift (validate [s565,s567] 2 s568 p568=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c569 : PLift (validate [s568] 3 s569 p569=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c570 : PLift (validate [] 1 s570 p570=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c571 : PLift (validate [] 1 s571 p571=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c572 : PLift (validate [] 1 s572 p572=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c573 : PLift (validate [] 1 s573 p573=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c574 : PLift (validate [s570,s571,s572,s573] 2 s574 p574=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c575 : PLift (validate [s569,s574] 2 s575 p575=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c576 : PLift (validate [] 2 s576 p576=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c577 : PLift (validate [s576] 3 s577 p577=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c578 : PLift (validate [] 2 s578 p578=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c579 : PLift (validate [s577,s578] 2 s579 p579=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c580 : PLift (validate [s579] 2 s580 p580=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c581 : PLift (validate [] 5 s581 p581=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c582 : PLift (validate [s581] 3 s582 p582=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c583 : PLift (validate [s580,s582] 2 s583 p583=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c584 : PLift (validate [s583] 5 s584 p584=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c585 : PLift (validate [s575,s584] 2 s585 p585=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c586 : PLift (validate [s585] 2 s586 p586=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c587 : PLift (validate [] 1 s587 p587=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c588 : PLift (validate [s587] 3 s588 p588=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c589 : PLift (validate [s588] 2 s589 p589=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c590 : PLift (validate [s589] 2 s590 p590=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c591 : PLift (validate [s586,s590] 2 s591 p591=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c592 : PLift (validate [] 6 s592 p592=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c593 : PLift (validate [] 2 s593 p593=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c594 : PLift (validate [s592,s593] 2 s594 p594=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c595 : PLift (validate [s594] 3 s595 p595=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c596 : PLift (validate [] 2 s596 p596=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c597 : PLift (validate [] 1 s597 p597=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c598 : PLift (validate [] 1 s598 p598=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c599 : PLift (validate [] 2 s599 p599=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c600 : PLift (validate [] 1 s600 p600=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c601 : PLift (validate [] 1 s601 p601=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c602 : PLift (validate [] 1 s602 p602=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c603 : PLift (validate [] 3 s603 p603=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c604 : PLift (validate [] 1 s604 p604=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c605 : PLift (validate [] 1 s605 p605=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c606 : PLift (validate [] 1 s606 p606=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c607 : PLift (validate [] 1 s607 p607=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def c608 : PLift (validate [] 1 s608 p608=true) := ⟨by decide +kernel⟩
def Dead (s : Node) : Prop := ∀ {a : ℕ}, 262≤a → ∀ U, ¬Realizes true a s U

def Known (ss : List Node) : Prop := ∀ s∈ss, Dead s

theorem kn : Known [] := fun _ h => (List.not_mem_nil h).elim

theorem addKnown {s : Node} {ss : List Node} (first : Dead s) (rest : Known ss) :
    Known (s::ss) := by
  intro n h
  rcases List.mem_cons.mp h with rfl|mem
  · exact first
  · exact rest n mem

theorem closePlan {s : Node} {ss : List Node} (k : ℕ) (p : Plan) (previous : Known ss)
    (ok : validate ss k s p=true) : Dead s := by
  intro a ha U real
  exact validate_sound ha ss (fun n hn => previous n hn ha) k ok real

theorem x0 : Dead s0 := closePlan 1 p0 kn c0.down
theorem x1 : Dead s1 := closePlan 2 p1 (addKnown x0 kn) c1.down
theorem x2 : Dead s2 := closePlan 2 p2 kn c2.down
theorem x3 : Dead s3 := closePlan 2 p3 (addKnown x1 (addKnown x2 kn)) c3.down
theorem x4 : Dead s4 := closePlan 2 p4 kn c4.down
theorem x5 : Dead s5 := closePlan 2 p5 kn c5.down
theorem x6 : Dead s6 := closePlan 1 p6 kn c6.down
theorem x7 : Dead s7 := closePlan 2 p7 (addKnown x3 (addKnown x4 (addKnown x5 (addKnown x6 kn)))) c7.down
theorem x8 : Dead s8 := closePlan 2 p8 kn c8.down
theorem x9 : Dead s9 := closePlan 2 p9 (addKnown x7 (addKnown x8 kn)) c9.down
theorem x10 : Dead s10 := closePlan 1 p10 kn c10.down
theorem x11 : Dead s11 := closePlan 2 p11 (addKnown x10 kn) c11.down
theorem x12 : Dead s12 := closePlan 2 p12 (addKnown x11 kn) c12.down
theorem x13 : Dead s13 := closePlan 1 p13 kn c13.down
theorem x14 : Dead s14 := closePlan 2 p14 (addKnown x13 kn) c14.down
theorem x15 : Dead s15 := closePlan 1 p15 kn c15.down
theorem x16 : Dead s16 := closePlan 2 p16 (addKnown x12 (addKnown x14 (addKnown x15 kn))) c16.down
theorem x17 : Dead s17 := closePlan 1 p17 kn c17.down
theorem x18 : Dead s18 := closePlan 1 p18 kn c18.down
theorem x19 : Dead s19 := closePlan 2 p19 (addKnown x9 (addKnown x16 (addKnown x17 (addKnown x18 kn)))) c19.down
theorem x20 : Dead s20 := closePlan 1 p20 kn c20.down
theorem x21 : Dead s21 := closePlan 1 p21 kn c21.down
theorem x22 : Dead s22 := closePlan 2 p22 (addKnown x20 (addKnown x21 kn)) c22.down
theorem x23 : Dead s23 := closePlan 1 p23 kn c23.down
theorem x24 : Dead s24 := closePlan 2 p24 (addKnown x19 (addKnown x22 (addKnown x23 kn))) c24.down
theorem x25 : Dead s25 := closePlan 2 p25 (addKnown x24 kn) c25.down
theorem x26 : Dead s26 := closePlan 1 p26 kn c26.down
theorem x27 : Dead s27 := closePlan 1 p27 kn c27.down
theorem x28 : Dead s28 := closePlan 2 p28 (addKnown x26 (addKnown x27 kn)) c28.down
theorem x29 : Dead s29 := closePlan 2 p29 kn c29.down
theorem x30 : Dead s30 := closePlan 1 p30 kn c30.down
theorem x31 : Dead s31 := closePlan 1 p31 kn c31.down
theorem x32 : Dead s32 := closePlan 2 p32 (addKnown x28 (addKnown x29 (addKnown x30 (addKnown x31 kn)))) c32.down
theorem x33 : Dead s33 := closePlan 2 p33 kn c33.down
theorem x34 : Dead s34 := closePlan 1 p34 kn c34.down
theorem x35 : Dead s35 := closePlan 1 p35 kn c35.down
theorem x36 : Dead s36 := closePlan 2 p36 (addKnown x33 (addKnown x34 (addKnown x35 kn))) c36.down
theorem x37 : Dead s37 := closePlan 2 p37 kn c37.down
theorem x38 : Dead s38 := closePlan 2 p38 (addKnown x37 kn) c38.down
theorem x39 : Dead s39 := closePlan 2 p39 (addKnown x38 kn) c39.down
theorem x40 : Dead s40 := closePlan 2 p40 (addKnown x39 kn) c40.down
theorem x41 : Dead s41 := closePlan 2 p41 kn c41.down
theorem x42 : Dead s42 := closePlan 2 p42 (addKnown x32 (addKnown x36 (addKnown x40 (addKnown x41 kn)))) c42.down
theorem x43 : Dead s43 := closePlan 2 p43 (addKnown x25 (addKnown x42 kn)) c43.down
theorem x44 : Dead s44 := closePlan 1 p44 kn c44.down
theorem x45 : Dead s45 := closePlan 2 p45 (addKnown x44 kn) c45.down
theorem x46 : Dead s46 := closePlan 2 p46 kn c46.down
theorem x47 : Dead s47 := closePlan 2 p47 (addKnown x45 (addKnown x46 kn)) c47.down
theorem x48 : Dead s48 := closePlan 2 p48 (addKnown x47 kn) c48.down
theorem x49 : Dead s49 := closePlan 2 p49 (addKnown x48 kn) c49.down
theorem x50 : Dead s50 := closePlan 2 p50 kn c50.down
theorem x51 : Dead s51 := closePlan 2 p51 (addKnown x50 kn) c51.down
theorem x52 : Dead s52 := closePlan 2 p52 kn c52.down
theorem x53 : Dead s53 := closePlan 2 p53 (addKnown x52 kn) c53.down
theorem x54 : Dead s54 := closePlan 2 p54 (addKnown x51 (addKnown x53 kn)) c54.down
theorem x55 : Dead s55 := closePlan 1 p55 kn c55.down
theorem x56 : Dead s56 := closePlan 1 p56 kn c56.down
theorem x57 : Dead s57 := closePlan 2 p57 (addKnown x55 (addKnown x56 kn)) c57.down
theorem x58 : Dead s58 := closePlan 1 p58 kn c58.down
theorem x59 : Dead s59 := closePlan 2 p59 (addKnown x49 (addKnown x54 (addKnown x57 (addKnown x58 kn)))) c59.down
theorem x60 : Dead s60 := closePlan 2 p60 kn c60.down
theorem x61 : Dead s61 := closePlan 2 p61 (addKnown x60 kn) c61.down
theorem x62 : Dead s62 := closePlan 1 p62 kn c62.down
theorem x63 : Dead s63 := closePlan 2 p63 (addKnown x61 (addKnown x62 kn)) c63.down
theorem x64 : Dead s64 := closePlan 1 p64 kn c64.down
theorem x65 : Dead s65 := closePlan 2 p65 (addKnown x64 kn) c65.down
theorem x66 : Dead s66 := closePlan 2 p66 (addKnown x65 kn) c66.down
theorem x67 : Dead s67 := closePlan 2 p67 (addKnown x63 (addKnown x66 kn)) c67.down
theorem x68 : Dead s68 := closePlan 2 p68 (addKnown x67 kn) c68.down
theorem x69 : Dead s69 := closePlan 4 p69 kn c69.down
theorem x70 : Dead s70 := closePlan 2 p70 (addKnown x69 kn) c70.down
theorem x71 : Dead s71 := closePlan 2 p71 kn c71.down
theorem x72 : Dead s72 := closePlan 2 p72 (addKnown x70 (addKnown x71 kn)) c72.down
theorem x73 : Dead s73 := closePlan 2 p73 (addKnown x43 (addKnown x59 (addKnown x68 (addKnown x72 kn)))) c73.down
theorem x74 : Dead s74 := closePlan 3 p74 kn c74.down
theorem x75 : Dead s75 := closePlan 2 p75 (addKnown x74 kn) c75.down
theorem x76 : Dead s76 := closePlan 2 p76 (addKnown x75 kn) c76.down
theorem x77 : Dead s77 := closePlan 2 p77 kn c77.down
theorem x78 : Dead s78 := closePlan 2 p78 (addKnown x76 (addKnown x77 kn)) c78.down
theorem x79 : Dead s79 := closePlan 2 p79 (addKnown x78 kn) c79.down
theorem x80 : Dead s80 := closePlan 2 p80 (addKnown x79 kn) c80.down
theorem x81 : Dead s81 := closePlan 1 p81 kn c81.down
theorem x82 : Dead s82 := closePlan 2 p82 (addKnown x81 kn) c82.down
theorem x83 : Dead s83 := closePlan 2 p83 (addKnown x80 (addKnown x82 kn)) c83.down
theorem x84 : Dead s84 := closePlan 1 p84 kn c84.down
theorem x85 : Dead s85 := closePlan 2 p85 (addKnown x84 kn) c85.down
theorem x86 : Dead s86 := closePlan 2 p86 (addKnown x85 kn) c86.down
theorem x87 : Dead s87 := closePlan 2 p87 (addKnown x86 kn) c87.down
theorem x88 : Dead s88 := closePlan 2 p88 (addKnown x87 kn) c88.down
theorem x89 : Dead s89 := closePlan 1 p89 kn c89.down
theorem x90 : Dead s90 := closePlan 1 p90 kn c90.down
theorem x91 : Dead s91 := closePlan 2 p91 (addKnown x88 (addKnown x89 (addKnown x90 kn))) c91.down
theorem x92 : Dead s92 := closePlan 2 p92 kn c92.down
theorem x93 : Dead s93 := closePlan 2 p93 (addKnown x73 (addKnown x83 (addKnown x91 (addKnown x92 kn)))) c93.down
theorem x94 : Dead s94 := closePlan 3 p94 kn c94.down
theorem x95 : Dead s95 := closePlan 2 p95 kn c95.down
theorem x96 : Dead s96 := closePlan 2 p96 (addKnown x94 (addKnown x95 kn)) c96.down
theorem x97 : Dead s97 := closePlan 2 p97 (addKnown x96 kn) c97.down
theorem x98 : Dead s98 := closePlan 2 p98 (addKnown x97 kn) c98.down
theorem x99 : Dead s99 := closePlan 2 p99 kn c99.down
theorem x100 : Dead s100 := closePlan 2 p100 (addKnown x99 kn) c100.down
theorem x101 : Dead s101 := closePlan 2 p101 (addKnown x100 kn) c101.down
theorem x102 : Dead s102 := closePlan 2 p102 (addKnown x101 kn) c102.down
theorem x103 : Dead s103 := closePlan 2 p103 (addKnown x102 kn) c103.down
theorem x104 : Dead s104 := closePlan 2 p104 (addKnown x103 kn) c104.down
theorem x105 : Dead s105 := closePlan 2 p105 (addKnown x98 (addKnown x104 kn)) c105.down
theorem x106 : Dead s106 := closePlan 2 p106 (addKnown x105 kn) c106.down
theorem x107 : Dead s107 := closePlan 4 p107 kn c107.down
theorem x108 : Dead s108 := closePlan 2 p108 (addKnown x107 kn) c108.down
theorem x109 : Dead s109 := closePlan 2 p109 (addKnown x108 kn) c109.down
theorem x110 : Dead s110 := closePlan 2 p110 (addKnown x106 (addKnown x109 kn)) c110.down
theorem x111 : Dead s111 := closePlan 2 p111 kn c111.down
theorem x112 : Dead s112 := closePlan 2 p112 (addKnown x111 kn) c112.down
theorem x113 : Dead s113 := closePlan 2 p113 (addKnown x112 kn) c113.down
theorem x114 : Dead s114 := closePlan 2 p114 kn c114.down
theorem x115 : Dead s115 := closePlan 2 p115 (addKnown x114 kn) c115.down
theorem x116 : Dead s116 := closePlan 2 p116 (addKnown x115 kn) c116.down
theorem x117 : Dead s117 := closePlan 2 p117 (addKnown x113 (addKnown x116 kn)) c117.down
theorem x118 : Dead s118 := closePlan 2 p118 (addKnown x117 kn) c118.down
theorem x119 : Dead s119 := closePlan 2 p119 (addKnown x118 kn) c119.down
theorem x120 : Dead s120 := closePlan 1 p120 kn c120.down
theorem x121 : Dead s121 := closePlan 2 p121 (addKnown x119 (addKnown x120 kn)) c121.down
theorem x122 : Dead s122 := closePlan 2 p122 (addKnown x121 kn) c122.down
theorem x123 : Dead s123 := closePlan 2 p123 kn c123.down
theorem x124 : Dead s124 := closePlan 2 p124 (addKnown x122 (addKnown x123 kn)) c124.down
theorem x125 : Dead s125 := closePlan 2 p125 kn c125.down
theorem x126 : Dead s126 := closePlan 1 p126 kn c126.down
theorem x127 : Dead s127 := closePlan 2 p127 (addKnown x125 (addKnown x126 kn)) c127.down
theorem x128 : Dead s128 := closePlan 2 p128 (addKnown x127 kn) c128.down
theorem x129 : Dead s129 := closePlan 2 p129 kn c129.down
theorem x130 : Dead s130 := closePlan 1 p130 kn c130.down
theorem x131 : Dead s131 := closePlan 2 p131 (addKnown x128 (addKnown x129 (addKnown x130 kn))) c131.down
theorem x132 : Dead s132 := closePlan 2 p132 (addKnown x131 kn) c132.down
theorem x133 : Dead s133 := closePlan 2 p133 (addKnown x132 kn) c133.down
theorem x134 : Dead s134 := closePlan 2 p134 kn c134.down
theorem x135 : Dead s135 := closePlan 1 p135 kn c135.down
theorem x136 : Dead s136 := closePlan 2 p136 (addKnown x133 (addKnown x134 (addKnown x135 kn))) c136.down
theorem x137 : Dead s137 := closePlan 2 p137 (addKnown x136 kn) c137.down
theorem x138 : Dead s138 := closePlan 2 p138 kn c138.down
theorem x139 : Dead s139 := closePlan 2 p139 (addKnown x138 kn) c139.down
theorem x140 : Dead s140 := closePlan 3 p140 kn c140.down
theorem x141 : Dead s141 := closePlan 2 p141 (addKnown x139 (addKnown x140 kn)) c141.down
theorem x142 : Dead s142 := closePlan 2 p142 (addKnown x141 kn) c142.down
theorem x143 : Dead s143 := closePlan 2 p143 (addKnown x142 kn) c143.down
theorem x144 : Dead s144 := closePlan 1 p144 kn c144.down
theorem x145 : Dead s145 := closePlan 2 p145 (addKnown x144 kn) c145.down
theorem x146 : Dead s146 := closePlan 2 p146 (addKnown x145 kn) c146.down
theorem x147 : Dead s147 := closePlan 2 p147 (addKnown x146 kn) c147.down
theorem x148 : Dead s148 := closePlan 4 p148 (addKnown x147 kn) c148.down
theorem x149 : Dead s149 := closePlan 2 p149 (addKnown x143 (addKnown x148 kn)) c149.down
theorem x150 : Dead s150 := closePlan 2 p150 (addKnown x93 (addKnown x110 (addKnown x124 (addKnown x137 (addKnown x149 kn))))) c150.down
theorem x151 : Dead s151 := closePlan 1 p151 kn c151.down
theorem x152 : Dead s152 := closePlan 1 p152 kn c152.down
theorem x153 : Dead s153 := closePlan 2 p153 (addKnown x151 (addKnown x152 kn)) c153.down
theorem x154 : Dead s154 := closePlan 1 p154 kn c154.down
theorem x155 : Dead s155 := closePlan 2 p155 (addKnown x154 kn) c155.down
theorem x156 : Dead s156 := closePlan 2 p156 (addKnown x153 (addKnown x155 kn)) c156.down
theorem x157 : Dead s157 := closePlan 2 p157 kn c157.down
theorem x158 : Dead s158 := closePlan 2 p158 (addKnown x157 kn) c158.down
theorem x159 : Dead s159 := closePlan 2 p159 (addKnown x156 (addKnown x158 kn)) c159.down
theorem x160 : Dead s160 := closePlan 2 p160 (addKnown x159 kn) c160.down
theorem x161 : Dead s161 := closePlan 2 p161 (addKnown x160 kn) c161.down
theorem x162 : Dead s162 := closePlan 2 p162 (addKnown x161 kn) c162.down
theorem x163 : Dead s163 := closePlan 2 p163 (addKnown x162 kn) c163.down
theorem x164 : Dead s164 := closePlan 2 p164 (addKnown x163 kn) c164.down
theorem x165 : Dead s165 := closePlan 2 p165 (addKnown x164 kn) c165.down
theorem x166 : Dead s166 := closePlan 2 p166 kn c166.down
theorem x167 : Dead s167 := closePlan 1 p167 kn c167.down
theorem x168 : Dead s168 := closePlan 2 p168 (addKnown x166 (addKnown x167 kn)) c168.down
theorem x169 : Dead s169 := closePlan 1 p169 kn c169.down
theorem x170 : Dead s170 := closePlan 2 p170 (addKnown x169 kn) c170.down
theorem x171 : Dead s171 := closePlan 3 p171 kn c171.down
theorem x172 : Dead s172 := closePlan 2 p172 (addKnown x168 (addKnown x170 (addKnown x171 kn))) c172.down
theorem x173 : Dead s173 := closePlan 2 p173 (addKnown x165 (addKnown x172 kn)) c173.down
theorem x174 : Dead s174 := closePlan 2 p174 kn c174.down
theorem x175 : Dead s175 := closePlan 2 p175 (addKnown x174 kn) c175.down
theorem x176 : Dead s176 := closePlan 3 p176 kn c176.down
theorem x177 : Dead s177 := closePlan 3 p177 (addKnown x173 (addKnown x175 (addKnown x176 kn))) c177.down
theorem x178 : Dead s178 := closePlan 4 p178 kn c178.down
theorem x179 : Dead s179 := closePlan 2 p179 (addKnown x178 kn) c179.down
theorem x180 : Dead s180 := closePlan 2 p180 (addKnown x179 kn) c180.down
theorem x181 : Dead s181 := closePlan 2 p181 (addKnown x180 kn) c181.down
theorem x182 : Dead s182 := closePlan 1 p182 kn c182.down
theorem x183 : Dead s183 := closePlan 2 p183 (addKnown x182 kn) c183.down
theorem x184 : Dead s184 := closePlan 2 p184 (addKnown x181 (addKnown x183 kn)) c184.down
theorem x185 : Dead s185 := closePlan 2 p185 (addKnown x184 kn) c185.down
theorem x186 : Dead s186 := closePlan 2 p186 kn c186.down
theorem x187 : Dead s187 := closePlan 2 p187 (addKnown x186 kn) c187.down
theorem x188 : Dead s188 := closePlan 5 p188 (addKnown x187 kn) c188.down
theorem x189 : Dead s189 := closePlan 3 p189 kn c189.down
theorem x190 : Dead s190 := closePlan 2 p190 (addKnown x189 kn) c190.down
theorem x191 : Dead s191 := closePlan 2 p191 (addKnown x190 kn) c191.down
theorem x192 : Dead s192 := closePlan 2 p192 (addKnown x191 kn) c192.down
theorem x193 : Dead s193 := closePlan 2 p193 (addKnown x192 kn) c193.down
theorem x194 : Dead s194 := closePlan 2 p194 (addKnown x188 (addKnown x193 kn)) c194.down
theorem x195 : Dead s195 := closePlan 2 p195 kn c195.down
theorem x196 : Dead s196 := closePlan 2 p196 (addKnown x185 (addKnown x194 (addKnown x195 kn))) c196.down
theorem x197 : Dead s197 := closePlan 3 p197 kn c197.down
theorem x198 : Dead s198 := closePlan 3 p198 kn c198.down
theorem x199 : Dead s199 := closePlan 2 p199 (addKnown x150 (addKnown x177 (addKnown x196 (addKnown x197 (addKnown x198 kn))))) c199.down
theorem x200 : Dead s200 := closePlan 1 p200 kn c200.down
theorem x201 : Dead s201 := closePlan 2 p201 (addKnown x200 kn) c201.down
theorem x202 : Dead s202 := closePlan 2 p202 (addKnown x201 kn) c202.down
theorem x203 : Dead s203 := closePlan 2 p203 (addKnown x202 kn) c203.down
theorem x204 : Dead s204 := closePlan 3 p204 (addKnown x203 kn) c204.down
theorem x205 : Dead s205 := closePlan 2 p205 (addKnown x204 kn) c205.down
theorem x206 : Dead s206 := closePlan 2 p206 kn c206.down
theorem x207 : Dead s207 := closePlan 2 p207 (addKnown x205 (addKnown x206 kn)) c207.down
theorem x208 : Dead s208 := closePlan 2 p208 kn c208.down
theorem x209 : Dead s209 := closePlan 2 p209 (addKnown x208 kn) c209.down
theorem x210 : Dead s210 := closePlan 2 p210 (addKnown x209 kn) c210.down
theorem x211 : Dead s211 := closePlan 4 p211 kn c211.down
theorem x212 : Dead s212 := closePlan 3 p212 (addKnown x207 (addKnown x210 (addKnown x211 kn))) c212.down
theorem x213 : Dead s213 := closePlan 5 p213 kn c213.down
theorem x214 : Dead s214 := closePlan 2 p214 (addKnown x213 kn) c214.down
theorem x215 : Dead s215 := closePlan 2 p215 (addKnown x212 (addKnown x214 kn)) c215.down
theorem x216 : Dead s216 := closePlan 2 p216 kn c216.down
theorem x217 : Dead s217 := closePlan 2 p217 (addKnown x216 kn) c217.down
theorem x218 : Dead s218 := closePlan 2 p218 (addKnown x217 kn) c218.down
theorem x219 : Dead s219 := closePlan 2 p219 (addKnown x218 kn) c219.down
theorem x220 : Dead s220 := closePlan 3 p220 (addKnown x219 kn) c220.down
theorem x221 : Dead s221 := closePlan 2 p221 (addKnown x215 (addKnown x220 kn)) c221.down
theorem x222 : Dead s222 := closePlan 3 p222 kn c222.down
theorem x223 : Dead s223 := closePlan 2 p223 (addKnown x222 kn) c223.down
theorem x224 : Dead s224 := closePlan 2 p224 (addKnown x223 kn) c224.down
theorem x225 : Dead s225 := closePlan 2 p225 (addKnown x221 (addKnown x224 kn)) c225.down
theorem x226 : Dead s226 := closePlan 3 p226 kn c226.down
theorem x227 : Dead s227 := closePlan 2 p227 (addKnown x225 (addKnown x226 kn)) c227.down
theorem x228 : Dead s228 := closePlan 2 p228 kn c228.down
theorem x229 : Dead s229 := closePlan 2 p229 (addKnown x228 kn) c229.down
theorem x230 : Dead s230 := closePlan 2 p230 (addKnown x229 kn) c230.down
theorem x231 : Dead s231 := closePlan 2 p231 kn c231.down
theorem x232 : Dead s232 := closePlan 2 p232 (addKnown x230 (addKnown x231 kn)) c232.down
theorem x233 : Dead s233 := closePlan 2 p233 (addKnown x232 kn) c233.down
theorem x234 : Dead s234 := closePlan 2 p234 (addKnown x233 kn) c234.down
theorem x235 : Dead s235 := closePlan 2 p235 kn c235.down
theorem x236 : Dead s236 := closePlan 2 p236 (addKnown x235 kn) c236.down
theorem x237 : Dead s237 := closePlan 2 p237 kn c237.down
theorem x238 : Dead s238 := closePlan 2 p238 (addKnown x234 (addKnown x236 (addKnown x237 kn))) c238.down
theorem x239 : Dead s239 := closePlan 2 p239 kn c239.down
theorem x240 : Dead s240 := closePlan 2 p240 (addKnown x239 kn) c240.down
theorem x241 : Dead s241 := closePlan 2 p241 (addKnown x238 (addKnown x240 kn)) c241.down
theorem x242 : Dead s242 := closePlan 2 p242 kn c242.down
theorem x243 : Dead s243 := closePlan 2 p243 (addKnown x241 (addKnown x242 kn)) c243.down
theorem x244 : Dead s244 := closePlan 2 p244 kn c244.down
theorem x245 : Dead s245 := closePlan 2 p245 (addKnown x244 kn) c245.down
theorem x246 : Dead s246 := closePlan 2 p246 (addKnown x245 kn) c246.down
theorem x247 : Dead s247 := closePlan 2 p247 (addKnown x243 (addKnown x246 kn)) c247.down
theorem x248 : Dead s248 := closePlan 3 p248 kn c248.down
theorem x249 : Dead s249 := closePlan 4 p249 (addKnown x247 (addKnown x248 kn)) c249.down
theorem x250 : Dead s250 := closePlan 3 p250 kn c250.down
theorem x251 : Dead s251 := closePlan 1 p251 kn c251.down
theorem x252 : Dead s252 := closePlan 2 p252 kn c252.down
theorem x253 : Dead s253 := closePlan 2 p253 kn c253.down
theorem x254 : Dead s254 := closePlan 2 p254 (addKnown x253 kn) c254.down
theorem x255 : Dead s255 := closePlan 2 p255 (addKnown x254 kn) c255.down
theorem x256 : Dead s256 := closePlan 2 p256 (addKnown x255 kn) c256.down
theorem x257 : Dead s257 := closePlan 1 p257 kn c257.down
theorem x258 : Dead s258 := closePlan 4 p258 kn c258.down
theorem x259 : Dead s259 := closePlan 2 p259 (addKnown x258 kn) c259.down
theorem x260 : Dead s260 := closePlan 2 p260 (addKnown x259 kn) c260.down
theorem x261 : Dead s261 := closePlan 1 p261 kn c261.down
theorem x262 : Dead s262 := closePlan 4 p262 kn c262.down
theorem x263 : Dead s263 := closePlan 1 p263 kn c263.down
theorem x264 : Dead s264 := closePlan 2 p264 (addKnown x263 kn) c264.down
theorem x265 : Dead s265 := closePlan 1 p265 kn c265.down
theorem x266 : Dead s266 := closePlan 2 p266 (addKnown x264 (addKnown x265 kn)) c266.down
theorem x267 : Dead s267 := closePlan 2 p267 (addKnown x266 kn) c267.down
theorem x268 : Dead s268 := closePlan 2 p268 (addKnown x267 kn) c268.down
theorem x269 : Dead s269 := closePlan 1 p269 kn c269.down
theorem x270 : Dead s270 := closePlan 2 p270 (addKnown x269 kn) c270.down
theorem x271 : Dead s271 := closePlan 1 p271 kn c271.down
theorem x272 : Dead s272 := closePlan 2 p272 (addKnown x270 (addKnown x271 kn)) c272.down
theorem x273 : Dead s273 := closePlan 3 p273 kn c273.down
theorem x274 : Dead s274 := closePlan 2 p274 kn c274.down
theorem x275 : Dead s275 := closePlan 2 p275 kn c275.down
theorem x276 : Dead s276 := closePlan 2 p276 (addKnown x268 (addKnown x272 (addKnown x273 (addKnown x274 (addKnown x275 kn))))) c276.down
theorem x277 : Dead s277 := closePlan 1 p277 kn c277.down
theorem x278 : Dead s278 := closePlan 2 p278 (addKnown x277 kn) c278.down
theorem x279 : Dead s279 := closePlan 1 p279 kn c279.down
theorem x280 : Dead s280 := closePlan 2 p280 (addKnown x278 (addKnown x279 kn)) c280.down
theorem x281 : Dead s281 := closePlan 3 p281 kn c281.down
theorem x282 : Dead s282 := closePlan 2 p282 (addKnown x280 (addKnown x281 kn)) c282.down
theorem x283 : Dead s283 := closePlan 3 p283 kn c283.down
theorem x284 : Dead s284 := closePlan 1 p284 kn c284.down
theorem x285 : Dead s285 := closePlan 2 p285 (addKnown x283 (addKnown x284 kn)) c285.down
theorem x286 : Dead s286 := closePlan 2 p286 kn c286.down
theorem x287 : Dead s287 := closePlan 2 p287 (addKnown x286 kn) c287.down
theorem x288 : Dead s288 := closePlan 2 p288 (addKnown x285 (addKnown x287 kn)) c288.down
theorem x289 : Dead s289 := closePlan 2 p289 kn c289.down
theorem x290 : Dead s290 := closePlan 2 p290 (addKnown x289 kn) c290.down
theorem x291 : Dead s291 := closePlan 2 p291 (addKnown x290 kn) c291.down
theorem x292 : Dead s292 := closePlan 1 p292 kn c292.down
theorem x293 : Dead s293 := closePlan 2 p293 (addKnown x292 kn) c293.down
theorem x294 : Dead s294 := closePlan 1 p294 kn c294.down
theorem x295 : Dead s295 := closePlan 2 p295 (addKnown x276 (addKnown x282 (addKnown x288 (addKnown x291 (addKnown x293 (addKnown x294 kn)))))) c295.down
theorem x296 : Dead s296 := closePlan 1 p296 kn c296.down
theorem x297 : Dead s297 := closePlan 2 p297 (addKnown x296 kn) c297.down
theorem x298 : Dead s298 := closePlan 2 p298 (addKnown x297 kn) c298.down
theorem x299 : Dead s299 := closePlan 2 p299 (addKnown x298 kn) c299.down
theorem x300 : Dead s300 := closePlan 4 p300 kn c300.down
theorem x301 : Dead s301 := closePlan 2 p301 (addKnown x299 (addKnown x300 kn)) c301.down
theorem x302 : Dead s302 := closePlan 2 p302 kn c302.down
theorem x303 : Dead s303 := closePlan 2 p303 (addKnown x301 (addKnown x302 kn)) c303.down
theorem x304 : Dead s304 := closePlan 2 p304 (addKnown x303 kn) c304.down
theorem x305 : Dead s305 := closePlan 2 p305 kn c305.down
theorem x306 : Dead s306 := closePlan 2 p306 (addKnown x305 kn) c306.down
theorem x307 : Dead s307 := closePlan 2 p307 (addKnown x295 (addKnown x304 (addKnown x306 kn))) c307.down
theorem x308 : Dead s308 := closePlan 3 p308 kn c308.down
theorem x309 : Dead s309 := closePlan 2 p309 (addKnown x308 kn) c309.down
theorem x310 : Dead s310 := closePlan 2 p310 (addKnown x307 (addKnown x309 kn)) c310.down
theorem x311 : Dead s311 := closePlan 5 p311 kn c311.down
theorem x312 : Dead s312 := closePlan 2 p312 (addKnown x310 (addKnown x311 kn)) c312.down
theorem x313 : Dead s313 := closePlan 1 p313 kn c313.down
theorem x314 : Dead s314 := closePlan 2 p314 (addKnown x313 kn) c314.down
theorem x315 : Dead s315 := closePlan 2 p315 (addKnown x314 kn) c315.down
theorem x316 : Dead s316 := closePlan 2 p316 (addKnown x315 kn) c316.down
theorem x317 : Dead s317 := closePlan 2 p317 (addKnown x316 kn) c317.down
theorem x318 : Dead s318 := closePlan 2 p318 (addKnown x317 kn) c318.down
theorem x319 : Dead s319 := closePlan 2 p319 (addKnown x318 kn) c319.down
theorem x320 : Dead s320 := closePlan 4 p320 (addKnown x319 kn) c320.down
theorem x321 : Dead s321 := closePlan 2 p321 (addKnown x320 kn) c321.down
theorem x322 : Dead s322 := closePlan 2 p322 kn c322.down
theorem x323 : Dead s323 := closePlan 2 p323 (addKnown x322 kn) c323.down
theorem x324 : Dead s324 := closePlan 2 p324 (addKnown x323 kn) c324.down
theorem x325 : Dead s325 := closePlan 4 p325 kn c325.down
theorem x326 : Dead s326 := closePlan 2 p326 (addKnown x324 (addKnown x325 kn)) c326.down
theorem x327 : Dead s327 := closePlan 3 p327 (addKnown x321 (addKnown x326 kn)) c327.down
theorem x328 : Dead s328 := closePlan 2 p328 kn c328.down
theorem x329 : Dead s329 := closePlan 1 p329 kn c329.down
theorem x330 : Dead s330 := closePlan 1 p330 kn c330.down
theorem x331 : Dead s331 := closePlan 1 p331 kn c331.down
theorem x332 : Dead s332 := closePlan 1 p332 kn c332.down
theorem x333 : Dead s333 := closePlan 1 p333 kn c333.down
theorem x334 : Dead s334 := closePlan 1 p334 kn c334.down
theorem x335 : Dead s335 := closePlan 1 p335 kn c335.down
theorem x336 : Dead s336 := closePlan 1 p336 kn c336.down
theorem x337 : Dead s337 := closePlan 1 p337 kn c337.down
theorem x338 : Dead s338 := closePlan 1 p338 kn c338.down
theorem x339 : Dead s339 := closePlan 1 p339 kn c339.down
theorem x340 : Dead s340 := closePlan 1 p340 kn c340.down
theorem x341 : Dead s341 := closePlan 1 p341 kn c341.down
theorem x342 : Dead s342 := closePlan 1 p342 kn c342.down
theorem x343 : Dead s343 := closePlan 1 p343 kn c343.down
theorem x344 : Dead s344 := closePlan 2 p344 (addKnown x332 (addKnown x333 (addKnown x334 (addKnown x335 (addKnown x336 (addKnown x337 (addKnown x338 (addKnown x339 (addKnown x340 (addKnown x341 (addKnown x342 (addKnown x343 kn)))))))))))) c344.down
theorem x345 : Dead s345 := closePlan 3 p345 kn c345.down
theorem x346 : Dead s346 := closePlan 3 p346 (addKnown x345 kn) c346.down
theorem x347 : Dead s347 := closePlan 3 p347 (addKnown x346 kn) c347.down
theorem x348 : Dead s348 := closePlan 3 p348 kn c348.down
theorem x349 : Dead s349 := closePlan 2 p349 (addKnown x348 kn) c349.down
theorem x350 : Dead s350 := closePlan 2 p350 kn c350.down
theorem x351 : Dead s351 := closePlan 3 p351 (addKnown x347 (addKnown x349 (addKnown x350 kn))) c351.down
theorem x352 : Dead s352 := closePlan 1 p352 kn c352.down
theorem x353 : Dead s353 := closePlan 1 p353 kn c353.down
theorem x354 : Dead s354 := closePlan 1 p354 kn c354.down
theorem x355 : Dead s355 := closePlan 2 p355 (addKnown x352 (addKnown x353 (addKnown x354 kn))) c355.down
theorem x356 : Dead s356 := closePlan 2 p356 kn c356.down
theorem x357 : Dead s357 := closePlan 1 p357 kn c357.down
theorem x358 : Dead s358 := closePlan 1 p358 kn c358.down
theorem x359 : Dead s359 := closePlan 2 p359 (addKnown x356 (addKnown x357 (addKnown x358 kn))) c359.down
theorem x360 : Dead s360 := closePlan 2 p360 kn c360.down
theorem x361 : Dead s361 := closePlan 2 p361 (addKnown x360 kn) c361.down
theorem x362 : Dead s362 := closePlan 2 p362 (addKnown x359 (addKnown x361 kn)) c362.down
theorem x363 : Dead s363 := closePlan 2 p363 kn c363.down
theorem x364 : Dead s364 := closePlan 2 p364 kn c364.down
theorem x365 : Dead s365 := closePlan 2 p365 (addKnown x363 (addKnown x364 kn)) c365.down
theorem x366 : Dead s366 := closePlan 1 p366 kn c366.down
theorem x367 : Dead s367 := closePlan 2 p367 (addKnown x366 kn) c367.down
theorem x368 : Dead s368 := closePlan 2 p368 (addKnown x367 kn) c368.down
theorem x369 : Dead s369 := closePlan 2 p369 (addKnown x362 (addKnown x365 (addKnown x368 kn))) c369.down
theorem x370 : Dead s370 := closePlan 1 p370 kn c370.down
theorem x371 : Dead s371 := closePlan 2 p371 (addKnown x370 kn) c371.down
theorem x372 : Dead s372 := closePlan 2 p372 (addKnown x371 kn) c372.down
theorem x373 : Dead s373 := closePlan 3 p373 (addKnown x372 kn) c373.down
theorem x374 : Dead s374 := closePlan 2 p374 (addKnown x373 kn) c374.down
theorem x375 : Dead s375 := closePlan 2 p375 kn c375.down
theorem x376 : Dead s376 := closePlan 2 p376 (addKnown x375 kn) c376.down
theorem x377 : Dead s377 := closePlan 1 p377 kn c377.down
theorem x378 : Dead s378 := closePlan 1 p378 kn c378.down
theorem x379 : Dead s379 := closePlan 1 p379 kn c379.down
theorem x380 : Dead s380 := closePlan 2 p380 (addKnown x369 (addKnown x374 (addKnown x376 (addKnown x377 (addKnown x378 (addKnown x379 kn)))))) c380.down
theorem x381 : Dead s381 := closePlan 1 p381 kn c381.down
theorem x382 : Dead s382 := closePlan 2 p382 (addKnown x381 kn) c382.down
theorem x383 : Dead s383 := closePlan 2 p383 kn c383.down
theorem x384 : Dead s384 := closePlan 2 p384 (addKnown x382 (addKnown x383 kn)) c384.down
theorem x385 : Dead s385 := closePlan 2 p385 kn c385.down
theorem x386 : Dead s386 := closePlan 1 p386 kn c386.down
theorem x387 : Dead s387 := closePlan 2 p387 (addKnown x384 (addKnown x385 (addKnown x386 kn))) c387.down
theorem x388 : Dead s388 := closePlan 1 p388 kn c388.down
theorem x389 : Dead s389 := closePlan 2 p389 (addKnown x388 kn) c389.down
theorem x390 : Dead s390 := closePlan 2 p390 (addKnown x389 kn) c390.down
theorem x391 : Dead s391 := closePlan 2 p391 kn c391.down
theorem x392 : Dead s392 := closePlan 2 p392 (addKnown x390 (addKnown x391 kn)) c392.down
theorem x393 : Dead s393 := closePlan 2 p393 (addKnown x392 kn) c393.down
theorem x394 : Dead s394 := closePlan 2 p394 kn c394.down
theorem x395 : Dead s395 := closePlan 2 p395 (addKnown x394 kn) c395.down
theorem x396 : Dead s396 := closePlan 1 p396 kn c396.down
theorem x397 : Dead s397 := closePlan 1 p397 kn c397.down
theorem x398 : Dead s398 := closePlan 2 p398 (addKnown x380 (addKnown x387 (addKnown x393 (addKnown x395 (addKnown x396 (addKnown x397 kn)))))) c398.down
theorem x399 : Dead s399 := closePlan 2 p399 (addKnown x398 kn) c399.down
theorem x400 : Dead s400 := closePlan 2 p400 kn c400.down
theorem x401 : Dead s401 := closePlan 2 p401 (addKnown x400 kn) c401.down
theorem x402 : Dead s402 := closePlan 2 p402 (addKnown x401 kn) c402.down
theorem x403 : Dead s403 := closePlan 1 p403 kn c403.down
theorem x404 : Dead s404 := closePlan 2 p404 (addKnown x402 (addKnown x403 kn)) c404.down
theorem x405 : Dead s405 := closePlan 1 p405 kn c405.down
theorem x406 : Dead s406 := closePlan 2 p406 (addKnown x404 (addKnown x405 kn)) c406.down
theorem x407 : Dead s407 := closePlan 1 p407 kn c407.down
theorem x408 : Dead s408 := closePlan 2 p408 (addKnown x407 kn) c408.down
theorem x409 : Dead s409 := closePlan 2 p409 kn c409.down
theorem x410 : Dead s410 := closePlan 2 p410 (addKnown x406 (addKnown x408 (addKnown x409 kn))) c410.down
theorem x411 : Dead s411 := closePlan 2 p411 (addKnown x410 kn) c411.down
theorem x412 : Dead s412 := closePlan 2 p412 kn c412.down
theorem x413 : Dead s413 := closePlan 2 p413 (addKnown x399 (addKnown x411 (addKnown x412 kn))) c413.down
theorem x414 : Dead s414 := closePlan 2 p414 kn c414.down
theorem x415 : Dead s415 := closePlan 2 p415 (addKnown x414 kn) c415.down
theorem x416 : Dead s416 := closePlan 1 p416 kn c416.down
theorem x417 : Dead s417 := closePlan 2 p417 (addKnown x416 kn) c417.down
theorem x418 : Dead s418 := closePlan 2 p418 (addKnown x415 (addKnown x417 kn)) c418.down
theorem x419 : Dead s419 := closePlan 2 p419 kn c419.down
theorem x420 : Dead s420 := closePlan 2 p420 (addKnown x418 (addKnown x419 kn)) c420.down
theorem x421 : Dead s421 := closePlan 2 p421 kn c421.down
theorem x422 : Dead s422 := closePlan 2 p422 (addKnown x420 (addKnown x421 kn)) c422.down
theorem x423 : Dead s423 := closePlan 2 p423 (addKnown x422 kn) c423.down
theorem x424 : Dead s424 := closePlan 2 p424 (addKnown x423 kn) c424.down
theorem x425 : Dead s425 := closePlan 2 p425 (addKnown x424 kn) c425.down
theorem x426 : Dead s426 := closePlan 2 p426 (addKnown x413 (addKnown x425 kn)) c426.down
theorem x427 : Dead s427 := closePlan 2 p427 (addKnown x426 kn) c427.down
theorem x428 : Dead s428 := closePlan 2 p428 (addKnown x427 kn) c428.down
theorem x429 : Dead s429 := closePlan 2 p429 kn c429.down
theorem x430 : Dead s430 := closePlan 1 p430 kn c430.down
theorem x431 : Dead s431 := closePlan 2 p431 (addKnown x429 (addKnown x430 kn)) c431.down
theorem x432 : Dead s432 := closePlan 2 p432 (addKnown x428 (addKnown x431 kn)) c432.down
theorem x433 : Dead s433 := closePlan 2 p433 (addKnown x432 kn) c433.down
theorem x434 : Dead s434 := closePlan 1 p434 kn c434.down
theorem x435 : Dead s435 := closePlan 1 p435 kn c435.down
theorem x436 : Dead s436 := closePlan 1 p436 kn c436.down
theorem x437 : Dead s437 := closePlan 2 p437 (addKnown x434 (addKnown x435 (addKnown x436 kn))) c437.down
theorem x438 : Dead s438 := closePlan 1 p438 kn c438.down
theorem x439 : Dead s439 := closePlan 1 p439 kn c439.down
theorem x440 : Dead s440 := closePlan 3 p440 (addKnown x433 (addKnown x437 (addKnown x438 (addKnown x439 kn)))) c440.down
theorem x441 : Dead s441 := closePlan 2 p441 (addKnown x440 kn) c441.down
theorem x442 : Dead s442 := closePlan 1 p442 kn c442.down
theorem x443 : Dead s443 := closePlan 1 p443 kn c443.down
theorem x444 : Dead s444 := closePlan 1 p444 kn c444.down
theorem x445 : Dead s445 := closePlan 1 p445 kn c445.down
theorem x446 : Dead s446 := closePlan 1 p446 kn c446.down
theorem x447 : Dead s447 := closePlan 1 p447 kn c447.down
theorem x448 : Dead s448 := closePlan 1 p448 kn c448.down
theorem x449 : Dead s449 := closePlan 2 p449 (addKnown x442 (addKnown x443 (addKnown x444 (addKnown x445 (addKnown x446 (addKnown x447 (addKnown x448 kn))))))) c449.down
theorem x450 : Dead s450 := closePlan 2 p450 kn c450.down
theorem x451 : Dead s451 := closePlan 2 p451 (addKnown x450 kn) c451.down
theorem x452 : Dead s452 := closePlan 2 p452 (addKnown x451 kn) c452.down
theorem x453 : Dead s453 := closePlan 2 p453 (addKnown x452 kn) c453.down
theorem x454 : Dead s454 := closePlan 3 p454 (addKnown x453 kn) c454.down
theorem x455 : Dead s455 := closePlan 1 p455 kn c455.down
theorem x456 : Dead s456 := closePlan 1 p456 kn c456.down
theorem x457 : Dead s457 := closePlan 1 p457 kn c457.down
theorem x458 : Dead s458 := closePlan 1 p458 kn c458.down
theorem x459 : Dead s459 := closePlan 1 p459 kn c459.down
theorem x460 : Dead s460 := closePlan 2 p460 (addKnown x455 (addKnown x456 (addKnown x457 (addKnown x458 (addKnown x459 kn))))) c460.down
theorem x461 : Dead s461 := closePlan 1 p461 kn c461.down
theorem x462 : Dead s462 := closePlan 2 p462 (addKnown x461 kn) c462.down
theorem x463 : Dead s463 := closePlan 2 p463 kn c463.down
theorem x464 : Dead s464 := closePlan 2 p464 (addKnown x449 (addKnown x454 (addKnown x460 (addKnown x462 (addKnown x463 kn))))) c464.down
theorem x465 : Dead s465 := closePlan 2 p465 kn c465.down
theorem x466 : Dead s466 := closePlan 3 p466 kn c466.down
theorem x467 : Dead s467 := closePlan 1 p467 kn c467.down
theorem x468 : Dead s468 := closePlan 3 p468 (addKnown x465 (addKnown x466 (addKnown x467 kn))) c468.down
theorem x469 : Dead s469 := closePlan 2 p469 kn c469.down
theorem x470 : Dead s470 := closePlan 2 p470 (addKnown x464 (addKnown x468 (addKnown x469 kn))) c470.down
theorem x471 : Dead s471 := closePlan 1 p471 kn c471.down
theorem x472 : Dead s472 := closePlan 2 p472 (addKnown x471 kn) c472.down
theorem x473 : Dead s473 := closePlan 1 p473 kn c473.down
theorem x474 : Dead s474 := closePlan 2 p474 (addKnown x472 (addKnown x473 kn)) c474.down
theorem x475 : Dead s475 := closePlan 2 p475 (addKnown x474 kn) c475.down
theorem x476 : Dead s476 := closePlan 1 p476 kn c476.down
theorem x477 : Dead s477 := closePlan 2 p477 (addKnown x476 kn) c477.down
theorem x478 : Dead s478 := closePlan 2 p478 (addKnown x477 kn) c478.down
theorem x479 : Dead s479 := closePlan 2 p479 (addKnown x475 (addKnown x478 kn)) c479.down
theorem x480 : Dead s480 := closePlan 2 p480 kn c480.down
theorem x481 : Dead s481 := closePlan 2 p481 (addKnown x480 kn) c481.down
theorem x482 : Dead s482 := closePlan 4 p482 kn c482.down
theorem x483 : Dead s483 := closePlan 2 p483 (addKnown x482 kn) c483.down
theorem x484 : Dead s484 := closePlan 2 p484 (addKnown x483 kn) c484.down
theorem x485 : Dead s485 := closePlan 2 p485 (addKnown x481 (addKnown x484 kn)) c485.down
theorem x486 : Dead s486 := closePlan 2 p486 (addKnown x485 kn) c486.down
theorem x487 : Dead s487 := closePlan 2 p487 (addKnown x479 (addKnown x486 kn)) c487.down
theorem x488 : Dead s488 := closePlan 3 p488 kn c488.down
theorem x489 : Dead s489 := closePlan 2 p489 (addKnown x488 kn) c489.down
theorem x490 : Dead s490 := closePlan 1 p490 kn c490.down
theorem x491 : Dead s491 := closePlan 2 p491 (addKnown x490 kn) c491.down
theorem x492 : Dead s492 := closePlan 1 p492 kn c492.down
theorem x493 : Dead s493 := closePlan 2 p493 (addKnown x492 kn) c493.down
theorem x494 : Dead s494 := closePlan 3 p494 (addKnown x441 (addKnown x470 (addKnown x487 (addKnown x489 (addKnown x491 (addKnown x493 kn)))))) c494.down
theorem x495 : Dead s495 := closePlan 3 p495 kn c495.down
theorem x496 : Dead s496 := closePlan 3 p496 kn c496.down
theorem x497 : Dead s497 := closePlan 2 p497 kn c497.down
theorem x498 : Dead s498 := closePlan 2 p498 (addKnown x494 (addKnown x495 (addKnown x496 (addKnown x497 kn)))) c498.down
theorem x499 : Dead s499 := closePlan 2 p499 kn c499.down
theorem x500 : Dead s500 := closePlan 2 p500 (addKnown x499 kn) c500.down
theorem x501 : Dead s501 := closePlan 1 p501 kn c501.down
theorem x502 : Dead s502 := closePlan 2 p502 (addKnown x501 kn) c502.down
theorem x503 : Dead s503 := closePlan 2 p503 (addKnown x500 (addKnown x502 kn)) c503.down
theorem x504 : Dead s504 := closePlan 4 p504 (addKnown x503 kn) c504.down
theorem x505 : Dead s505 := closePlan 4 p505 kn c505.down
theorem x506 : Dead s506 := closePlan 3 p506 (addKnown x504 (addKnown x505 kn)) c506.down
theorem x507 : Dead s507 := closePlan 3 p507 (addKnown x506 kn) c507.down
theorem x508 : Dead s508 := closePlan 2 p508 kn c508.down
theorem x509 : Dead s509 := closePlan 2 p509 (addKnown x508 kn) c509.down
theorem x510 : Dead s510 := closePlan 2 p510 kn c510.down
theorem x511 : Dead s511 := closePlan 2 p511 (addKnown x510 kn) c511.down
theorem x512 : Dead s512 := closePlan 3 p512 (addKnown x509 (addKnown x511 kn)) c512.down
theorem x513 : Dead s513 := closePlan 2 p513 kn c513.down
theorem x514 : Dead s514 := closePlan 3 p514 (addKnown x507 (addKnown x512 (addKnown x513 kn))) c514.down
theorem x515 : Dead s515 := closePlan 3 p515 kn c515.down
theorem x516 : Dead s516 := closePlan 2 p516 (addKnown x514 (addKnown x515 kn)) c516.down
theorem x517 : Dead s517 := closePlan 1 p517 kn c517.down
theorem x518 : Dead s518 := closePlan 1 p518 kn c518.down
theorem x519 : Dead s519 := closePlan 1 p519 kn c519.down
theorem x520 : Dead s520 := closePlan 2 p520 (addKnown x517 (addKnown x518 (addKnown x519 kn))) c520.down
theorem x521 : Dead s521 := closePlan 2 p521 kn c521.down
theorem x522 : Dead s522 := closePlan 1 p522 kn c522.down
theorem x523 : Dead s523 := closePlan 1 p523 kn c523.down
theorem x524 : Dead s524 := closePlan 1 p524 kn c524.down
theorem x525 : Dead s525 := closePlan 1 p525 kn c525.down
theorem x526 : Dead s526 := closePlan 1 p526 kn c526.down
theorem x527 : Dead s527 := closePlan 1 p527 kn c527.down
theorem x528 : Dead s528 := closePlan 1 p528 kn c528.down
theorem x529 : Dead s529 := closePlan 1 p529 kn c529.down
theorem x530 : Dead s530 := closePlan 1 p530 kn c530.down
theorem x531 : Dead s531 := closePlan 2 p531 (addKnown x520 (addKnown x521 (addKnown x522 (addKnown x523 (addKnown x524 (addKnown x525 (addKnown x526 (addKnown x527 (addKnown x528 (addKnown x529 (addKnown x530 kn))))))))))) c531.down
theorem x532 : Dead s532 := closePlan 4 p532 kn c532.down
theorem x533 : Dead s533 := closePlan 3 p533 (addKnown x532 kn) c533.down
theorem x534 : Dead s534 := closePlan 4 p534 (addKnown x533 kn) c534.down
theorem x535 : Dead s535 := closePlan 3 p535 (addKnown x534 kn) c535.down
theorem x536 : Dead s536 := closePlan 1 p536 kn c536.down
theorem x537 : Dead s537 := closePlan 1 p537 kn c537.down
theorem x538 : Dead s538 := closePlan 1 p538 kn c538.down
theorem x539 : Dead s539 := closePlan 1 p539 kn c539.down
theorem x540 : Dead s540 := closePlan 1 p540 kn c540.down
theorem x541 : Dead s541 := closePlan 2 p541 (addKnown x536 (addKnown x537 (addKnown x538 (addKnown x539 (addKnown x540 kn))))) c541.down
theorem x542 : Dead s542 := closePlan 4 p542 kn c542.down
theorem x543 : Dead s543 := closePlan 3 p543 (addKnown x531 (addKnown x535 (addKnown x541 (addKnown x542 kn)))) c543.down
theorem x544 : Dead s544 := closePlan 1 p544 kn c544.down
theorem x545 : Dead s545 := closePlan 1 p545 kn c545.down
theorem x546 : Dead s546 := closePlan 1 p546 kn c546.down
theorem x547 : Dead s547 := closePlan 3 p547 kn c547.down
theorem x548 : Dead s548 := closePlan 1 p548 kn c548.down
theorem x549 : Dead s549 := closePlan 1 p549 kn c549.down
theorem x550 : Dead s550 := closePlan 1 p550 kn c550.down
theorem x551 : Dead s551 := closePlan 2 p551 kn c551.down
theorem x552 : Dead s552 := closePlan 3 p552 (addKnown x551 kn) c552.down
theorem x553 : Dead s553 := closePlan 1 p553 kn c553.down
theorem x554 : Dead s554 := closePlan 1 p554 kn c554.down
theorem x555 : Dead s555 := closePlan 1 p555 kn c555.down
theorem x556 : Dead s556 := closePlan 1 p556 kn c556.down
theorem x557 : Dead s557 := closePlan 2 p557 kn c557.down
theorem x558 : Dead s558 := closePlan 1 p558 kn c558.down
theorem x559 : Dead s559 := closePlan 2 p559 (addKnown x557 (addKnown x558 kn)) c559.down
theorem x560 : Dead s560 := closePlan 3 p560 kn c560.down
theorem x561 : Dead s561 := closePlan 2 p561 (addKnown x560 kn) c561.down
theorem x562 : Dead s562 := closePlan 3 p562 (addKnown x561 kn) c562.down
theorem x563 : Dead s563 := closePlan 2 p563 (addKnown x559 (addKnown x562 kn)) c563.down
theorem x564 : Dead s564 := closePlan 4 p564 (addKnown x563 kn) c564.down
theorem x565 : Dead s565 := closePlan 2 p565 (addKnown x564 kn) c565.down
theorem x566 : Dead s566 := closePlan 4 p566 kn c566.down
theorem x567 : Dead s567 := closePlan 2 p567 (addKnown x566 kn) c567.down
theorem x568 : Dead s568 := closePlan 2 p568 (addKnown x565 (addKnown x567 kn)) c568.down
theorem x569 : Dead s569 := closePlan 3 p569 (addKnown x568 kn) c569.down
theorem x570 : Dead s570 := closePlan 1 p570 kn c570.down
theorem x571 : Dead s571 := closePlan 1 p571 kn c571.down
theorem x572 : Dead s572 := closePlan 1 p572 kn c572.down
theorem x573 : Dead s573 := closePlan 1 p573 kn c573.down
theorem x574 : Dead s574 := closePlan 2 p574 (addKnown x570 (addKnown x571 (addKnown x572 (addKnown x573 kn)))) c574.down
theorem x575 : Dead s575 := closePlan 2 p575 (addKnown x569 (addKnown x574 kn)) c575.down
theorem x576 : Dead s576 := closePlan 2 p576 kn c576.down
theorem x577 : Dead s577 := closePlan 3 p577 (addKnown x576 kn) c577.down
theorem x578 : Dead s578 := closePlan 2 p578 kn c578.down
theorem x579 : Dead s579 := closePlan 2 p579 (addKnown x577 (addKnown x578 kn)) c579.down
theorem x580 : Dead s580 := closePlan 2 p580 (addKnown x579 kn) c580.down
theorem x581 : Dead s581 := closePlan 5 p581 kn c581.down
theorem x582 : Dead s582 := closePlan 3 p582 (addKnown x581 kn) c582.down
theorem x583 : Dead s583 := closePlan 2 p583 (addKnown x580 (addKnown x582 kn)) c583.down
theorem x584 : Dead s584 := closePlan 5 p584 (addKnown x583 kn) c584.down
theorem x585 : Dead s585 := closePlan 2 p585 (addKnown x575 (addKnown x584 kn)) c585.down
theorem x586 : Dead s586 := closePlan 2 p586 (addKnown x585 kn) c586.down
theorem x587 : Dead s587 := closePlan 1 p587 kn c587.down
theorem x588 : Dead s588 := closePlan 3 p588 (addKnown x587 kn) c588.down
theorem x589 : Dead s589 := closePlan 2 p589 (addKnown x588 kn) c589.down
theorem x590 : Dead s590 := closePlan 2 p590 (addKnown x589 kn) c590.down
theorem x591 : Dead s591 := closePlan 2 p591 (addKnown x586 (addKnown x590 kn)) c591.down
theorem x592 : Dead s592 := closePlan 6 p592 kn c592.down
theorem x593 : Dead s593 := closePlan 2 p593 kn c593.down
theorem x594 : Dead s594 := closePlan 2 p594 (addKnown x592 (addKnown x593 kn)) c594.down
theorem x595 : Dead s595 := closePlan 3 p595 (addKnown x594 kn) c595.down
theorem x596 : Dead s596 := closePlan 2 p596 kn c596.down
theorem x597 : Dead s597 := closePlan 1 p597 kn c597.down
theorem x598 : Dead s598 := closePlan 1 p598 kn c598.down
theorem x599 : Dead s599 := closePlan 2 p599 kn c599.down
theorem x600 : Dead s600 := closePlan 1 p600 kn c600.down
theorem x601 : Dead s601 := closePlan 1 p601 kn c601.down
theorem x602 : Dead s602 := closePlan 1 p602 kn c602.down
theorem x603 : Dead s603 := closePlan 3 p603 kn c603.down
theorem x604 : Dead s604 := closePlan 1 p604 kn c604.down
theorem x605 : Dead s605 := closePlan 1 p605 kn c605.down
theorem x606 : Dead s606 := closePlan 1 p606 kn c606.down
theorem x607 : Dead s607 := closePlan 1 p607 kn c607.down
theorem x608 : Dead s608 := closePlan 1 p608 kn c608.down
theorem frontier2 : Known [] := kn
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def route2 : PLift (ElevenQ53Quarter.route [] 48 ⟨[37,31,53],[2],140609583,28,54⟩ [(6121,true),(16381,false)] = true) := ⟨by decide +kernel⟩
theorem close2 {a : ℕ} (ha : 262≤a) (R : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[2],140609583,28,54⟩ R) (sat : ElevenQ53Quarter.Honors [(6121,true),(16381,false)] R) : False :=
  ElevenQ53Quarter.route_sound ha [] (fun n hn U => frontier2 n hn ha U) 48 r sat route2.down
theorem frontier11 : Known [s199,s227,s249,s250,s251,s252,s256,s257,s260,s261,s262,s312,s327,s328,s329,s330,s331,s344,s351,s355,s498,s516,s543,s544,s545,s546,s547,s548,s549,s550,s552,s553,s554,s555,s556,s591,s595,s596,s597,s598,s599,s600,s601,s602,s603,s604,s605,s606,s607,s608] := (addKnown x199 (addKnown x227 (addKnown x249 (addKnown x250 (addKnown x251 (addKnown x252 (addKnown x256 (addKnown x257 (addKnown x260 (addKnown x261 (addKnown x262 (addKnown x312 (addKnown x327 (addKnown x328 (addKnown x329 (addKnown x330 (addKnown x331 (addKnown x344 (addKnown x351 (addKnown x355 (addKnown x498 (addKnown x516 (addKnown x543 (addKnown x544 (addKnown x545 (addKnown x546 (addKnown x547 (addKnown x548 (addKnown x549 (addKnown x550 (addKnown x552 (addKnown x553 (addKnown x554 (addKnown x555 (addKnown x556 (addKnown x591 (addKnown x595 (addKnown x596 (addKnown x597 (addKnown x598 (addKnown x599 (addKnown x600 (addKnown x601 (addKnown x602 (addKnown x603 (addKnown x604 (addKnown x605 (addKnown x606 (addKnown x607 (addKnown x608 kn))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def route11 : PLift (ElevenQ53Quarter.route [s199,s227,s249,s250,s251,s252,s256,s257,s260,s261,s262,s312,s327,s328,s329,s330,s331,s344,s351,s355,s498,s516,s543,s544,s545,s546,s547,s548,s549,s550,s552,s553,s554,s555,s556,s591,s595,s596,s597,s598,s599,s600,s601,s602,s603,s604,s605,s606,s607,s608] 48 ⟨[37,31,53],[1,1],140609583,28,54⟩ [(6121,true),(16381,false)] = true) := ⟨by decide +kernel⟩
theorem close11 {a : ℕ} (ha : 262≤a) (R : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[1,1],140609583,28,54⟩ R) (sat : ElevenQ53Quarter.Honors [(6121,true),(16381,false)] R) : False :=
  ElevenQ53Quarter.route_sound ha [s199,s227,s249,s250,s251,s252,s256,s257,s260,s261,s262,s312,s327,s328,s329,s330,s331,s344,s351,s355,s498,s516,s543,s544,s545,s546,s547,s548,s549,s550,s552,s553,s554,s555,s556,s591,s595,s596,s597,s598,s599,s600,s601,s602,s603,s604,s605,s606,s607,s608] (fun n hn U => frontier11 n hn ha U) 48 r sat route11.down

end OMA.ElevenQ53Window

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R1.H2 := by
  intro a R ha prime balance unused budget first second
  have sat : OMA.ElevenQ53Quarter.Honors [(6121,true),(16381,false)] R := by
    intro t present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl
    · simp [first]
    · simp [second]
  obtain one | two := OMA.ElevenQ53Window.q53_realizes ha prime balance unused budget
  · exact OMA.ElevenQ53Window.close2 ha R one sat
  · exact OMA.ElevenQ53Window.close11 ha R two sat
