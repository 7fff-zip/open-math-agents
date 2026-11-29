import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2
import Mathlib

/-! An even binary exponent gives a canonical supplier half-order. Quadratic reciprocity rules out complementary cofactors with trivial character, and an exact valuation recovers the height from the two cofactors. The parent dichotomy and supplier relations are due to mattdorman in PR 65385. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R1
open Finset
open scoped NumberTheorySymbols

lemma least_layer {a r : ℕ} (rp : r.Prime) (r4 : r%4=1) (a0 : 0<a)
    (dv : r∣2^a+1) :
    let l := orderOf (2:ZMod r)
    let e := l/2
    0<e ∧ l=2*e ∧ r∣2^e+1 ∧
      ∃ k d : ℕ, Odd k ∧ a=e*k ∧ Odd d ∧ e=2^(a.factorization 2)*d := by
  let l := orderOf (2:ZMod r)
  let e := l/2
  change 0<e ∧ l=2*e ∧ r∣2^e+1 ∧ _
  let : Fact r.Prime := ⟨rp⟩
  have r2 : r ≠ 2 := by omega
  have neg : (2:ZMod r)^a = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr dv
    push_cast at z
    linear_combination z
  have hn : (-1:ZMod r) ≠ 1 := by
    intro hh
    have eq : (2:ZMod r)=0 := by linear_combination -hh
    have rd := (ZMod.natCast_eq_zero_iff 2 r).mp eq
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp rd)
  have ld : l ∣ a*2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul,neg]; norm_num)
  have lna : ¬l∣a := fun h => hn (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have l0 : 0<l := Nat.pos_of_dvd_of_pos ld (by omega)
  obtain ⟨k,hk⟩ := ld
  have ko : Odd k := by
    by_contra h
    obtain ⟨v,hv⟩ := Nat.not_odd_iff_even.mp h
    exact lna ⟨v,by rw [hv] at hk; nlinarith⟩
  have le : l=2*e := by
    have evenprod : Even (l*k) := ⟨a,by omega⟩
    have el : Even l := (Nat.even_mul.mp evenprod).resolve_right (Nat.not_even_iff_odd.mpr ko)
    obtain ⟨i,hi⟩ := el
    dsimp [e]
    omega
  have e0 : 0<e := by omega
  have ak : a=e*k := by rw [le] at hk; nlinarith
  have hit : (2:ZMod r)^e = -1 := by
    have sq : ((2:ZMod r)^e)^2=1 := by rw [←pow_mul,mul_comm e,←le]; exact pow_orderOf_eq_one _
    rcases sq_eq_one_iff.mp sq with bad | good
    · have small := Nat.le_of_dvd e0 (orderOf_dvd_of_pow_eq_one bad)
      change l≤e at small
      omega
    · exact good
  have seed : r∣2^e+1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    rw [hit,neg_add_cancel]
  have k0 : k≠0 := fun h => by simp [h] at ak; omega
  have val : a.factorization 2=e.factorization 2 := by
    rw [ak,Nat.factorization_mul e0.ne' k0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h => ko.not_two_dvd_nat h),add_zero]
  have od : Odd (ordCompl[2] e) := Nat.odd_iff.mpr (by
    have := Nat.not_dvd_ordCompl Nat.prime_two e0.ne'
    omega)
  refine ⟨e0,le,seed,k,ordCompl[2] e,ko,ak,od,?_⟩
  rw [val]
  exact (Nat.ordProj_mul_ordCompl_eq_self e 2).symm

lemma cofactor_character {p r e k w : ℕ} (pp : p.Prime) (p8 : p%8=7)
    (r4 : r%4=1) (ee : Even e) (ep : 0<e)
    (seed : r*w=2^e+1) (link : 2*p*k=r+1) :
    let H := (w+1)/2
    Odd H ∧ jacobiSym (-(p:ℤ)) H = -1 ∧ jacobiSym (2*(k:ℤ)) H = -1 := by
  let H := (w+1)/2
  change Odd H ∧ _ ∧ _
  obtain ⟨j,hj⟩ := ee
  have ej : e = j*2 := by omega
  have e2 : 2≤e := by omega
  have four : 4∣2^e := (pow_dvd_pow 2 e2 : 2^2∣2^e)
  have rm := congrArg (fun x : ℕ => x%4) seed
  have wm : w%4=1 := by
    simp only [Nat.mul_mod r w 4,r4,one_mul,Nat.mod_mod] at rm
    omega
  have hh : Odd H := Nat.odd_iff.mpr (by dsimp [H]; omega)
  have hw : w+1 = 2*H := by dsimp [H]; omega
  let : Fact p.Prime := ⟨pp⟩
  have p2 : p≠2 := by omega
  have p4 : p%4=3 := by omega
  have pc : p∣r+1 := ⟨2*k, by rw [←link]; ring⟩
  have minus := (ZMod.natCast_eq_zero_iff _ p).mpr pc
  push_cast at minus
  have hr : (r:ZMod p) = -1 := by linear_combination minus
  have sz := congrArg (fun n : ℕ => (n:ZMod p)) seed
  push_cast at sz
  rw [hr] at sz
  have wh := congrArg (fun n : ℕ => (n:ZMod p)) hw
  push_cast at wh
  have head : jacobiSym (H:ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    intro hsq
    obtain ⟨x,hx⟩ := hsq
    obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_two_iff p2).mpr (Or.inr p8)
    have two : (2:ZMod p)≠0 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq (y := y*x) (pow_ne_zero j two) _ p4
    simp only [Int.cast_natCast] at hx
    rw [ej,pow_mul] at sz
    calc
      ((2:ZMod p)^j)^2 = -(2*(H:ZMod p)) := by linear_combination -sz-wh
      _ = -(y*x)^2 := by rw [hx,hy]; ring
  have sign : jacobiSym (-(p:ℤ)) H = -1 := by
    rw [jacobiSym.neg _ hh]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hh) with one|three
    · rw [ZMod.χ₄_nat_one_mod_four one, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' (pp.odd_of_ne_two p2) one,head]
    · rw [ZMod.χ₄_nat_three_mod_four three,jacobiSym.quadratic_reciprocity_three_mod_four p4 three,head]
      decide
  have identity : -(p:ℤ)*(2*(k:ℤ)) + (r:ℤ)*2*H = (2:ℤ)^e := by
    have h1 : (r:ℤ)*w=(2:ℤ)^e+1 := by exact_mod_cast seed
    have h2 : 2*(p:ℤ)*k=r+1 := by exact_mod_cast link
    have h3 : (w:ℤ)+1=2*H := by exact_mod_cast hw
    linear_combination h1-h2-(r:ℤ)*h3
  have eqmod : jacobiSym (-(p:ℤ)*(2*(k:ℤ))) H = jacobiSym ((2:ℤ)^e) H := by
    apply jacobiSym.mod_left'
    rw [←identity,Int.add_mul_emod_self_right]
  have one : jacobiSym ((2:ℤ)^e) H = 1 := by
    rw [ej,pow_mul]
    apply jacobiSym.sq_one'
    change Nat.Coprime (2^j) H
    exact (Nat.coprime_two_left.mpr hh).pow_left j
  rw [jacobiSym.mul_left,sign,one] at eqmod
  have tail : jacobiSym (2*(k:ℤ)) H = -1 := by linarith only [eqmod]
  exact ⟨hh,sign,tail⟩

lemma height_from_cofactors {p r e k w : ℕ} (pp : p.Prime) (p8 : p%8=7)
    (r4 : r%4=1) (ee : Even e) (ep : 0<e)
    (seed : r*w=2^e+1) (link : 2*p*k=r+1) :
    let h := (p+1).factorization 2
    1<w ∧ h+2≤e ∧ ((2*k+1)*w+1).factorization 2 = h+1 := by
  intro h
  have ch := (cofactor_character pp p8 r4 ee ep seed link).2.2
  have w0 : w≠0 := by rintro rfl; simp at seed
  have w1 : 1<w := by
    by_contra! hs
    have we : w=1 := by omega
    simp [we] at ch
  have k0 : k≠0 := by rintro rfl; simp at link
  have ko : ¬2∣k := by
    intro kd
    obtain ⟨i,hi⟩ := kd
    have d : 4∣r+1 := ⟨p*i,by rw [←link,hi]; ring⟩
    omega
  have wo : ¬2∣w := by
    intro wd
    have yes : 2∣2^e+1 := seed ▸ dvd_mul_of_dvd_right wd r
    have := dvd_pow_self 2 ep.ne'
    omega
  have hp : 2^h ≤ p+1 := Nat.le_of_dvd (Nat.succ_pos _) (Nat.ordProj_dvd _ _)
  have gap : h+2≤e := by
    by_contra! bad
    have top := Nat.pow_le_pow_right (by decide : 0 < 2) (show e≤h+1 by omega)
    rw [pow_succ] at top
    have rlo : 2*p≤r+1 := by
      calc
        2*p ≤ 2*p*k := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_ne_zero k0)
        _ = _ := link
    have wlo : 3≤w := by omega
    have cap := Nat.mul_le_mul_left r wlo
    rw [seed] at cap
    omega
  let N := (2*k+1)*w+1
  let W := 2*k*w*(p+1)
  have exact_sum : N + 2^e=W := by
    dsimp [N,W]
    calc
      (2*k+1)*w+1+2^e = (2*k+1)*w+r*w := by omega
      _ = ((r+1)+2*k)*w := by ring
      _ = _ := by rw [←link]; ring
  have W0 : W≠0 := by dsimp [W]; positivity
  have N0 : N≠0 := Nat.succ_ne_zero _
  have price : W.factorization 2=h+1 := by
    have k2 := mul_ne_zero (by decide : (2:ℕ)≠0) k0
    simp only [W,Nat.factorization_mul (mul_ne_zero k2 w0) (Nat.succ_ne_zero _),
      Nat.factorization_mul k2 w0,Nat.factorization_mul (by decide : (2:ℕ)≠0) k0,Finsupp.add_apply,
      Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd ko,
      Nat.factorization_eq_zero_of_not_dvd wo]
    change 1+0+0+h=h+1
    omega
  have atHeight (j : ℕ) (limit : j ≤ e) :
      j ≤ N.factorization 2 ↔ j ≤ W.factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization N0,
      ← Nat.prime_two.pow_dvd_iff_le_factorization W0, ←exact_sum]
    exact Nat.dvd_add_iff_left (pow_dvd_pow 2 limit)
  have lower := (atHeight (h+1) (by omega)).mpr price.ge
  have upper : ¬ h+2 ≤ N.factorization 2 := fun hbad =>
    (by omega : ¬ h+2 ≤ W.factorization 2) ((atHeight (h+2) gap).mp hbad)
  exact ⟨w1,gap,by change N.factorization 2 = h+1; omega⟩

/-- The two independent dyadic divisibilities force a residue class on k. -/
lemma cofactor_residue {p r k t h : ℕ} (rp : 0<r) (dy : 2^(t+1)∣r-1)
    (pv : 2^h∣p+1) (lk : 2*p*k=r+1) : 2^(min t h)∣k+1 := by
  obtain ⟨v,hv⟩ := dy
  have rr : r=1+2^(t+1)*v := by omega
  rw [pow_succ] at rr
  have pk : p*k=1+2^t*v := by nlinarith only [rr,lk]
  have g1 := (pow_dvd_pow 2 (min_le_left t h)).trans (dvd_mul_right (2^t) v)
  have g2 := ((pow_dvd_pow 2 (min_le_right t h)).trans pv).mul_left k
  have eq : k*(p+1)=2^t*v+(k+1) := by nlinarith only [pk]
  rw [eq] at g2
  exact (Nat.dvd_add_iff_right g1).mpr g2

lemma bin_power {M : Type*} [Monoid M] (a : M) (e : ℕ) : a^e=npowBinRec e a := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [pow_succ,ih,npowBinRec_succ]

lemma prime_in_factors {q : ℕ} {F : List ℕ} (pr : ∀t∈F,t.Prime) (qp : q.Prime)
    (dv : q∣F.prod) : q∈F := by
  induction F with
  | nil => exact (qp.not_dvd_one dv).elim
  | cons t l ih =>
    rcases qp.dvd_mul.mp dv with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (pr t (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => pr x (by simp [hx])) h))

lemma lucas_factors {p a : ℕ} (F : List ℕ) (prod : F.prod=p-1)
    (pr : ∀q∈F, q.Prime) (one : (a:ZMod p)^(p-1)=1)
    (tests : ∀q∈F, (a:ZMod p)^((p-1)/q)≠1) : p.Prime := by
  apply lucas_primality p (a:ZMod p) one
  intro q qp h
  rw [←prod] at h
  exact tests q (prime_in_factors pr qp h)

lemma lucas_list {p a : ℕ} (F : List ℕ) (prod : F.prod=p-1)
    (pr : ∀q∈F,q.Prime) (one : npowBinRec (p-1) (a:ZMod p)=1)
    (check : F.all (fun q => decide (npowBinRec ((p-1)/q) (a:ZMod p)≠1))=true) : p.Prime := by
  apply lucas_factors F prod pr ((bin_power _ _).trans one)
  intro q h
  rw [bin_power]
  exact of_decide_eq_true (List.all_eq_true.mp check q h)

lemma prime_65537 : Nat.Prime 65537 := by
  apply lucas_list (a:=3) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_6700417 : Nat.Prime 6700417 := by
  apply lucas_list (a:=5) [2,2,2,2,2,2,2,3,17449] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_3350209 : Nat.Prime 3350209 := by
  apply lucas_list (a:=13) [2,2,2,2,2,2,3,17449] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_274177 : Nat.Prime 274177 := by
  apply lucas_list (a:=5) [2,2,2,2,2,2,2,2,3,3,7,17] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_137089 : Nat.Prime 137089 := by
  apply lucas_list (a:=11) [2,2,2,2,2,2,2,3,3,7,17] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_166571 : Nat.Prime 166571 := by
  apply lucas_list (a:=2) [2,5,16657] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

lemma prime_2998279 : Nat.Prime 2998279 := by
  apply lucas_list (a:=3) [2,3,3,166571] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_166571⟩

lemma prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply lucas_list (a:=3) [2,2,2,2,2,2,2,2,5,47,373,2998279] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_2998279⟩

lemma prime_46589 : Nat.Prime 46589 := by
  apply lucas_list (a:=2) [2,2,19,613] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_93179 : Nat.Prime 93179 := by
  apply lucas_list (a:=2) [2,46589] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, prime_46589⟩

lemma prime_1863581 : Nat.Prime 1863581 := by
  apply lucas_list (a:=2) [2,2,5,93179] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_93179⟩

lemma prime_52673 : Nat.Prime 52673 := by
  apply lucas_list (a:=3) [2,2,2,2,2,2,823] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_1896229 : Nat.Prime 1896229 := by
  apply lucas_list (a:=2) [2,2,3,3,52673] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_52673⟩

lemma prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_list (a:=6) [2,3,3,3,181,1896229] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1896229⟩

lemma prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_list (a:=2) [2,7,449,18533742247] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_18533742247⟩

lemma prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_list (a:=3) [2,2,2,2,2,2,2,2,2,116503103764643] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_116503103764643⟩

lemma prime_57457 : Nat.Prime 57457 := by
  apply lucas_list (a:=5) [2,2,2,2,3,3,3,7,19] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_13562889751591 : Nat.Prime 13562889751591 := by
  apply lucas_list (a:=6) [2,3,5,503,15643,57457] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_57457⟩

lemma prime_6939437 : Nat.Prime 6939437 := by
  apply lucas_list (a:=2) [2,2,7,139,1783] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_55515497 : Nat.Prime 55515497 := by
  apply lucas_list (a:=3) [2,2,2,6939437] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_6939437⟩

lemma prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas_list (a:=2) [2,3,2203,55515497] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_55515497⟩

lemma prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas_list (a:=21) [2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,12497,733803839347] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_733803839347⟩

lemma prime_933019 : Nat.Prime 933019 := by
  apply lucas_list (a:=3) [2,3,23,6761] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_39929 : Nat.Prime 39929 := by
  apply lucas_list (a:=3) [2,2,2,7,23,31] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma prime_1677019 : Nat.Prime 1677019 := by
  apply lucas_list (a:=2) [2,3,7,39929] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_39929⟩

lemma prime_324942424281449593 : Nat.Prime 324942424281449593 := by
  apply lucas_list (a:=5) [2,2,2,3,17,509,933019,1677019] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_933019, prime_1677019⟩

lemma prime_407477800048937789623 : Nat.Prime 407477800048937789623 := by
  apply lucas_list (a:=3) [2,3,11,19,324942424281449593] (by decide) _ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_324942424281449593⟩

lemma table_row {p r F : ℕ} (rows : List (ℕ × List ℕ))
    (pr : r.Prime) (pp : p.Prime) (dr : r∣F) (dp : p∣r+1)
    (value : (rows.map Prod.fst).prod = F)
    (valid : ∀ z ∈ rows, z.1.Prime ∧ z.2.prod=z.1+1 ∧
      ∀ q ∈ z.2, q.Prime ∧ ¬16∣q+1) : ¬16∣p+1 := by
  have rmem := prime_in_factors (F:=rows.map Prod.fst) (by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    exact (valid z hz).1) pr (value ▸ dr)
  obtain ⟨z,hz,he⟩ := List.mem_map.mp rmem
  have zx := valid z hz
  have divis : p∣z.2.prod := by rw [zx.2.1,he]; exact dp
  exact (zx.2.2 p (prime_in_factors (fun t ht => (zx.2.2 t ht).1) pp divis)).2

lemma low_fermat {t r p : ℕ} (ht : t≤7) (rp : r.Prime) (pp : p.Prime)
    (rd : r∣2^(2^t)+1) (pd : p∣r+1) : ¬16∣p+1 := by
  interval_cases t
  · apply table_row (F:=2^(2^0)+1) [(3,[2,2])] rp pp rd pd (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by norm_num, by decide, ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩⟩⟩
  · apply table_row (F:=2^(2^1)+1) [(5,[2,3])] rp pp rd pd (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by norm_num, by decide, ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩⟩⟩
  · apply table_row (F:=2^(2^2)+1) [(17,[2,3,3])] rp pp rd pd (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by norm_num, by decide, ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩⟩⟩
  · apply table_row (F:=2^(2^3)+1) [(257,[2,3,43])] rp pp rd pd (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by norm_num, by decide, ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩⟩⟩
  · apply table_row (F:=2^(2^4)+1) [(65537,[2,3,3,11,331])] rp pp rd pd (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨prime_65537, by decide, ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩⟩⟩
  · apply table_row (F:=2^(2^5)+1) [(641,[2,3,107]),(6700417,[2,3350209])] rp pp rd pd (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨⟨by norm_num, by decide, ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩⟩⟩, ⟨prime_6700417, by decide, ⟨⟨by norm_num, by decide⟩, ⟨prime_3350209, by decide⟩⟩⟩⟩
  · apply table_row (F:=2^(2^6)+1) [(274177,[2,137089]),(67280421310721,[2,3,3,109,18401,1863581])] rp pp rd pd (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨⟨prime_274177, by decide, ⟨⟨by norm_num, by decide⟩, ⟨prime_137089, by decide⟩⟩⟩, ⟨prime_67280421310721, by decide, ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨prime_1863581, by decide⟩⟩⟩⟩
  · apply table_row (F:=2^(2^7)+1) [(59649589127497217,[2,3,733,13562889751591]),(5704689200685129054721,[2,7,407477800048937789623])] rp pp rd pd (by decide)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨⟨prime_59649589127497217, by decide, ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨prime_13562889751591, by decide⟩⟩⟩, ⟨prime_5704689200685129054721, by decide, ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨prime_407477800048937789623, by decide⟩⟩⟩⟩

/-- For a proper prime factor of a Fermat number beyond F7, bound the 2-adic valuation of the cofactor expression after the Jacobi test. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ q ∈ S, (1 + q).factorization 2) = a + 1 →
      ∀ p ∈ S, ∀ r ∈ S, p < r → p%8=7 → r%4=1 →
      2^(a.factorization 2+1) ∣ r-1 → r ∣ 2^a+1 →
      let e := orderOf (2:ZMod r)/2
      8 ≤ a.factorization 2 → e=2^(a.factorization 2) →
      ∀ k w : ℕ, 2*p*k=r+1 → r*w=2^e+1 → 1<w →
      2^(min (a.factorization 2) (((2*k+1)*w+1).factorization 2-1)) ∣ k+1 →
      jacobiSym (2*(k:ℤ)) ((w+1)/2) = -1 →
        ((2*k+1)*w+1).factorization 2 ≤ B

/-- For an order with nontrivial odd part, bound the same two-cofactor expression at the least binary exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ q ∈ S, (1 + q).factorization 2) = a + 1 →
      ∀ p ∈ S, ∀ r ∈ S, p < r → p%8=7 → r%4=1 →
      2^(a.factorization 2+1) ∣ r-1 → r ∣ 2^a+1 →
      let e := orderOf (2:ZMod r)/2
      (∃ d : ℕ, 1<d ∧ Odd d ∧ d∣a ∧ e=2^(a.factorization 2)*d) →
      ∀ k w : ℕ, 2*p*k=r+1 → r*w=2^e+1 → 1<w →
      2^(min (a.factorization 2) (((2*k+1)*w+1).factorization 2-1)) ∣ k+1 →
      jacobiSym (2*(k:ℤ)) ((w+1)/2) = -1 →
        ((2*k+1)*w+1).factorization 2 ≤ B

lemma even_half {a e k : ℕ} (ev : Even a) (ko : Odd k) (ak : a=e*k) : Even e := by
  rw [ak] at ev
  exact (Nat.even_mul.mp ev).resolve_right (Nat.not_even_iff_odd.mpr ko)

/-- Both cofactor estimates are necessary for the original bound. -/
theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro c oddc powerful size lowc
    obtain ⟨V,bound⟩ := parent c oddc powerful size lowc
    refine ⟨V+1,?_⟩
    intro a S b u a5 evena sc sub primes balance sum p hp r hr lt p8 r4 dyadic rd e high pure k w link seed _ _ _
    have pp := (primes p hp).1
    have rp := (primes r hr).1
    obtain ⟨ep,_,_,z,d,zo,az,_,_⟩ := least_layer rp r4 (by omega) rd
    have hh := (height_from_cofactors pp p8 r4 (even_half evena zo az) ep seed link).2.2
    have div : 2*p∣r+1 := ⟨k,link.symm⟩
    have two : 2≤(1+p).factorization 2 := by
      apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
      change 4∣1+p
      omega
    have orig := bound a S a5 evena sc sub primes balance sum p hp (by omega) two
      ⟨r,hr,lt,div,rd,r4,dyadic⟩
    rw [Nat.add_comm 1 p] at orig
    exact hh.trans_le (Nat.succ_le_succ orig)
  · intro c oddc powerful size lowc
    obtain ⟨V,bound⟩ := parent c oddc powerful size lowc
    refine ⟨V+1,?_⟩
    intro a S b u a5 evena sc sub primes balance sum p hp r hr lt p8 r4 dyadic rd e layer k w link seed _ _ _
    have pp := (primes p hp).1
    have rp := (primes r hr).1
    obtain ⟨ep,_,_,z,d,zo,az,_,_⟩ := least_layer rp r4 (by omega) rd
    have hh := (height_from_cofactors pp p8 r4 (even_half evena zo az) ep seed link).2.2
    have div : 2*p∣r+1 := ⟨k,link.symm⟩
    have two : 2≤(1+p).factorization 2 := by
      apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
      change 4∣1+p
      omega
    have orig := bound a S a5 evena sc sub primes balance sum p hp (by omega) two
      ⟨r,hr,lt,div,rd,r4,dyadic⟩
    rw [Nat.add_comm 1 p] at orig
    exact hh.trans_le (Nat.succ_le_succ orig)


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.H1 := by
  intro first second c oddc powerful size lowc
  obtain ⟨X,hX⟩ := first c oddc powerful size lowc
  obtain ⟨Y,hY⟩ := second c oddc powerful size lowc
  refine ⟨max 3 (max X Y - 1),?_⟩
  intro a S b u a5 evena sc sub primes balance sum p hp p4 two witness
  obtain ⟨r,hr,lt,div,rd,r4,dyadic⟩ := witness
  rw [Nat.add_comm 1 p]
  by_cases low : (p+1).factorization 2 ≤ 3
  · exact low.trans (le_max_left _ _)
  have p8 : p%8=7 := by
    have h : 2^3 ∣ p+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr (by omega : 3≤(p+1).factorization 2)
    change 8∣p+1 at h
    omega
  have pp := (primes p hp).1
  have rp := (primes r hr).1
  let e := orderOf (2:ZMod r)/2
  obtain ⟨ep,_,short,z,d,zo,az,od,ed⟩ := least_layer rp r4 (by omega) rd
  obtain ⟨k,lk⟩ := div
  obtain ⟨w,ws⟩ := short
  have evene := even_half evena zo az
  have ch := (cofactor_character pp p8 r4 evene ep ws.symm lk.symm).2.2
  obtain ⟨wlarge,_,ht⟩ := height_from_cofactors pp p8 r4 evene ep ws.symm lk.symm
  have residue := cofactor_residue rp.pos dyadic (Nat.ordProj_dvd (p+1) 2) lk.symm
  have sieve : 2^(min (a.factorization 2) (((2*k+1)*w+1).factorization 2-1)) ∣ k+1 := by
    rw [ht, Nat.add_sub_cancel]
    exact residue
  have result : ((2*k+1)*w+1).factorization 2 ≤ max X Y := by
    by_cases trivialLayer : d=1
    · have pure : e=2^(a.factorization 2) := by simpa only [trivialLayer,mul_one] using ed
      have large : 8≤a.factorization 2 := by
        by_contra! hh
        have rsmall : r∣2^(2^a.factorization 2)+1 := pure ▸ (show r∣2^e+1 from ⟨w,ws⟩)
        have pd : p∣r+1 := ⟨2*k,by rw [lk]; ring⟩
        have bad := low_fermat (by omega : a.factorization 2≤7) rp pp rsmall pd
        apply bad
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
          (by omega : 4≤(p+1).factorization 2)
      exact (hX a S a5 evena sc sub primes balance sum p hp r hr lt p8 r4 dyadic rd
        large pure k w lk.symm ws.symm wlarge sieve ch).trans (le_max_left _ _)
    · have dpos : 0<d := by obtain ⟨l,hl⟩ := od; omega
      have da : d∣a := ⟨2^(a.factorization 2)*z,by
        calc
          a = e*z := az
          _ = _ := by change (orderOf (2:ZMod r)/2)*z=_; rw [ed]; ring⟩
      exact (hY a S a5 evena sc sub primes balance sum p hp r hr lt p8 r4 dyadic rd
        ⟨d,by omega,od,da,ed⟩ k w lk.symm ws.symm wlarge sieve ch).trans (le_max_right _ _)
  rw [ht] at result
  exact (by omega : (p+1).factorization 2 ≤ max X Y - 1).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R1
