import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1
import Mathlib
/-! A cubic donor q in the nonlinear nine-supplier branch satisfies v₃(q+1)=1.
At every depth h≥2 up to v₃(v_q(n)), its reduced cubic block B differs from
one by a multiple of exactly 3^h. Its next ternary digit is minus (q+1)/3
modulo three. All prime factors r of B have ord_r(-q)=3^h. Some such r must
also have v₃(r−1)=h and 3∤v_r(B), because cubing raises the congruence depth.
Thus the strata of forced primes are disjoint across depths for all donors at
once. Double counting their incidence multiplicities gives at least |Q| total
target valuation in each common stratum. At least half is carried by simple
primes or by repeated primes. The two hypotheses bound the number of strata
of the respective kinds in an initial range shared by all cubic donors.

The signed-order argument inside any_factor follows @Acelogic's parent
reduction. Credit: @perturbedmuffin. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H2_R1
open Finset

namespace TernaryDigit
/-- The first nonzero ternary digit of a cubic lift is unchanged at every level. -/
theorem lift_unit {q : ℕ} (h : q%3=2) (k : ℕ) :
    ∃ u, q^(3^k)+1=3^(k+1)*u ∧ u%3=((q+1)/3)%3 := by
  induction k with
  | zero =>
    refine ⟨(q+1)/3,?_,rfl⟩
    simp only [pow_zero,pow_one]
    omega
  | succ k ih =>
    obtain ⟨u,eu,um⟩ := ih
    let x := q^(3^k)
    let t := x/3
    have div : 3∣x+1 := ⟨3^k*u,by dsimp [x]; rw [eu,pow_succ]; ring⟩
    have xt : x=3*t+2 := by dsimp [t]; omega
    let b := 3*(t*(t+1))+1
    have cubic : x^3+1=(x+1)*(3*b) := by rw [xt]; dsimp [b]; ring
    refine ⟨u*b,?_,?_⟩
    · rw [pow_succ 3 k,pow_mul]
      change x^3+1=3^(k+1+1)*(u*b)
      rw [cubic,show x+1=3^(k+1)*u from eu,pow_succ]
      ring
    · have bm : b%3=1 := by dsimp [b]; omega
      rw [Nat.mul_mod,bm,mul_one,Nat.mod_mod,um]

/-- The primitive cubic block differs from one by a multiple of precisely 3^(j+2).
The normalized digit is the negative of the donor's first nonzero digit. -/
theorem block_digit {q : ℕ} (res : q%3=2) (not8 : q%9≠8) (j : ℕ) :
    let x := q^(3^(j+1))
    let t := x/3
    let b := 3*(t*(t+1))+1
    ∃ v, b=1+3^(j+2)*v ∧ v%3=(2*((q+1)/3))%3 ∧ ¬3∣v := by
  dsimp only
  obtain ⟨u,eu,um⟩ := lift_unit res (j+1)
  let x := q^(3^(j+1))
  let t := x/3
  have nine : 9∣x+1 := ⟨3^j*u,by dsimp [x]; rw [eu,pow_succ 3 (j+1),pow_succ 3 j]; ring⟩
  have xt : x=3*t+2 := by dsimp [t]; omega
  have tm : t%3=2 := by omega
  have u0 : ¬3∣u := by omega
  refine ⟨t*u,?_,?_,?_⟩
  · change 3*(t*(t+1))+1 = 1+3^(j+2)*(t*u)
    have e : 3^(j+2)*u=3*t+3 := by change x+1=3^(j+2)*u at eu; omega
    calc _ = 1+t*(3*t+3) := by ring
         _ = _ := by rw [← e]; ring
  · rw [Nat.mul_mod t u,tm,um]; omega
  · exact fun d => (Nat.prime_three.dvd_mul.mp d).elim (by omega) u0

theorem primitive_factor {B j : ℕ} (nb : B≠0) (exactDigit : ¬3^(j+2)∣B-1)
    (low : ∀ r∈B.primeFactors, 3^(j+1)∣r-1) :
    ∃ r∈B.primeFactors, ¬3^(j+2)∣r-1 ∧ ¬3∣B.factorization r := by
  by_contra! h
  have each (r : ℕ) (hr : r∈B.primeFactors) : r^B.factorization r ≡ 1 [MOD 3^(j+2)] := by
    have rp := (Nat.prime_of_mem_primeFactors hr).pos
    by_cases hi : 3^(j+2)∣r-1
    · have m := (Nat.modEq_iff_dvd' (by omega : 1≤r)).mpr hi
      simpa using m.symm.pow (B.factorization r)
    obtain ⟨e,ee⟩ := h r hr hi
    obtain ⟨t,rt⟩ := low r hr
    have r1 : r=1+3*3^j*t := by rw [pow_succ,mul_comm (3^j) 3] at rt; omega
    have cube : r^3 = 1+3^(j+2)*(t+3*3^j*t^2+3*(3^j)^2*t^3) := by
      rw [r1,pow_succ 3 (j+1),pow_succ 3 j]
      ring
    have mc : r^3 ≡ 1 [MOD 3^(j+2)] := by rw [cube]; exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl 1) |>.symm
    rw [ee,pow_mul]
    simpa using mc.pow e
  have prod := Nat.ModEq.prod each
  rw [←Nat.prod_primeFactors_pow_factorization nb,prod_const_one] at prod
  exact exactDigit ((Nat.modEq_iff_dvd' (by omega : 1≤B)).mp prod.symm)
end TernaryDigit

namespace TernaryDigit
theorem any_factor {q r : ℕ} (hq3 : q%3=2) (hoq : Odd q) (j : ℕ)
    (hr : r.Prime) (hru : r ∣ 3*((q^(3^j)/3)*(q^(3^j)/3+1))+1) :
    r≠2 ∧ r≠3 ∧ r∣1+q^(3^(j+1)) ∧ orderOf (-(q:ZMod r))=3^(j+1) ∧ 3^(j+1)∣r-1 := by
  let x := q ^ (3 ^ j)
  have hod : Odd (3 ^ j : ℕ) := (by decide : Odd (3 : ℕ)).pow
  have hxodd : Odd x := hoq.pow
  have hx3 : 3 ∣ x + 1 := (by omega : 3 ∣ q+1).trans
    (by simpa [x] using hod.nat_add_dvd_pow_add_pow q 1)
  let t := x / 3
  have hxt : x = 3*t+2 := by dsimp [t]; omega
  let u := 3*(t*(t+1))+1
  have hu3 : u % 3 = 1 := by dsimp [u]; omega
  have hu2 : u % 2 = 1 := by
    obtain ⟨v,hv⟩ := hxodd
    have ht : t % 2 = 1 := by omega
    have ht' : (t + 1) % 2 = 0 := by omega
    dsimp [u]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod t (t+1), ht']
    simp
  change r∣u at hru
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hr3 : r ≠ 3 := by rintro rfl; omega
  have hfac : 1 + x^3 = (x+1) * (3*u) := by rw [hxt]; dsimp [u]; ring
  have hcube : r ∣ 1 + x^3 := hfac ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hru _) _
  have htopDiv : r ∣ 1 + q ^ (3 ^ (j+1)) := by simpa [x,pow_succ 3 j,pow_mul] using hcube
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let y : ZMod r := -(q : ZMod r)
  have top : y^(3^(j+1)) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr htopDiv
    push_cast at hz
    change (-(q : ZMod r))^(3^(j+1)) = 1
    rw [((by decide : Odd (3 : ℕ)).pow : Odd (3^(j+1) : ℕ)).neg_pow]
    linear_combination -hz
  have low : y^(3^j) ≠ 1 := by
    intro hy
    change (-(q : ZMod r))^(3^j) = 1 at hy
    rw [hod.neg_pow] at hy
    have hxu : (x : ZMod r)^2 - x + 1 = 3*(u : ZMod r) := by
      have hnat : x^2 + 1 = 3*u + x := by rw [hxt]; dsimp [u]; ring
      have hz := congrArg (fun z : ℕ => (z : ZMod r)) hnat
      push_cast at hz
      linear_combination hz
    have hu := (ZMod.natCast_eq_zero_iff ..).mpr hru
    have hx : (x : ZMod r) = -1 := by
      dsimp [x]
      push_cast
      linear_combination -hy
    rw [hx,hu] at hxu
    have hd : r ∣ 3 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; linear_combination hxu)
    exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hd)
  have horder : orderOf y = 3^(j+1) := orderOf_eq_prime_pow low top
  have hy : y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : (3 : ℕ)^(j+1) ≠ 0)] at top
    exact zero_ne_one top
  have hd : 3^(j+1) ∣ r-1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hy
  exact ⟨hr2,hr3,htopDiv,horder,hd⟩
end TernaryDigit

namespace TernaryDigit
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
theorem exact_donor {q n j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q∈n.primeFactors)
    (q2 : q≠2) (res : q%3=2) (not8 : q%9≠8) (odd : Odd (n.factorization q))
    (deep : 3^(j+2)∣n.factorization q) :
    ∃ r∈n.primeFactors, r≠2 ∧ r≠3 ∧ (r-1).factorization 3=j+2 ∧
      orderOf (-(q:ZMod r))=3^(j+2) ∧ r∣1+q^n.factorization q ∧
      ¬3∣(3*((q^(3^(j+1))/3)*(q^(3^(j+1))/3+1))+1).factorization r := by
  let x := q^(3^(j+1))
  let t := x/3
  let B := 3*(t*(t+1))+1
  have qodd := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two q2
  obtain ⟨v,hv,_,nov⟩ := block_digit res not8 j
  change B=1+3^(j+2)*v at hv
  have exactDigit : ¬3^(j+3)∣B-1 := by
    rw [show B-1=3^(j+2)*v by omega,pow_succ 3 (j+2)]
    exact fun h => nov ((Nat.mul_dvd_mul_iff_left (by positivity : 0<3^(j+2))).mp h)
  have facts (r : ℕ) (hr : r∈B.primeFactors) := any_factor res qodd (j+1)
        (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  obtain ⟨r,hr,upper,nocube⟩ := primitive_factor (j:=j+1) (by dsimp [B]; omega : B≠0)
    exactDigit (fun r hr => (facts r hr).2.2.2.2)
  obtain ⟨r2,r3,d,order,low⟩ := facts r hr
  have pr := Nat.prime_of_mem_primeFactors hr
  have nz : r-1≠0 := by have := pr.two_le; omega
  have l := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp low
  have u : (r-1).factorization 3<j+3 := lt_of_not_ge (fun h =>
    upper ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr h))
  obtain ⟨a,ea⟩ := deep
  have oa := (Nat.odd_mul.mp (ea ▸ odd)).2
  change r∣1+q^(3^(j+2)) at d
  have plus : r∣1+q^n.factorization q := d.trans (by rw [ea,pow_mul]; simpa [add_comm] using oa.nat_add_dvd_pow_add_pow (q^(3^(j+2))) 1)
  have rn := dvd_of_dvd_two_mul (cop2 pr r2) (dvd_two_mul_of_src hn hq plus)
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨pr,rn,hn.2.ne'⟩,r2,r3,by omega,order,plus,nocube⟩
end TernaryDigit

namespace TernaryDigit
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
theorem capacity {n j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Q : Finset ℕ)
    (sub : Q⊆n.primeFactors) (good : ∀ q∈Q, q≠2 ∧ q%3=2 ∧ q%9≠8 ∧ Odd (n.factorization q) ∧
      3^(j+2)∣n.factorization q) :
    let L := n.primeFactors.filter (fun r => (r-1).factorization 3=j+2)
    Q.card ≤ ∑ r∈L, n.factorization r := by
  let P := n.primeFactors
  let L := P.filter (fun r => (r-1).factorization 3=j+2)
  let w (q r : ℕ) := (1+q^n.factorization q).factorization r
  have col (r : ℕ) (hr : r∈L) : ∑ q∈P,w q r=n.factorization r := by
    have ne : 2≠r := by rintro rfl; have eq := (mem_filter.mp hr).2; simp at eq
    have h := congrArg (fun a : ℕ => a.factorization r) (prod_eq_two_mul hn)
    change (∏ p∈P, (1+p^n.factorization p)).factorization r = (2*n).factorization r at h
    rw [Nat.factorization_prod_apply (fun _ _ => by omega),Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_eq_of_ne (Ne.symm ne),zero_add] at h
    exact h
  have row (q : ℕ) (hq : q∈Q) : 1≤∑ r∈L,w q r := by
    obtain ⟨q2,rm,n8,od,deep⟩ := good q hq
    obtain ⟨r,hr,_,_,height,_,div,_⟩ := exact_donor hn (sub hq) q2 rm n8 od deep
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd (by omega : 1+q^n.factorization q≠0) div
    exact pos.trans_le (single_le_sum (fun x _ => Nat.zero_le (w q x)) (mem_filter.mpr ⟨hr,height⟩))
  calc
    Q.card = ∑ _q∈Q, (1:ℕ) := by simp
    _ ≤ ∑ q∈Q, ∑ r∈L,w q r := sum_le_sum row
    _ ≤ ∑ q∈P, ∑ r∈L,w q r := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ r∈L, ∑ q∈P,w q r := sum_comm
    _ = _ := sum_congr rfl col

theorem rich_stratum {n j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Q : Finset ℕ)
    (sub : Q⊆n.primeFactors) (good : ∀ q∈Q, q≠2 ∧ q%3=2 ∧ q%9≠8 ∧ Odd (n.factorization q) ∧
      3^(j+2)∣n.factorization q) :
    let L := n.primeFactors.filter (fun r => (r-1).factorization 3=j+2)
    Q.card ≤ 2*(L.filter (fun r => n.factorization r≤1)).card ∨
      Q.card ≤ 2*(∑ r∈L.filter (fun r => 1<n.factorization r), n.factorization r) := by
  let L := n.primeFactors.filter (fun r => (r-1).factorization 3=j+2)
  have split := sum_filter_add_sum_filter_not L (fun r => n.factorization r≤1) (fun r => n.factorization r)
  simp only [not_le] at split
  have low : (∑ r∈L.filter (fun r => n.factorization r≤1), n.factorization r) ≤
      (L.filter (fun r => n.factorization r≤1)).card := calc
    _ ≤ ∑ _∈L.filter (fun r => n.factorization r≤1), (1:ℕ) := sum_le_sum (fun r hr => (mem_filter.mp hr).2)
    _ = _ := by simp
  have cap := capacity hn Q sub good
  change Q.card ≤ ∑ r∈L,n.factorization r at cap
  change Q.card ≤ 2*(L.filter _).card ∨ Q.card ≤ 2*(∑ r∈L.filter _,n.factorization r)
  omega
end TernaryDigit

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9∣n →
    (∃ z : ℕ, z.Prime ∧ z≠2 ∧ z≠3 ∧ z^2∣n) → Even (padicValNat 2 n) →
    (∀ q∈n.primeFactors, q%9=8 → ¬Odd (n.factorization q)) →
    let Q := n.primeFactors.filter (fun q => q≠2 ∧ q%3=2 ∧ Odd (n.factorization q) ∧ 3∣n.factorization q)
    let L (j : ℕ) := n.primeFactors.filter (fun r => (r-1).factorization 3=j+2)
    Q.Nonempty → ∀ k : ℕ, (∀ q∈Q, 3^(k+2)∣n.factorization q) →
      ((range (k+1)).filter (fun j => Q.card ≤ 2*(L j |>.filter (fun r => n.factorization r≤1)).card)).card ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9∣n →
    (∃ z : ℕ, z.Prime ∧ z≠2 ∧ z≠3 ∧ z^2∣n) → Even (padicValNat 2 n) →
    (∀ q∈n.primeFactors, q%9=8 → ¬Odd (n.factorization q)) →
    let Q := n.primeFactors.filter (fun q => q≠2 ∧ q%3=2 ∧ Odd (n.factorization q) ∧ 3∣n.factorization q)
    let L (j : ℕ) := n.primeFactors.filter (fun r => (r-1).factorization 3=j+2)
    Q.Nonempty → ∀ k : ℕ, (∀ q∈Q, 3^(k+2)∣n.factorization q) →
      ((range (k+1)).filter (fun j => Q.card ≤ 2*(∑ r∈(L j).filter (fun r => 1<n.factorization r), n.factorization r))).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1.H2 := by
  classical
  rintro ⟨A,simple⟩ ⟨B,repeated⟩
  refine ⟨A+B+1,?_⟩
  intro n hn nine other ev no8 donor
  let Q := n.primeFactors.filter (fun q => q≠2 ∧ q%3=2 ∧ Odd (n.factorization q) ∧ 3∣n.factorization q)
  let L (j : ℕ) := n.primeFactors.filter (fun r => (r-1).factorization 3=j+2)
  let k := A+B
  have nex : Q.Nonempty := by
    obtain ⟨q,hq,conds⟩ := donor
    exact ⟨q,mem_filter.mpr ⟨hq,conds⟩⟩
  by_contra! none
  have deep : ∀ q∈Q, 3^(k+2)∣n.factorization q := by
    intro q hq
    obtain ⟨mem,ne,res,od,d⟩ := mem_filter.mp hq
    have ep := (Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    apply (Nat.prime_three.pow_dvd_iff_le_factorization ep.ne').mpr
    exact none q mem ne res od d
  let U := range (k+1)
  let S := U.filter (fun j => Q.card ≤ 2*(L j |>.filter (fun r => n.factorization r≤1)).card)
  let R := U.filter (fun j => Q.card ≤ 2*(∑ r∈(L j).filter (fun r => 1<n.factorization r), n.factorization r))
  have s : S.card≤A := simple n hn nine other ev no8 nex k deep
  have r : R.card≤B := repeated n hn nine other ev no8 nex k deep
  have covers : U⊆S∪R := by
    intro j hj
    have jl : j≤k := by have h := mem_range.mp hj; omega
    have rich := TernaryDigit.rich_stratum (j:=j) hn Q (filter_subset _ _) (by
      intro q hq
      obtain ⟨mem,ne,res,od,_⟩ := mem_filter.mp hq
      exact ⟨ne,res,fun h => no8 q mem h od,od,
        (pow_dvd_pow 3 (by omega : j+2≤k+2)).trans (deep q hq)⟩)
    rcases rich with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)
  have h := (card_le_card covers).trans ((card_union_le ..).trans (Nat.add_le_add s r))
  change (range (k+1)).card≤k at h
  rw [card_range] at h
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H2_R1
