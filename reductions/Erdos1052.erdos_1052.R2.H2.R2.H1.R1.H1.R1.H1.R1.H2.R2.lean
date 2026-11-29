import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Bound the number of prime factors, counted with multiplicity, of the depth
s=v₂(a) by an explicit function of the fixed odd core c. A prime-power
divisor of s gives a distinct prime of 2^s−1. Each prime ℓ≥5 of that
Mersenne number gives a different prime q≡3 (mod 8) dividing F+1, where
F=2^(2^s)+1. In fact −2 has order ℓ modulo q and q is a primitive root
modulo F. Two steps of the unitary-product balance bound the number of these
q by 2ω(c)+Ω(c)+2(v₃(c)+1). Hence every fixed smooth-depth family is
bounded. The residual questions have prime-power depth or depth with at
least two distinct prime factors, with the largest prime exceeding c+2 and
all multiplicities constrained by the displayed bound.

The signed-order and balance helpers adapt @KevinBigham’s merged reduction
#62988, credited there to @cbastean, @chrisneeley, @596050, @ayutaz and
@aroth01. The prime-power injection adapts @Pixelstorm44 (cc38a47b9d).
The Fermat divisor belongs to the simple support by @cbastean’s #49293.
-/

-- uses note #290923
-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R2
-- Credit: @perturbedmuffin

namespace FermatSuccessor
open Finset
theorem reciprocal {F q t : ℕ} (hf : F.Prime) (shape : F=2^(t+1)+1)
    (ht : 0<t) (hq : q.Prime) (q2 : q≠2) (dq : q∣F+1) :
    orderOf (q : ZMod F) = F-1 ↔ q%4=3 := by
  let : Fact F.Prime := ⟨hf⟩
  let : Fact q.Prime := ⟨hq⟩
  have four : 4∣2^(t+1) := pow_dvd_pow 2 (show 2≤t+1 by omega)
  have f4 : F%4=1 := by omega
  have fn : F≠2 := by omega
  have nz : (q : ZMod F)≠0 := by
    intro h
    have same := (Nat.prime_dvd_prime_iff_eq hf hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have div : F∣F+1 := same ▸ dq
    exact hf.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl F)).mpr div)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dq
  push_cast at z
  have neg : (F : ZMod q) = -1 := eq_neg_of_add_eq_zero_left z
  have qr : IsSquare (q : ZMod F) ↔ q%4≠3 := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one f4 q2,neg,ZMod.exists_sq_eq_neg_one_iff]
  have half : F/2=2^t := by rw [shape,pow_succ]; omega
  have full : F-1=2^(t+1) := by omega
  have test := FiniteField.isSquare_iff (by rwa [ZMod.ringChar_zmod_n]) nz
  rw [ZMod.card,half] at test
  constructor
  · intro all
    by_contra b
    have d := orderOf_dvd_of_pow_eq_one (test.mp (qr.mpr b))
    rw [all,full,pow_succ] at d
    have h := Nat.le_of_dvd (by positivity : 0<2^t) d
    have pos : 0<2^t := by positivity
    omega
  · intro bad
    rw [full]
    apply orderOf_eq_prime_pow (p:=2) (n:=t)
    · intro h
      exact qr.mp (test.mpr h) bad
    · rw [←full]; exact ZMod.pow_card_sub_one_eq_one nz

private theorem prime_three_mod_four {m : ℕ} (hm : m%4=3) :
    ∃ q, q.Prime ∧ q∣m ∧ q%4=3 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime q h => exact ⟨q,h,dvd_refl q,hm⟩
  | mul a b ha hb =>
    have val := Nat.mul_mod a b 4
    have da : a%4≤3 := by omega
    have db : b%4≤3 := by omega
    have cases : a%4=3 ∨ b%4=3 := by
      by_contra! no
      interval_cases va : a%4 <;> interval_cases vb : b%4 <;> simp_all
    rcases cases with left|right
    · obtain ⟨q,hq,d,res⟩ := ha left
      exact ⟨q,hq,dvd_mul_of_dvd_left d _,res⟩
    · obtain ⟨q,hq,d,res⟩ := hb right
      exact ⟨q,hq,dvd_mul_of_dvd_right d _,res⟩

private theorem rank {ℓ q : ℕ} (hp : q.Prime) (q3 : q≠3) (hl : ℓ.Prime) (odd : Odd ℓ)
    (div : q∣2^ℓ+1) : orderOf (-2 : ZMod q)=ℓ := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  have pow : (-2 : ZMod q)^ℓ=1 := by rw [odd.neg_pow]; linear_combination -z
  have ne : (-2 : ZMod q) ≠ 1 := by
    intro h
    have d : q∣3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by push_cast; linear_combination -h)
    exact q3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d)
  exact ((Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left
    (fun h => ne (orderOf_eq_one_iff.mp h))

theorem labeled_root {s ℓ : ℕ} (hs : 1 ≤ s) (hf : (2^(2^s)+1).Prime)
    (hl : ℓ.Prime) (large : 5≤ℓ) (dl : ℓ∣2^s-1) :
    ∃ q : ℕ, q.Prime ∧ q≠3 ∧ q%8=3 ∧ q∣(2^(2^s)+1)+1 ∧
      orderOf (-2 : ZMod q)=ℓ ∧ orderOf (q : ZMod (2^(2^s)+1))=2^(2^s) := by
  let A := 2^s
  have apos : 2≤A := Nat.le_self_pow (by omega) 2
  have even : 2∣A := dvd_pow_self 2 (by omega)
  have oddA : Odd (A-1) := Nat.odd_iff.mpr (by omega)
  have odd := hl.odd_of_ne_two (by omega)
  have three : 3∣2^ℓ+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨m,hm⟩ := three
  have four : 4∣2^ℓ := pow_dvd_pow 2 (show 2≤ℓ by omega)
  have m4 : m%4=3 := by omega
  have no3 : ¬3∣m := by
    intro dv
    have nine : 9∣2^ℓ+1 := hm ▸ Nat.mul_dvd_mul_left 3 dv
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr nine
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at z
    have po : (-2:ZMod 9)^ℓ=1 := by rw [odd.neg_pow]; linear_combination -z
    have ord : orderOf (-2:ZMod 9)=3 := by
      apply orderOf_eq_prime_pow (p:=3) (n:=0) <;> decide
    exact (show 3≠ℓ by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp
      (ord ▸ orderOf_dvd_of_pow_eq_one po))
  obtain ⟨q,hq,d,res⟩ := prime_three_mod_four m4
  have q3 : q≠3 := fun eq => no3 (eq ▸ d)
  have q2 : q≠2 := by omega
  have qd : q∣2^ℓ+1 := hm ▸ d.trans (dvd_mul_left _ 3)
  obtain ⟨w,hw⟩ := dl
  have hw' : A-1=ℓ*w := hw
  have ow := (Nat.odd_mul.mp (hw' ▸ oddA)).2
  have fin : q∣(2^A+1)+1 := by
    have dvd : 2^ℓ+1 ∣ 2^(A-1)+1 := by
      rw [hw',pow_mul]; simpa only [one_pow] using ow.nat_add_dvd_pow_add_pow (2^ℓ) 1
    rw [show A=A-1+1 by omega,pow_succ]
    simpa only [Nat.add_mul,Nat.one_mul, Nat.mul_comm _ 2, Nat.mul_add,Nat.mul_one] using
      dvd_mul_of_dvd_left (qd.trans dvd) 2
  have shape : 2^A+1 = 2^(A-1+1)+1 := by rw [Nat.sub_add_cancel (by omega)]
  have ordq := (reciprocal hf shape (by omega) hq q2 fin).mpr res
  have mod8 : q%8=3 := by
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨v,hv⟩ := even
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr fin
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at z
    have sq : IsSquare (-2 : ZMod q) := by
      use (2 : ZMod q)^v
      rw [hv,show 2*v=v+v by omega,pow_add] at z
      linear_combination -z
    have poss := (ZMod.exists_sq_eq_neg_two_iff q2).mp sq
    omega
  exact ⟨q,hq,q3,mod8,fin,rank hq q3 hl odd qd,by simpa only [Nat.add_sub_cancel] using ordq⟩
end FermatSuccessor

namespace TwoStepBudget
open Finset
private lemma prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,hn⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨q,hq,hd,hm⟩ := ihx hx
      exact ⟨q,hq,dvd_mul_of_dvd_left hd _,hm⟩
    · have hy : y % 3 = 2 := by
        rw [Nat.mul_mod] at hn
        rcases (show x%3=0 ∨ x%3=1 by omega) with h | h
        · simp [h] at hn
        · simpa [h] using hn
      obtain ⟨q,hq,hd,hm⟩ := ihy hy
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hm⟩


private lemma paid_outside_support {a c u q x : ℕ} {S : Finset ℕ}
    (primes : ∀ s ∈ S, s.Prime) (hx : x ∈ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s))
    (prime : q.Prime) (q2 : q ≠ 2) (outside : q ∉ S) (div : q ∣ 1+x) : q ∣ c := by
  have rhs := (div.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) hx)).mul_left u
  rw [bal] at rhs
  have notTwo : ¬q ∣ 2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have notS : ¬q ∣ ∏ s ∈ S, s := by
    intro h
    obtain ⟨s,hs,hd⟩ := (prime.prime.dvd_finsetProd_iff id).mp h
    exact outside (((Nat.prime_dvd_prime_iff_eq prime (primes s hs)).mp hd).symm ▸ hs)
  exact (prime.dvd_mul.mp ((prime.dvd_mul.mp ((prime.dvd_mul.mp rhs).resolve_right notS)).resolve_left notTwo)).resolve_left
    (fun h => notTwo (prime.dvd_of_dvd_pow h))


private theorem incoming {k c u p : ℕ} {S : Finset ℕ}
    (hc : 0<c) (hu : 0<u) (hp : p.Prime) (p2 : p≠2)
    (pr : ∀ r∈S,r.Prime)
    (bal : u*(∏ r∈S,(1+r))=(2*(2^k*c))*(∏ r∈S,r)) :
    (S.filter (fun r => p∣1+r)).card ≤ c.factorization p + (if p ∈ S then 1 else 0) := by
  classical
  let P := S.filter (fun r => p∣1+r)
  have pd : p^P.card∣(∏ r∈S,(1+r)) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun r hr => (mem_filter.mp hr).2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  have dvd := pd.mul_left u
  rw [bal] at dvd
  have nz : ∀ r∈S,r≠0 := fun r hr => (pr r hr).ne_zero
  have sn := Finset.prod_ne_zero_iff.mpr nz
  have low := (hp.pow_dvd_iff_le_factorization (by positivity : (2*(2^k*c))*(∏r∈S,r) ≠0)).mp dvd
  have val : (∏ r∈S,r).factorization p = if p∈S then 1 else 0 := by
    rw [Nat.factorization_prod_apply nz]
    calc
      _ = ∑ r∈S, if r=p then 1 else 0 := by
        apply sum_congr rfl
        intro r hr
        rw [(pr r hr).factorization]
        by_cases e : r=p <;> simp [e]
      _ = _ := by simp
  have out2 : ¬p∣2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have cop : ¬p∣2*2^k := fun d =>
    (hp.dvd_mul.mp d).elim out2 (fun h => out2 (hp.dvd_of_dvd_pow h))
  rw [←Nat.mul_assoc 2 (2^k) c,Nat.factorization_mul (by positivity) sn,
    Finsupp.add_apply,val,Nat.factorization_mul (by positivity) hc.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop,zero_add] at low
  exact low

theorem cardinal {k c u F : ℕ} {S : Finset ℕ} (hc : 0<c) (hu : 0<u) (odd : Odd c) (s2 : 2∉S)
    (pr : ∀ r∈S,r.Prime ∧ ¬r∣c) (fmem : F∈S)
    (bal : u*(∏r∈S,(1+r))=(2*(2^k*c))*(∏r∈S,r)) :
    ((1+F).primeFactors.filter (fun q => q≠3 ∧ q%8=3)).card ≤
      2*c.primeFactors.card + (∑ p∈c.primeFactors,c.factorization p) + 2*(c.factorization 3+1) := by
  classical
  let P (p : ℕ) := S.filter (fun r => p∣1+r)
  let E := c.primeFactors
  let H := P 3
  have prs := fun r hr => (pr r hr).1
  have send {r q : ℕ} (hr : r∈S) (hq : q.Prime) (q2 : q≠2) (d : q∣1+r) : q∈E ∨ q∈S := by
    by_cases mem : q∈S
    · exact Or.inr mem
    · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hq,paid_outside_support prs hr bal hq q2 mem d,hc.ne'⟩)
  have inc {p : ℕ} (hp : p.Prime) (p2 : p≠2) :
      (P p).card ≤ c.factorization p + (if p∈S then 1 else 0) := incoming hc hu hp p2 prs bal
  have h3 := inc Nat.prime_three (by decide)
  have hH : H.card ≤ c.factorization 3+1 := by dsimp [H]; split_ifs at h3 <;> omega
  have subset : (1+F).primeFactors.filter (fun q => q≠3 ∧ q%8=3) ⊆
      (E ∪ H) ∪ (E.biUnion P ∪ H.biUnion P) := by
    intro q hh
    obtain ⟨d,q3,q8⟩ := mem_filter.mp hh
    have hp := Nat.prime_of_mem_primeFactors d
    rcases send fmem hp (by omega) (Nat.dvd_of_mem_primeFactors d) with e|s
    · exact mem_union_left _ (mem_union_left _ e)
    by_cases three : 3∣1+q
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨s,three⟩))
    have qmod : q%3≠0 := fun eq => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero eq)).symm
    have qOne : q%3=1 := by omega
    let m := (1+q)/4
    have form : 1+q=4*m := by dsimp [m]; omega
    have res : m%3=2 := by
      have eq := congrArg (fun n : ℕ => n%3) form
      change (1+q)%3=(4*m)%3 at eq
      rw [Nat.add_mod,Nat.mul_mod,qOne] at eq
      norm_num at eq
      omega
    obtain ⟨r,hr,dm,mod3⟩ := prime_two_mod_three res
    have r2 : r≠2 := by rintro rfl; dsimp [m] at dm; omega
    have dd : r∣1+q := dm.trans ⟨4,by omega⟩
    have memP : q∈P r := mem_filter.mpr ⟨s,dd⟩
    apply mem_union_right
    rcases send s hr r2 dd with e|ins
    · exact mem_union_left _ (mem_biUnion.mpr ⟨r,e,memP⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨ins,by omega⟩,memP⟩)
  have two : 2∉E := fun h => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  have ecap : (E.biUnion P).card ≤ ∑ p∈E,c.factorization p := by
    apply card_biUnion_le.trans (sum_le_sum _)
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have out : p∉S := fun s => (pr p s).2 (Nat.dvd_of_mem_primeFactors hp)
    simpa [out] using inc prime (fun eq => two (eq ▸ hp))
  have hcap : (H.biUnion P).card ≤ H.card := by
    apply card_biUnion_le.trans
    calc
      ∑ r∈H,(P r).card ≤ ∑ _r∈H,1 := by
        apply sum_le_sum
        intro r hr
        have s := (mem_filter.mp hr).1
        have nr := (pr r s).2
        have odd : r≠2 := fun e => s2 (e ▸ s)
        simpa [s,Nat.factorization_eq_zero_of_not_dvd nr] using inc (prs r s) odd
      _ = _ := by simp
  have a := (card_le_card subset).trans (card_union_le ..)
  have b := card_union_le E H
  have v := card_union_le (E.biUnion P) (H.biUnion P)
  dsimp [E] at *
  omega

end TwoStepBudget

namespace DepthBudget
open Finset
theorem prime_power_witness {t : ℕ} (ht : t.Prime) (e : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^(t^(e+1))-1 ∧ orderOf (2 : ZMod p)=t^(e+1) := by
  let b : ℕ := 2^(t^e)
  let g := ∑ i ∈ Finset.range t, b^i
  have bbig : 1<b := one_lt_pow' (by decide) (pow_ne_zero _ ht.ne_zero)
  have gb : b≤g := by
    simpa [g] using Finset.single_le_sum (f:=fun i : ℕ => b^i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr ht.one_lt)
  obtain ⟨p,hp,pg⟩ := Nat.exists_prime_and_dvd (show g≠1 by omega)
  let : Fact p.Prime := ⟨hp⟩
  have prod : g*(b-1) = 2^(t^(e+1))-1 := by
    rw [pow_succ t e, pow_mul]
    exact geom_sum_mul_of_one_le bbig.le _
  have dp : p ∣ 2^(t^(e+1))-1 := prod ▸ dvd_mul_of_dvd_left pg _
  have cast := (ZMod.natCast_eq_zero_iff _ p).mpr dp
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide) : 1≤2^(t^(e+1))),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at cast
  have bigPow := sub_eq_zero.mp cast
  have distinct : p≠t := by
    rintro rfl
    rw [ZMod.pow_card_pow] at bigPow
    exact one_ne_zero (α := ZMod p) (by linear_combination bigPow)
  have prior : (2 : ZMod p)^(t^e) ≠ 1 := by
    intro one
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr pg
    change ((∑ i ∈ Finset.range t, b^i : ℕ) : ZMod p)=0 at z
    push_cast [b] at z
    simp [one] at z
    exact distinct ((Nat.prime_dvd_prime_iff_eq hp ht).mp ((ZMod.natCast_eq_zero_iff t p).mp z))
  obtain ⟨v,hv,ho⟩ := (Nat.dvd_prime_pow ht).mp (orderOf_dvd_of_pow_eq_one bigPow)
  have ve : v=e+1 := by
    by_contra ne
    exact prior (orderOf_dvd_iff_pow_eq_one.mp (ho ▸ pow_dvd_pow t (show v≤e by omega)))
  exact ⟨p,hp,dp,ho.trans (by rw [ve])⟩

theorem omega_predecessor {s : ℕ} (hs : 0<s) :
    (∑ t∈s.primeFactors,s.factorization t) ≤ (2^s-1).primeFactors.card := by
  classical
  let D := s.primeFactors.sigma (fun t => Finset.range (s.factorization t))
  have nz : 2^s-1≠0 := by have h := Nat.le_self_pow hs.ne' 2; omega
  have layer (x : D) : ∃ p∈(2^s-1).primeFactors, orderOf (2 : ZMod p)=x.val.1^(x.val.2+1) := by
    obtain ⟨hmem,hj⟩ := mem_sigma.mp x.property
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hd := (hp.pow_dvd_iff_le_factorization hs.ne').mpr (Nat.succ_le_of_lt (mem_range.mp hj))
    obtain ⟨p,pr,divides,rank⟩ := prime_power_witness hp x.val.2
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨pr,divides.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd),nz⟩,rank⟩
  choose f mem rank using layer
  let g (x : D) : (2^s-1).primeFactors := ⟨f x,mem x⟩
  have inj : Function.Injective g := by
    intro x y eq
    have same : f x=f y := congrArg Subtype.val eq
    have hx := Nat.prime_of_mem_primeFactors (mem_sigma.mp x.property).1
    have hy := Nat.prime_of_mem_primeFactors (mem_sigma.mp y.property).1
    have ord := rank x
    rw [same,rank y] at ord
    obtain ⟨a,b⟩ := hy.pow_inj hx ord
    exact Subtype.ext (Sigma.ext a.symm (heq_of_eq b.symm))
  simpa [D,Finset.card_sigma] using Finset.card_le_card_of_injective inj

theorem depth_budget {s k c u : ℕ} {S : Finset ℕ} (hs : 0<s)
    (hc : 0<c) (hu : 0<u) (odd : Odd c) (s2 : 2∉S)
    (pr : ∀ r∈S,r.Prime ∧ ¬r∣c) (hf : (2^(2^s)+1).Prime) (fmem : 2^(2^s)+1∈S)
    (bal : u*(∏ r∈S,(1+r))=(2*(2^k*c))*(∏ r∈S,r)) :
    (∑ t∈s.primeFactors,s.factorization t) ≤
      2*c.primeFactors.card + (∑ p∈c.primeFactors,c.factorization p) + 2*(c.factorization 3+1)+1 := by
  classical
  let F := 2^(2^s)+1
  let L := (2^s-1).primeFactors
  let Q := (1+F).primeFactors.filter (fun q => q≠3 ∧ q%8=3)
  let E := L.erase 3
  have cover (l : ℕ) (hl : l∈E) : ∃ q∈Q, orderOf (-2:ZMod q)=l := by
    obtain ⟨n3,mem⟩ := mem_erase.mp hl
    have lp := Nat.prime_of_mem_primeFactors mem
    have d := Nat.dvd_of_mem_primeFactors mem
    have two : 2∣2^s := dvd_pow_self 2 hs.ne'
    have big := Nat.le_self_pow hs.ne' 2
    have n2 : l≠2 := by rintro rfl; omega
    have lo : 5≤l := by
      have hh := lp.two_le
      by_contra! small
      have : l=4 := by omega
      subst l; norm_num at lp
    obtain ⟨q,qp,q3,q8,dq,rank,_⟩ := FermatSuccessor.labeled_root hs hf lp lo d
    exact ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,by simpa only [F,Nat.add_comm 1] using dq,by positivity⟩,q3,q8⟩,rank⟩
  have sub : E ⊆ Q.image (fun p => orderOf (-2:ZMod p)) := by
    intro l hl
    obtain ⟨q,mem,ord⟩ := cover l hl
    exact mem_image.mpr ⟨q,mem,ord⟩
  have bound := TwoStepBudget.cardinal hc hu odd s2 pr fmem bal
  change Q.card ≤ _ at bound
  have count := (card_le_card sub).trans card_image_le
  have le : L.card ≤ E.card+1 := by
    dsimp [E]; by_cases h : 3∈L <;> simp [h] <;> omega
  exact (omega_predecessor hs).trans (le.trans (by omega))

theorem smooth_depth {s R X : ℕ} (hs : s≠0) (smooth : ∀ r∈s.primeFactors,r≤R)
    (cost : (∑ r∈s.primeFactors,s.factorization r)≤X) (pos : 0<R) : s≤R^X := by
  calc
    s = ∏ r∈s.primeFactors, r^s.factorization r := Nat.prod_primeFactors_pow_factorization hs
    _ ≤ ∏ r∈s.primeFactors, R^s.factorization r :=
      Finset.prod_le_prod' (fun r hr => Nat.pow_le_pow_left (smooth r hr) _)
    _ = R^(∑ r∈s.primeFactors,s.factorization r) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right pos cost
end DepthBudget

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R2
open Finset

/-- The depth is a power of one prime above the fixed core, of bounded exponent. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q∈c.primeFactors,2≤c.factorization q) →
    let limit := 2*c.primeFactors.card +
      (∑ p∈c.primeFactors,c.factorization p) + 2*(c.factorization 3+1)+1
    ∃ K T : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ q∈b.primeFactors,(1+q^b.factorization q)
    let F := 2^(2^padicValNat 2 a)+1
    (5≤a ∧ 4≤S.card ∧ S⊆Finset.Icc 3 u ∧ (∀ q∈S,q.Prime ∧ ¬q∣b) ∧
      u*(∏ q∈S,(1+q))=(2*b)*(∏ q∈S,q) ∧ F.Prime ∧ c<F ∧
      ∀ q k : ℕ,q.Prime → q≠2 → 2≤k → q^k∣F+1 → q^k∣c) → K<S.card → T<padicValNat 2 a →
    ∀ r e : ℕ, r.Prime → c+2<r → 0<e → e≤limit → padicValNat 2 a=r^e →
      a=2^(padicValNat 2 a)

/-- The depth has a largest prime above the core and a nontrivial coprime cofactor.
The total number of prime factors of the depth, counted with multiplicity, is bounded. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q∈c.primeFactors,2≤c.factorization q) →
    let limit := 2*c.primeFactors.card +
      (∑ p∈c.primeFactors,c.factorization p) + 2*(c.factorization 3+1)+1
    ∃ K T : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ q∈b.primeFactors,(1+q^b.factorization q)
    let F := 2^(2^padicValNat 2 a)+1
    (5≤a ∧ 4≤S.card ∧ S⊆Finset.Icc 3 u ∧ (∀ q∈S,q.Prime ∧ ¬q∣b) ∧
      u*(∏ q∈S,(1+q))=(2*b)*(∏ q∈S,q) ∧ F.Prime ∧ c<F ∧
      ∀ q k : ℕ,q.Prime → q≠2 → 2≤k → q^k∣F+1 → q^k∣c) → K<S.card → T<padicValNat 2 a →
    let s := padicValNat 2 a
    (∑ p∈s.primeFactors,s.factorization p)≤limit →
    ∀ r e m : ℕ, r.Prime → c+2<r → 0<e → e≤limit → 1 < m →
      r.Coprime m → (∀ p∈m.primeFactors,p<r) → s=r^e*m → a=2^s

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro pure mixed c hc powerful
  let limit := 2*c.primeFactors.card +
      (∑ p∈c.primeFactors,c.factorization p) + 2*(c.factorization 3+1)+1
  obtain ⟨K,T,one⟩ := pure c hc powerful
  obtain ⟨L,V,many⟩ := mixed c hc powerful
  refine ⟨max K L,max (max T V) ((c+2)^limit),?_⟩
  intro a S b u F ha card ks ts sub pr bal fp cf powers
  let s := padicValNat 2 a
  have ht : T<s := (le_max_left T V).trans_lt ((le_max_left ..).trans_lt ts)
  have hv : V<s := (le_max_right T V).trans_lt ((le_max_left ..).trans_lt ts)
  have huge : (c+2)^limit<s := (le_max_right ..).trans_lt ts
  have hs : 0<s := by omega
  have cand : (5≤a ∧ 4≤S.card ∧ S⊆Finset.Icc 3 u ∧ (∀ q∈S,q.Prime ∧ ¬q∣b) ∧
      u*(∏ q∈S,(1+q))=(2*b)*(∏ q∈S,q) ∧ F.Prime ∧ c<F ∧
      ∀ q k : ℕ,q.Prime → q≠2 → 2≤k → q^k∣F+1 → q^k∣c) := ⟨ha,card,sub,pr,bal,fp,cf,powers⟩
  have two : 2∉S := fun h => by have hh := (Finset.mem_Icc.mp (sub h)).1; omega
  have hpr (q : ℕ) (h : q∈S) : q.Prime ∧ ¬q∣c :=
    ⟨(pr q h).1,fun d => (pr q h).2 (dvd_mul_of_dvd_right d _)⟩
  have hfmem : F∈S :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.seed_prime_mem
      (by omega : 0<a) hc (fun q h => (pr q h).1) bal fp
      (fun d => cf.not_ge (Nat.le_of_dvd hc.pos d))
      (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd (by omega))
  have hu : 0<u := Finset.prod_pos (fun _ _ => by positivity)
  have bounded : (∑ p∈s.primeFactors,s.factorization p)≤limit :=
    DepthBudget.depth_budget hs hc.pos hu hc two hpr fp hfmem bal
  have ex : ∃ z∈s.primeFactors,c+2<z := by
    by_contra! smooth
    exact huge.not_ge (DepthBudget.smooth_depth hs.ne' smooth bounded (by omega))
  obtain ⟨z,hz,big⟩ := ex
  let r := s.primeFactors.max' ⟨z,hz⟩
  have rmem : r∈s.primeFactors := Finset.max'_mem _ _
  have rp := Nat.prime_of_mem_primeFactors rmem
  have rbig : c+2<r := big.trans_le (Finset.le_max' _ _ hz)
  let e := s.factorization r
  let m := s / r^e
  have rd := Nat.dvd_of_mem_primeFactors rmem
  have epos : 0<e := rp.factorization_pos_of_dvd hs.ne' rd
  have small : e≤limit := (Finset.single_le_sum (f:=fun p => s.factorization p)
    (fun p _ => Nat.zero_le _) rmem).trans bounded
  have shape : s=r^e*m := (Nat.ordProj_mul_ordCompl_eq_self s r).symm
  by_cases eq : m=1
  · exact one a S cand ((le_max_left ..).trans_lt ks) ht r e rp rbig epos small
      (by simpa [eq] using shape)
  have md : m∣s := shape ▸ dvd_mul_left m (r^e)
  have mpos := Nat.pos_of_dvd_of_pos md hs
  have nd : ¬r∣m := Nat.not_dvd_ordCompl rp hs.ne'
  have cp := rp.coprime_iff_not_dvd.mpr nd
  apply many a S cand ((le_max_right ..).trans_lt ks) hv bounded r e m rp rbig epos small (by omega) cp _ shape
  intro p hp
  have div := Nat.dvd_of_mem_primeFactors hp
  have ps : p∣s := shape ▸ div.trans (dvd_mul_left _ _)
  have pmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,ps,hs.ne'⟩
  exact lt_of_le_of_ne (Finset.le_max' _ _ pmem) (fun eq => nd (eq ▸ div))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R2
