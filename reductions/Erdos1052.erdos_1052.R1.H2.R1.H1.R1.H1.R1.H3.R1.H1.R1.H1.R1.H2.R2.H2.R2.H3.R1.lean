import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2
import Mathlib
/-! Let m=(q+1)/2 for a simple odd prime with q=1 mod 4 and composite m.
Every nonternary prime divisor r of m occurs only once, satisfies 6r≤q+1,
and receives its entire incoming valuation from q. If m=3^j, reciprocity gives
3^(3^j-1)=-1 modulo q. Comparing multiplicative orders gives exact binary
and ternary source depths. A nonseed source is a unique simple prime p≥4q-1.
A bound J on the ternary exponent and a bound B on the identified nonternary
children give m | 3^J B!, hence a uniform bound on q.
The Legendre symbol computation draws on the sibling ternary-source reduction.
The half-order argument also appears in PR 75347. Credit: @perturbedmuffin. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2_H3_R1
open Finset

namespace HalfThree
lemma binary_half_order {b e q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (he : 0 < e)
    (hd : q ∣ b ^ e + 1) :
    ∃ k : ℕ, 0 < k ∧ k ∣ e ∧ Odd (e / k) ∧
      orderOf (b : ZMod q) = 2 * k ∧ 2 * k ∣ q - 1 ∧ q ∣ b ^ k + 1 := by
  let : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := b
  have hneg : x ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    change (b : ZMod q) ^ e = -1
    linear_combination h
  have nx : x ≠ 0 := by
    intro h
    simp [h, zero_pow he.ne'] at hneg
  let k := Nat.gcd (orderOf x) e
  have hk : 0 < k := Nat.gcd_pos_of_pos_right _ he
  have kde : k ∣ e := Nat.gcd_dvd_right _ _
  have kdo : k ∣ orderOf x := Nat.gcd_dvd_left _ _
  have quotient : orderOf x / k = 2 := by
    rw [show orderOf x / k = orderOf (x ^ e) from (orderOf_pow' x he.ne').symm]
    exact (CharP.orderOf_eq_two_iff q q2).mpr hneg
  have ord : orderOf x = 2 * k := by
    calc
      _ = orderOf x / k * k := (Nat.div_mul_cancel kdo).symm
      _ = _ := by rw [quotient]
  have lower : x ^ k = -1 := (CharP.orderOf_eq_two_iff q q2).mp
    ((orderOf_pow_of_dvd hk.ne' kdo).trans quotient)
  have hodd : Odd (e / k) := by
    have h := hneg
    rw [← Nat.mul_div_cancel' kde, pow_mul, lower] at h
    have : (-1 : ZMod q) ≠ 1 := by
      let : Fact (2 < q) := ⟨lt_of_le_of_ne qp.two_le (Ne.symm q2)⟩
      exact ZMod.neg_one_ne_one
    exact (neg_one_pow_eq_neg_one_iff_odd this).mp h
  refine ⟨k, hk, kde, hodd, ord, ord ▸ ZMod.orderOf_dvd_card_sub_one nx, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x ^ k + 1 = 0
  rw [lower, neg_add_cancel]

theorem half_val_eq {b q u v : ℕ} (hp : q.Prime) (ne : q≠2) (up : 0<u) (vp : 0<v)
    (du : q∣b^u+1) (dv : q∣b^v+1) : padicValNat 2 u=padicValNat 2 v := by
  obtain ⟨k,kp,ku,ou,ok,_,_⟩ := binary_half_order hp ne up du
  obtain ⟨l,lp,lv,ov,ol,_,_⟩ := binary_half_order hp ne vp dv
  have same : l=k := by omega
  subst l
  have valuation (t : ℕ) (kt : k∣t) (od : Odd (t/k)) : padicValNat 2 t=padicValNat 2 k := by
    have h := padicValNat.mul (p:=2) kp.ne' od.pos.ne'
    rw [padicValNat.eq_zero_of_not_dvd od.not_two_dvd_nat,add_zero,Nat.mul_div_cancel' kt] at h
    exact h
  exact (valuation u ku ou).trans (valuation v lv ov).symm

theorem ternary_half {q j : ℕ} (pr : q.Prime) (jp : 0<j) (shape : q+1=2*3^j) :
    q∣3^(3^j-1)+1 := by
  let : Fact q.Prime := ⟨pr⟩
  have po := (by decide : Odd (3:ℕ)).pow (n:=j)
  have om := Nat.odd_iff.mp po
  have d3 := dvd_pow_self 3 jp.ne'
  have h4 : q%4=1 := by omega
  have h3 : (q:ℤ)%3=2 := by omega
  have chi : legendreSym q 3 = -1 := by
    have qr := legendreSym.quadratic_reciprocity_one_mod_four (p:=q) (q:=3) h4 (by decide)
    norm_num1 at qr
    rw [←qr,legendreSym.mod 3 (q:ℤ)]
    change legendreSym 3 ((q:ℤ)%3) = -1
    rw [h3,legendreSym.at_two (p:=3) (by decide)]
    decide
  have theta := legendreSym.eq_pow (p:=q) 3
  rw [chi] at theta
  have exp : q/2=3^j-1 := by omega
  rw [exp] at theta
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast at theta ⊢
  linear_combination -theta

theorem ternary_depth {j : ℕ} (jp : 0<j) :
    padicValNat 2 (3^j-1)=if Odd j then 1 else 2+padicValNat 2 j := by
  by_cases o : Odd j
  · rw [if_pos o]
    have h : 3^j%4=3 := by
      obtain ⟨t,dt⟩ := o
      rw [dt,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (3^2) t 4]
      simp
    rw [← Nat.factorization_def _ Nat.prime_two]
    have large := Nat.le_self_pow jp.ne' 3
    have nz : 3^j-1≠0 := by omega
    have lo : 2^1∣3^j-1 := by norm_num; omega
    have hi : ¬2^2∣3^j-1 := by norm_num; omega
    have l := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp lo
    have u : ¬ (2 ≤ (3^j-1).factorization 2) := fun h => hi ((Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr h)
    omega
  · rw [if_neg o]
    have h := padicValNat.pow_two_sub_one (by decide : 1<3) (by decide : ¬2∣3) jp.ne' (Nat.not_odd_iff_even.mp o)
    norm_num at h
    have a : padicValNat 2 4=2 := by decide +kernel
    have b : padicValNat 2 2=1 := by decide +kernel
    omega

theorem two_seeds {q j a e : ℕ} (pr : q.Prime) (jp : 0<j) (shape : q+1=2*3^j)
    (ap : 0<a) (ep : 0<e) :
    (q∣2^a+1 → padicValNat 2 a=if Odd j then 1 else 2) ∧
    (q∣3^e+1 → padicValNat 2 e=if Odd j then 1 else 2+padicValNat 2 j) := by
  let : Fact q.Prime := ⟨pr⟩
  have low : 1<3^j := one_lt_pow' (by decide) jp.ne'
  have qp : q≠2 := by omega
  have fixed := ternary_half pr jp shape
  have d3 := fun (v : ℕ) (vp : 0<v) (root : q∣3^v+1) =>
    (half_val_eq pr qp vp (show 0<3^j-1 by omega) root fixed).trans (ternary_depth jp)
  refine ⟨?_,d3 e ep⟩
  intro q2
  have neg : (2:ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr q2
    push_cast at hz
    linear_combination hz
  have prod : (2:ZMod q)*3^j=1 := by
    have h := congrArg (fun t : ℕ => (t:ZMod q)) shape
    push_cast at h
    simpa using h.symm
  have h := congrArg (fun t : ZMod q => t^a) prod
  change ((2:ZMod q)*3^j)^a=1^a at h
  rw [mul_pow,neg,←pow_mul,one_pow,neg_one_mul] at h
  have root : q∣3^(j*a)+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; linear_combination -h)
  have dv := d3 (j*a) (Nat.mul_pos jp ap) root
  rw [padicValNat.mul jp.ne' ap.ne'] at dv
  by_cases od : Odd j
  · rw [if_pos od,padicValNat.eq_zero_of_not_dvd od.not_two_dvd_nat,zero_add] at dv
    simpa [od] using dv
  · rw [if_neg od] at dv ⊢
    omega
end HalfThree

namespace HalfThree
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
theorem simple {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hr : r∈n.primeFactors) (r2 : r≠2) (r3 : r≠3) :
    n.factorization r=1 := by
  obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hr
  have v := pr.factorization_pos_of_dvd hn.2.ne' dr
  by_contra h
  exact r3 ((sole r).mp ⟨pr,r2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

theorem unique {n r b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime)
    (r2 : r≠2) (v : n.factorization r=1) (hb : b∈n.primeFactors) (db : r∣1+b^n.factorization b) :
    ∀ c∈n.primeFactors, c≠b → ¬r∣1+c^n.factorization c := by
  intro c hc cb dc
  have sub : ({c,b}:Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hc
    · exact hb
  have div := prod_dvd_prod_of_subset _ _ (fun x => 1+x^n.factorization x) sub
  rw [prod_pair cb, prod_eq_two_mul hn] at div
  have sq : r^2∣2*n := by rw [pow_two]; exact (Nat.mul_dvd_mul dc db).trans div
  have cn := (Nat.coprime_primes pr Nat.prime_two).mpr r2
  have lo := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp (cn.pow_left 2 |>.dvd_of_dvd_mul_left sq)
  omega

theorem child {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hq : q∈n.primeFactors) (q2 : q≠2)
    (not4 : ¬4∣q+1) (comp : ¬((q+1)/2).Prime) (hr : r∈((q+1)/2).primeFactors) (r3 : r≠3) :
    r∈n.primeFactors ∧ n.factorization r=1 ∧ 6*r≤q+1 ∧
      ∀ b∈n.primeFactors, b≠q → ¬ r∣1+b^n.factorization b := by
  have pq := Nat.prime_of_mem_primeFactors hq
  have odd := Nat.odd_iff.mp (pq.odd_of_ne_two q2)
  let m := (q+1)/2
  have eq : 2*m=q+1 := by dsimp [m]; omega
  have mo : ¬2∣m := by omega
  have nq3 : q≠3 := by rintro rfl; exact not4 (by decide)
  have vq := simple hn sole hq q2 nq3
  have dr := Nat.dvd_of_mem_primeFactors hr
  have pr := Nat.prime_of_mem_primeFactors hr
  have even : r≠2 := fun h => mo (h ▸ dr)
  have step : 1+q^n.factorization q∣2*n := by
    rw [←prod_eq_two_mul hn]
    exact dvd_prod_of_mem _ hq
  rw [vq,pow_one,add_comm,←eq] at step
  have dn := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp step
  have rn := Nat.mem_primeFactors.mpr ⟨pr,dr.trans dn,hn.2.ne'⟩
  have vr := simple hn sole rn even r3
  obtain ⟨u,eu⟩ := dr
  change m=r*u at eu
  have posm : 0 < m := by have := pq.two_le; omega
  have uo : ¬2∣u := fun h => mo (eu ▸ h.mul_left r)
  have u1 : u≠1 := by
    intro one
    rw [one,mul_one] at eu
    exact comp (show m.Prime from eu.symm ▸ pr)
  have pu : u≠0 := by
    rintro rfl
    simp at eu
    omega
  have ge : 3≤u := by omega
  have dq : r∣1+q^n.factorization q := by
    rw [vq,pow_one,add_comm,←eq]; exact (show r∣m from ⟨u,eu⟩).mul_left 2
  refine ⟨rn,vr,?_,unique hn pr even vr hq dq⟩
  have lo := Nat.mul_le_mul_left r ge
  nlinarith only [eq,eu,lo]

theorem divides_bound {m J B : ℕ} (pos : 0 < m) (j : m.factorization 3≤J)
    (small : ∀ r∈m.primeFactors, r≠3 → m.factorization r≤1 ∧ r≤B) :
    m∣3^J*B.factorial := by
  apply (Nat.factorization_le_iff_dvd pos.ne' (by positivity : 3^J*B.factorial≠0)).mp
  intro r
  rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),Finsupp.add_apply]
  by_cases r3 : r=3
  · subst r
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.prime_three.factorization_self,mul_one]
    omega
  by_cases hr : r∈m.primeFactors
  · obtain ⟨one,rb⟩ := small r hr r3
    have prime := Nat.prime_of_mem_primeFactors hr
    have v := prime.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial prime.pos rb)
    omega
  · rw [show m.factorization r=0 from Finsupp.notMem_support_iff.mp hr]
    exact Nat.zero_le _
end HalfThree

namespace HalfThree
theorem origin {n q j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hq : q∈n.primeFactors)
    (jp : 0<j) (shape : q+1=2*3^j) (ep : 0<n.factorization 3) (eight : 8∣n.factorization 3) :
    (q∣2^(padicValNat 2 n)+1 ∧ padicValNat 2 (padicValNat 2 n)=if Odd j then 1 else 2) ∨
    (q∣3^n.factorization 3+1 ∧ Even j ∧ padicValNat 2 (n.factorization 3)=2+padicValNat 2 j) ∨
    (∃ p∈n.primeFactors, n.factorization p=1 ∧ 4*q≤p+1 ∧ q∣p+1 ∧
      ∀ b∈n.primeFactors, b≠p → ¬q∣1+b^n.factorization b) := by
  have pr := Nat.prime_of_mem_primeFactors hq
  have qmin : 5≤q := by have lo := Nat.le_self_pow jp.ne' 3; omega
  have q3 : q%3=2 := by have d := dvd_pow_self 3 jp.ne'; omega
  have vq := simple hn sole hq (by omega) (by omega)
  have ap := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
  rw [Nat.factorization_def n Nat.prime_two] at ap
  have seeds := two_seeds (a:=padicValNat 2 n) pr jp shape ap ep
  have sup : q∣∏ p∈n.primeFactors, (1+p^n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hq).mul_left _
  obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp sup
  by_cases p2 : p=2
  · subst p
    rw [Nat.factorization_def n Nat.prime_two,add_comm] at dp
    exact Or.inl ⟨dp,seeds.1 dp⟩
  by_cases p3 : p=3
  · subst p
    rw [add_comm] at dp
    have depth := seeds.2 dp
    have v3 := (padicValNat_dvd_iff_le (p:=2) ep.ne').mp (show 2^3∣n.factorization 3 from eight)
    have notodd : ¬Odd j := by intro o; rw [if_pos o] at depth; omega
    exact Or.inr (Or.inl ⟨dp,Nat.not_odd_iff_even.mp notodd,by simpa [notodd] using depth⟩)
  have vp := simple hn sole hp p2 p3
  have other := unique hn pr (by omega) vq hp dp
  rw [vp,pow_one,add_comm] at dp
  obtain ⟨k,ek⟩ := dp
  have pprime := Nat.prime_of_mem_primeFactors hp
  have po := Nat.odd_iff.mp (pprime.odd_of_ne_two p2)
  have qo := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have ke : Even k := by
    apply Nat.even_iff.mpr
    have h := congrArg (fun z : ℕ => z%2) ek
    change (p+1)%2 = (q*k)%2 at h
    rw [Nat.mul_mod,qo,one_mul,Nat.mod_mod] at h
    omega
  have min : 4≤k := by
    by_contra! sm
    have nonzero : k≠0 := by rintro rfl; simp at ek
    have ek2 : k=2 := by obtain ⟨t,ht⟩ := ke; omega
    rw [ek2] at ek
    have div : 3∣p := by omega
    exact p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pprime).mp div).symm
  have large : 4*q≤p+1 := by rw [ek,Nat.mul_comm 4 q]; exact Nat.mul_le_mul_left q min
  exact Or.inr (Or.inr ⟨p,hp,vp,large,⟨k,ek⟩,other⟩)
end HalfThree

def H1 : Prop := ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let e := n.factorization 3
    let a := padicValNat 2 n
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < e →
    e % 8 = 0 →
    (∀ d ∈ ({16384,65536}:Finset ℕ),
      e % (2*d) ≠ d) →
    (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),
      e % (2*d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),
      a % (2*d) ≠ d) →
    (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200}:Finset ℕ),
      a % (2*d) ≠ d) →
    ∀ q ∈ n.primeFactors, ¬4 ∣ q+1 → ¬((q+1)/2).Prime → q≠2 →
    let m := (q+1)/2
    let j := m.factorization 3
    0<j → (m=3^j →
      (q∣2^a+1 ∧ padicValNat 2 a=if Odd j then 1 else 2) ∨
      (q∣3^e+1 ∧ Even j ∧ padicValNat 2 e=2+padicValNat 2 j) ∨
      (∃ p∈n.primeFactors, n.factorization p=1 ∧ 4*q≤p+1 ∧ q∣p+1 ∧
        ∀ b∈n.primeFactors, b≠p → ¬q∣1+b^n.factorization b)) → j≤J

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let e := n.factorization 3
    let a := padicValNat 2 n
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < e →
    e % 8 = 0 →
    (∀ d ∈ ({16384,65536}:Finset ℕ),
      e % (2*d) ≠ d) →
    (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),
      e % (2*d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),
      a % (2*d) ≠ d) →
    (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200}:Finset ℕ),
      a % (2*d) ≠ d) →
    ∀ q ∈ n.primeFactors, ¬4 ∣ q+1 → ¬((q+1)/2).Prime → q≠2 →
    ∀ r∈((q+1)/2).primeFactors, r≠3 → r∈n.primeFactors → n.factorization r=1 →
    6*r≤q+1 → (∀ b∈n.primeFactors, b≠q → ¬r∣1+b^n.factorization b) → r≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2.H3 := by
  rintro ⟨J,hJ⟩ ⟨B,hB⟩
  refine ⟨2*(3^J*B.factorial),?_⟩
  intro n hn sole e800 e8 e0 e1 a0 a1 q hq nf comp
  have bp : 0<3^J*B.factorial := Nat.mul_pos (by positivity) (Nat.factorial_pos _)
  by_cases two : q=2
  · clear * - two bp
    omega
  let m := (q+1)/2
  let j := m.factorization 3
  have pq := Nat.prime_of_mem_primeFactors hq
  have odd := Nat.odd_iff.mp (pq.odd_of_ne_two two)
  have eq : 2*m=q+1 := by dsimp [m]; omega
  have pos : 0 < m := by have := pq.two_le; omega
  have smallJ : j≤J := by
    by_cases jp : 0<j
    · apply hJ n hn sole e800 e8 e0 e1 a0 a1 q hq nf comp two jp
      intro pure
      exact HalfThree.origin hn sole hq jp (eq.symm.trans (congrArg (2*·) pure)) (by omega) (Nat.dvd_of_mod_eq_zero e8)
    · omega
  have q3 : q≠3 := by rintro rfl; exact nf (by decide)
  have vq := HalfThree.simple hn sole hq two q3
  have step : 1+q^n.factorization q∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_prod_of_mem _ hq
  rw [vq,pow_one,add_comm,←eq] at step
  have mn := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp step
  have bound : m∣ 3^J*B.factorial := by
    apply HalfThree.divides_bound pos smallJ
    intro r hr r3
    obtain ⟨rn,vr,sz,uq⟩ := HalfThree.child hn sole hq two nf comp hr r3
    have le := ((Nat.factorization_le_iff_dvd pos.ne' hn.2.ne').mpr mn) r
    exact ⟨vr ▸ le,hB n hn sole e800 e8 e0 e1 a0 a1 q hq nf comp two r hr r3 rn vr sz uq⟩
  have le := Nat.le_of_dvd bp bound
  clear * - eq le
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2_H3_R1
