import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2

/-!
# Odd children of the lowest dyadic 17-layer

Write `e = 2^t*m` with `m` odd. An odd prime `q` dividing `17^(2^t)+1` cannot have
`q+1 = 2*17^h` for `t≥9`. Its exact dyadic order implies that `2^t` divides `17^h-1`.
Lifting the exponent forces `2^(t-4)` to divide `h`, so the terminal equation would
imply both `q ∣ 2^32-1` and `q ≥ 2*17^32-1`. Thus every such `q` supplies an ordinary
odd prime outside both numerator seeds. Distinct `q` have distinct such children.

At `t=9,10` the odd parts of `17^512+1` and `17^1024+1` are composite. A binary modular
exponentiation certificate proves the two base-2 Fermat failures without factoring either
cofactor. The unique-repeated-17 premise makes these odd parts squarefree and produces
at least two distinct roots and two distinct children. The larger values of `t` retain the
nonterminal condition on every root in the lowest layer.

The initial exclusion of `t=8` is also known from PR 42756. Here we use an odd divisor
listed by FactorDB and the simple supplier 5. The prime-divisor lemma modulo 3 comes
from @adammcarter. We use the parent unitary-balance and source lemmas by DPS0340 et al.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R2.H1
-- Credit: @perturbedmuffin, with the earlier prime-divisor lemma of @adammcarter.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1

/-- The two lowest surviving valuations have two independent roots with ordinary children. -/
def H1 : Prop := ∃ A : ℕ, ∀ n t m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=17) →
    let e := n.factorization 17
    let a := padicValNat 2 n
    e%256=0 → a%8=4 → ¬3∣a → 5∣n → e=2^t*m → Odd m → (t=9 ∨ t=10) →
    (∃ p q r s : ℕ, p≠q ∧ r≠s ∧
      p.Prime ∧ p≠2 ∧ p∣17^(2^t)+1 ∧ p∣n ∧ q.Prime ∧ q≠2 ∧ q∣17^(2^t)+1 ∧ q∣n ∧
      r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣p+1 ∧ r∣n ∧ ¬r∣2^a+1 ∧ ¬r∣1+17^e ∧
      s.Prime ∧ s≠2 ∧ s≠17 ∧ s∣q+1 ∧ s∣n ∧ ¬s∣2^a+1 ∧ ¬s∣1+17^e) → a≤A

/-- In the high valuation case every odd root in the lowest layer has an ordinary child. -/
def H2 : Prop := ∃ A : ℕ, ∀ n t m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=17) →
    let e := n.factorization 17
    let a := padicValNat 2 n
    e%256=0 → a%8=4 → ¬3∣a → 5∣n → e=2^t*m → Odd m → 11≤t →
    (∃ q, q.Prime ∧ q≠2 ∧ q∣17^(2^t)+1) →
    (∀ q, q.Prime → q≠2 → q∣17^(2^t)+1 → q∣n ∧
      ∃ r, r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣q+1 ∧ r∣n ∧ ¬r∣2^a+1 ∧ ¬r∣1+17^e) → a≤A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- This auxiliary prime-factor observation is from Graham1052.exists_prime_mod3,
-- in the accepted Graham proof by @adammcarter (Erdos1052.erdos_1052.R1.H1).
private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem composite_pair : ¬ ((17^512+1)/2).Prime ∧ ¬ ((17^1024+1)/2).Prime := by
  let remPow (m a : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 1%m) (fun _ prev k => let s := prev (k/2); (s*s*(if k%2=1 then a else 1))%m)
  have correct (m a : ℕ) (i k : ℕ) (hk : k<2^i) : remPow m a i k = a^k%m := by
    induction i generalizing k with
    | zero => have h : k=0 := by simpa using hk
              simp [h,remPow]
    | succ i ih =>
      have h : k/2<2^i := by rw [pow_succ] at hk; omega
      change ((remPow m a i (k/2))*(remPow m a i (k/2))*(if k%2=1 then a else 1))%m = _
      rw [ih _ h]
      by_cases odd : k%2=1
      · rw [if_pos odd, show a^k = (a^(k/2))*(a^(k/2))*a by
                conv_lhs => rw [show k=k/2+k/2+1 by omega,pow_succ,pow_add]]
        simp [Nat.mul_mod]
      · rw [if_neg odd,mul_one, show a^k = (a^(k/2))*(a^(k/2)) by
                conv_lhs => rw [show k=k/2+k/2 by omega,pow_add]]
        simp [Nat.mul_mod]
  
  have witness {M i : ℕ} (gt : 2<M) (bound : M-1<2^i)
      (cert : remPow M 2 i (M-1) ≠ 1) : ¬M.Prime := by
    intro pr
    have cp := pr.coprime_iff_not_dvd.mpr (show ¬M∣2 from fun h => (not_le_of_gt gt) (Nat.le_of_dvd (by decide) h))
    have z := Nat.ModEq.pow_totient cp.symm
    rw [Nat.totient_prime pr] at z
    apply cert
    rw [correct _ _ _ _ bound]
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<M)] using z
  
  constructor
  · apply witness (i:=2100) <;> decide +kernel
  · apply witness (i:=4190) <;> decide +kernel


theorem not_terminal {q t h : ℕ} (prime : q.Prime) (oddq : q≠2) (ht : 9≤t)
    (divide : q∣17^(2^t)+1) : q+1 ≠ 2*17^h := by
  intro term
  obtain ⟨c,hc⟩ := Nat.pow_pow_add_primeFactors_one_lt prime oddq divide
  have qr : q-1=2^(t+1)*c := by rw [hc,Nat.add_sub_cancel,mul_comm]
  have qlo : 1024≤q-1 := by
    apply (show (1024:ℕ)=2^(9+1) by decide) ▸ le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show 9+1≤t+1 by omega)) ?_
    exact Nat.le_of_dvd (by have := prime.two_le; omega) ⟨c,qr⟩
  have hn : h≠0 := by rintro rfl; simp at term; omega
  have h17 := one_lt_pow₀ (by decide : 1<17) hn
  have step : 2^t∣17^h-1 := by
    refine ⟨c,?_⟩
    rw [pow_succ] at qr
    nlinarith [show (q-1)+1=q by have := prime.two_le; omega,
      Nat.sub_add_cancel h17.le,show 2^t*2*c=2*(2^t*c) by ring]
  have div32 : 32∣17^h-1 := (pow_dvd_pow 2 (show 5≤t by omega)).trans step
  have even : Even h := by
    by_contra hne
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hne
    have mod : 17^h%32=17 := by
      have z := (show 17^2 ≡ 1 [MOD 32] by decide).pow k
      rw [one_pow,←pow_mul] at z
      have z' := z.mul_right 17
      rw [hk,pow_succ]
      exact z'
    omega
  have val := padicValNat.pow_two_sub_one (by decide : 1<17) (by decide) hn even
  have lo := (padicValNat_dvd_iff_le (p:=2) (show 17^h-1≠0 by omega)).mp step
  have v18 : padicValNat 2 18=1 := by rw [←Nat.factorization_def _ Nat.prime_two]; decide +kernel
  have v16 : padicValNat 2 16=4 := by rw [←Nat.factorization_def _ Nat.prime_two]; decide +kernel
  change padicValNat 2 (17^h-1)+1=padicValNat 2 18+padicValNat 2 16+padicValNat 2 h at val
  rw [v18,v16] at val
  have dv : 2^(t-4)∣h := (padicValNat_dvd_iff_le (p:=2) hn).mpr (by omega)
  obtain ⟨j,hj⟩ := dv
  have exponent : h*32=(2^t*2)*j := by
    have he : t=(t-4)+4 := by omega
    conv_rhs => rw [he,pow_add]
    rw [hj]; ring
  have cyc : (17 : ZMod q)^(2^t*2)=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr divide
    push_cast at z
    have eq : (17 : ZMod q)^(2^t) = -1 := by linear_combination z
    rw [pow_mul,eq]; ring
  have ph : ((17:ZMod q)^h)^32=1 := by rw [←pow_mul,exponent,pow_mul,cyc,one_pow]
  have termmod := congrArg (fun x : ℕ => (x:ZMod q)) term
  push_cast at termmod
  simp only [ZMod.natCast_self,zero_add] at termmod
  have bin := congrArg (fun x : ZMod q => x^32) termmod.symm
  simp only [mul_pow,ph,one_pow] at bin
  have eqv : ((2^32:ℕ):ZMod q) = (1:ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; simpa only [mul_one] using bin
  have finalDv := (Nat.modEq_iff_dvd' (by decide : 1≤2^32)).mp ((ZMod.natCast_eq_natCast_iff ..).mp eqv).symm
  have lim := Nat.le_of_dvd (by decide : 0<2^32-1) finalDv
  have hm : 32≤h := (Nat.pow_le_pow_right (by decide : 0<2) (show 5≤t-4 by omega)).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨j,hj⟩)
  have big := Nat.pow_le_pow_right (by decide : 0<17) hm
  omega
theorem has_child {q t : ℕ} (prime : q.Prime) (oddq : q≠2) (ht : 9≤t)
    (divide : q∣17^(2^t)+1) : ∃ r, r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣q+1 := by
  obtain ⟨c,hc⟩ := Nat.pow_pow_add_primeFactors_one_lt prime oddq divide
  have four : 4∣q-1 := (pow_dvd_pow 2 (show 2≤t+1 by omega)).trans ⟨c,by rw [hc,Nat.add_sub_cancel,mul_comm]⟩
  let M := (q+1)/2
  have hp := prime.two_le
  have odd : ¬2∣M := by dsimp [M]; omega
  have eq : q+1=2*M := by dsimp [M]; omega
  by_contra! no
  have pow := Nat.eq_prime_pow_of_unique_prime_dvd (show M≠0 by omega) (p:=17) (by
    intro r hr hd
    by_contra ne
    exact no r hr (fun h => odd (h ▸ hd)) ne (hd.trans (by rw [eq]; exact dvd_mul_left ..)))
  exact not_terminal prime oddq ht divide (eq.trans (congrArg (2*·) pow))

private theorem prime_pair {M n : ℕ} (hm : 2≤M) (np : ¬M.Prime) (hd : M∣n)
    (sq : ∀ p, p.Prime → p∣M → ¬p^2∣n) : ∃ p q, p.Prime ∧ q.Prime ∧ p∣M ∧ q∣M ∧ p≠q := by
  let p := M.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p∣M := Nat.minFac_dvd _
  obtain ⟨u,hu⟩ := pd
  have un : u≠1 := by rintro rfl; simp at hu; exact np (hu ▸ hp)
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd un
  refine ⟨p,q,hp,hq,⟨u,hu⟩,qd.trans (hu ▸ dvd_mul_left ..),?_⟩
  rintro rfl
  exact sq p hp ⟨u,hu⟩ ((show p^2∣M by rw [hu,pow_two]; exact mul_dvd_mul_left p qd).trans hd)

set_option maxRecDepth 32768 in
private theorem dyadic_cofactor {n e t m : ℕ} (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17)
    (eq : e=2^t*m) (odd : Odd m) (hit : 1+17^e∣2*n) (tt : t=9 ∨ t=10) :
    ∃ p q, p.Prime ∧ p≠2 ∧ q.Prime ∧ q≠2 ∧ p∣17^(2^t)+1 ∧ q∣17^(2^t)+1 ∧ p≠q := by
  let M := (17^(2^t)+1)/2
  have hm : 2≤M := by rcases tt with rfl|rfl <;> decide +kernel
  have oddM : Nat.Coprime M 2 := by rcases tt with rfl|rfl <;> decide +kernel
  have prodM : 2*M=17^(2^t)+1 := by rcases tt with rfl|rfl <;> decide +kernel
  have no17 : ¬17∣M := by rcases tt with rfl|rfl <;> decide +kernel
  have np : ¬M.Prime := by
    rcases tt with rfl|rfl
    · dsimp only [M]; rw [show (2:ℕ)^9=512 by decide]; exact composite_pair.1
    · dsimp only [M]; rw [show (2:ℕ)^10=1024 by decide]; exact composite_pair.2
  have dM : M∣17^(2^t)+1 := ⟨2,by rw [←prodM,mul_comm]⟩
  have lift : 17^(2^t)+1∣1+17^e := by
    rw [eq,pow_mul,add_comm 1]
    simpa using odd.nat_add_dvd_pow_add_pow (17^(2^t)) 1
  have mn := oddM.dvd_of_dvd_mul_left (dM.trans (lift.trans hit))
  obtain ⟨p,q,hp,hq,pd,qd,ne⟩ := prime_pair hm np mn (by
    intro r hr rd sq
    have oddr : r≠2 := fun e => (Nat.prime_two.coprime_iff_not_dvd.mp oddM.symm) (e ▸ rd)
    exact no17 (((rep r).mp ⟨hr,oddr,sq⟩) ▸ rd))
  have oddp {z : ℕ} (hz : z∣M) : z≠2 := fun e => (Nat.prime_two.coprime_iff_not_dvd.mp oddM.symm) (e ▸ hz)
  exact ⟨p,q,hp,oddp pd,hq,oddp qd,pd.trans dM,qd.trans dM,ne⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2.H1 := by
  rintro ⟨A,low⟩ ⟨B,high⟩
  refine ⟨max A B,?_⟩
  intro n hn rep he ha no3 five
  let e := n.factorization 17
  let a := padicValNat 2 n
  let t := e.factorization 2
  let m := ordCompl[2] e
  have h17 := (rep 17).mpr rfl
  have ep : 2≤e := (h17.1.pow_dvd_iff_le_factorization hn.2.ne').mp h17.2.2
  have eq : e=2^t*m := (Nat.ordProj_mul_ordCompl_eq_self e 2).symm
  have om : Odd m := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two (by omega : e≠0) ev.two_dvd)
  have t8 : 8≤t := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : e≠0)).mp (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨d17,hs⟩ := simple_of_unique_repeated hn.2.ne' rep
  have p17 := Nat.mem_primeFactors.mpr ⟨h17.1,d17,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn p17 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r∉({17}:Finset ℕ))
  have hK : ∀ c : ℕ, c.Prime → c∣17^e → c∈({17}:Finset ℕ) := fun _ pr dd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr h17.1).mp (pr.dvd_of_dvd_pow dd))
  obtain ⟨close,_,unique,out2,_,_,seed,out17⟩ := facts hP hK E
  have inN {p} (hp : p∈P) : p∣n := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have mem5 : 5∈P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,five,hn.2.ne'⟩⟩,by decide⟩
  have divide : 17^(2^t)+1∣1+17^e := by rw [eq,pow_mul,add_comm 1]; simpa using om.nat_add_dvd_pow_add_pow (17^(2^t)) 1
  have t9 : 9≤t := by
    by_contra! sm
    have tval : t=8 := by omega
    let D : ℕ := 416420137483480695801857
    obtain ⟨p,pr,dv,md⟩ := exists_prime_mod3 D (by decide +kernel)
    have ne2 : p≠2 := fun z => (by decide +kernel : ¬2∣D) (z ▸ dv)
    have ne17 : p∉({17}:Finset ℕ) := fun h => (by decide +kernel : ¬17∣D) ((Finset.mem_singleton.mp h) ▸ dv)
    have dD : D∣17^(2^t)+1 := by rw [tval]; decide +kernel
    have pm := seed p pr ne2 ne17 (dv.trans (dD.trans divide))
    have eq5 := unique 3 (by decide) (by decide) (by decide) p pm 5 mem5 (by omega) (by decide)
    exact (by decide +kernel : ¬5∣D) (eq5 ▸ dv)
  have hroot {q : ℕ} (qp : q.Prime) (q2 : q≠2) (qd : q∣17^(2^t)+1) : q∈P := by
    apply seed q qp q2 _ (qd.trans divide)
    intro h
    have vd : 17∣17^(2^t) := dvd_pow_self _ (by positivity)
    have one := (Nat.dvd_add_iff_right vd).mpr ((Finset.mem_singleton.mp h) ▸ qd)
    exact (by decide : ¬17∣1) one
  have companion {q : ℕ} (qp : q.Prime) (q2 : q≠2) (qd : q∣17^(2^t)+1) :
      ∃ r, r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣q+1 ∧ r∣n ∧ ¬r∣2^a+1 ∧ ¬r∣1+17^e := by
    obtain ⟨r,pr,r2,r17,dr⟩ := has_child qp q2 t9 qd
    have z : r∉({17}:Finset ℕ) := by simpa using r17
    have qm := hroot qp q2 qd
    exact ⟨r,pr,r2,r17,dr,inN (close r pr r2 z q qm dr),fun b => out2 r pr r2 z b q qm dr,
      fun b => out17 r pr r2 z b q qm dr⟩
  by_cases tt : t=9 ∨ t=10
  · have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hit : 1+17^e∣2*n := by rw [←bal]; exact Finset.dvd_prod_of_mem _ p17
    obtain ⟨p,q,pp,p2,qp,q2,pd,qd,ne⟩ := dyadic_cofactor rep eq om hit tt
    obtain ⟨r,pr,r2,r17,rd,rin,rout2,rout⟩ := companion pp p2 pd
    obtain ⟨s,ps,s2,s17,sd,sin,sout2,sout⟩ := companion qp q2 qd
    have diff : r≠s := by
      rintro rfl
      exact ne (unique r pr r2 (by simpa using r17) p (hroot pp p2 pd) q (hroot qp q2 qd) rd sd)
    exact (low n t m hn rep he ha no3 five eq om tt ⟨p,q,r,s,ne,diff,
      pp,p2,pd,inN (hroot pp p2 pd),qp,q2,qd,inN (hroot qp q2 qd),
      pr,r2,r17,rd,rin,rout2,rout,ps,s2,s17,sd,sin,sout2,sout⟩).trans (le_max_left ..)
  · have someRoot : ∃ q, q.Prime ∧ q≠2 ∧ q∣17^(2^t)+1 := by
      let M := (17^(2^t)+1)/2
      have odd17 : Odd (17^(2^t)) := (by decide : Odd 17).pow
      have oddM : ¬2∣M := by
        have z := (show 17 ≡ 1 [MOD 4] by decide).pow (2^t)
        rw [one_pow] at z
        change 17^(2^t)%4=1 at z
        dsimp [M]; omega
      have val : 1<17^(2^t) := one_lt_pow₀ (by decide) (by positivity)
      have le : 17≤17^(2^t) := Nat.le_self_pow (by positivity) _
      obtain ⟨q,qp,hd⟩ := Nat.exists_prime_and_dvd (show M≠1 by dsimp [M]; omega)
      refine ⟨q,qp,fun h => oddM (h ▸ hd),hd.trans ?_⟩
      exact ⟨2,by dsimp [M]; obtain ⟨k,hk⟩ := odd17; omega⟩
    exact (high n t m hn rep he ha no3 five eq om (by omega) someRoot (fun q qp q2 qd =>
      ⟨inN (hroot qp q2 qd),companion qp q2 qd⟩)).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R1
