import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-! A maximal companion prime dividing the supplier exponent produces a larger repeated prime outside that exponent. Its odd contribution needs a second source. The three cases distinguish a binary source, a singleton prime at least four times the companion minus one, and another repeated component. Credit: @btrinos. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1
open Finset

private lemma odd_factor {k : ℕ} (res : k%3=2) :
    ∃ r∈k.primeFactors,r%3=2 ∧ Odd (k.factorization r) := by
  by_contra! no
  have kn : k≠0 := by omega
  have val : (k : ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff ..).mpr res
  have prod := congrArg (Nat.cast : ℕ→ZMod 3) (Nat.prod_primeFactors_pow_factorization kn)
  push_cast at prod
  have all (r : ℕ) (m : r∈k.primeFactors) : (r:ZMod 3)^k.factorization r=1 := by
    have not0 : r%3≠0 := by
      intro h
      have dvd := (Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors m)
      omega
    by_cases h : r%3=2
    · have even := Nat.not_odd_iff_even.mp (no r m h)
      have eq : (r : ZMod 3)=-1 := by
        calc
          (r : ZMod 3)=(2:ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr h
          _ = _ := by decide
      rw [eq,even.neg_one_pow]
    · have eq : (r : ZMod 3)=(1:ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr (by change r%3=1; omega)
      simp [eq]
  rw [prod_eq_one all,val] at prod
  exact (by decide : (1:ZMod 3)≠2) prod.symm


private lemma valuation_increase {x r t : ℕ} (pr : t.Prime) (two : t≠2)
    (div : t∣x+1) (odd : Odd r) :
    (x^r+1).factorization t=(x+1).factorization t+r.factorization t := by
  have no : ¬t∣x := fun h => pr.not_dvd_one ((Nat.dvd_add_right h).mp div)
  letI : Fact t.Prime := ⟨pr⟩
  have h := padicValNat.pow_add_pow (p:=t) (x:=x) (y:=1) (pr.odd_of_ne_two two) div no odd
  simpa only [one_pow,Nat.factorization_def _ pr] using h

theorem promote {x r : ℕ} (x3 : x%3=1) (rp : r.Prime) (r2 : r≠2)
    (r3 : r%3=2) (rd : r∣x+1) :
    ∃ t : ℕ, t.Prime ∧ r<t ∧ t%3=2 ∧ Odd ((x^r+1).factorization t) ∧
      t∣x^r+1 ∧ ¬t∣x+1 ∧ orderOf (-(x:ZMod t))=r := by
  have ro := rp.odd_of_ne_two r2
  obtain ⟨w,hw⟩ : x+1∣x^r+1 := by simpa only [one_pow] using ro.nat_add_dvd_pow_add_pow x 1
  have wp : w≠0 := by intro h; simp [h] at hw
  have w3 : w%3=1 := by
    have one : x^r ≡ 1 [MOD 3] := by simpa using (show x ≡ 1 [MOD 3] from x3).pow r
    have eq := congrArg (·%3) hw
    rw [Nat.mul_mod,Nat.add_mod,Nat.add_mod x 1 3] at eq
    change x^r%3=1 at one
    rw [one,x3] at eq
    change 2=(2*(w%3))%3 at eq
    have := Nat.mod_lt w (by decide : 0<3)
    omega
  have val (t : ℕ) : (x^r+1).factorization t=(x+1).factorization t+w.factorization t := by
    rw [hw,Nat.factorization_mul (by omega) wp,Finsupp.add_apply]
  have wr : w.factorization r=1 := by
    have h := valuation_increase rp r2 rd ro
    rw [val,rp.factorization_self] at h
    omega
  have rwdiv : r∣w := Nat.dvd_of_mem_primeFactors (show r∈w.factorization.support from
    Finsupp.mem_support_iff.mpr (by omega))
  obtain ⟨k,hk⟩ := rwdiv
  have kn : k≠0 := by intro h; simp [hk,h] at wp
  have k3 : k%3=2 := by
    rw [hk,Nat.mul_mod,r3] at w3
    have := Nat.mod_lt k (by decide : 0<3)
    omega
  have kr : k.factorization r=0 := by
    rw [hk,Nat.factorization_mul rp.ne_zero kn,Finsupp.add_apply,rp.factorization_self] at wr
    omega
  obtain ⟨t,mt,t3,odd⟩ := odd_factor k3
  have tp := Nat.prime_of_mem_primeFactors mt
  have td := Nat.dvd_of_mem_primeFactors mt
  have tr : t≠r := by rintro rfl; rw [kr] at odd; exact (by decide : ¬Odd 0) odd
  have tw : t∣w := hk ▸ td.mul_left _
  have all : t∣x^r+1 := hw ▸ tw.mul_left _
  have wval : w.factorization t=k.factorization t := by
    rw [hk,Nat.factorization_mul rp.ne_zero kn,Finsupp.add_apply,rp.factorization,
      Finsupp.single_apply,if_neg (Ne.symm tr),zero_add]
  have no : ¬t∣x+1 := by
    intro d
    have eqI : (x:ℤ)^r+1=((x:ℤ)+1)*(w:ℤ) := by exact_mod_cast hw
    have geom := geom_sum_mul (-(x:ℤ)) r
    rw [ro.neg_pow] at geom
    have same : ∑ i∈range r,(-(x:ℤ))^i=(w:ℤ) := by
      apply mul_right_cancel₀ (show (x:ℤ)+1≠0 by positivity)
      linear_combination -geom + eqI
    have cast := congrArg (Int.cast : ℤ → ZMod t) same
    push_cast at cast
    have neg : -(x:ZMod t)=1 := by
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr d
      push_cast at h
      linear_combination -h
    have zw := (ZMod.natCast_eq_zero_iff _ _).mpr tw
    simp [neg,zw] at cast
    exact tr ((Nat.prime_dvd_prime_iff_eq tp rp).mp ((ZMod.natCast_eq_zero_iff _ _).mp cast))
  have tax : Odd ((x^r+1).factorization t) := by rw [val,Nat.factorization_eq_zero_of_not_dvd no,zero_add,wval]; exact odd
  letI : Fact t.Prime := ⟨tp⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr all
  push_cast at zero
  have pow : (-(x:ZMod t))^r=1 := by rw [ro.neg_pow]; linear_combination -zero
  have ordD := orderOf_dvd_of_pow_eq_one pow
  have ord : orderOf (-(x:ZMod t))=r := by
    rcases (Nat.dvd_prime rp).mp ordD with h|h
    · have eq := orderOf_eq_one_iff.mp h
      apply False.elim (no ?_)
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination -eq
    · exact h
  have nz : -(x:ZMod t)≠0 := by intro h; rw [h,zero_pow rp.ne_zero] at pow; exact zero_ne_one pow
  have le := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at le
  exact ⟨t,tp,by have := Nat.le_of_dvd (by have := tp.two_le; omega : 0<t-1) le; omega,t3,tax,all,no,ord⟩

theorem endpoint {p e s q r : ℕ} (p3 : p%3=1) (eo : Odd e) (sd : s∣e)
    (sp : 0<s) (qs : q∣p^s+1) (rp : r.Prime) (r2 : r≠2) (r3 : r%3=2)
    (sr : s<r) (re : r∣e) (rd : r∣p^e+1) :
    ∃ t : ℕ, t.Prime ∧ r<t ∧ t≠q ∧ t%3=2 ∧ ¬t∣e ∧
      t∣p^e+1 ∧ Odd ((p^e+1).factorization t) := by
  let S := e.primeFactors.filter (fun m => r≤ m ∧ m≠2 ∧ m%3=2 ∧ m∣p^e+1)
  have rm : r∈S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,re,eo.pos.ne'⟩,le_rfl,r2,r3,rd⟩
  let m := S.max' ⟨r,rm⟩
  have mm : m∈S := S.max'_mem _
  obtain ⟨mf,le,m2,m3,md⟩ := mem_filter.mp mm
  have mp := Nat.prime_of_mem_primeFactors mf
  have me := Nat.dvd_of_mem_primeFactors mf
  obtain ⟨d,ed⟩ := me
  have de : e=d*m := ed.trans (Nat.mul_comm _ _)
  have dodd := (Nat.odd_mul.mp (de ▸ eo)).1
  have htotal : (p^d)^m+1=p^e+1 := by rw [←pow_mul,←de]
  have xd : m∣p^d+1 := by
    letI : Fact m.Prime := ⟨mp⟩
    rw [←htotal] at md
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr md
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at zero ⊢
    simpa only [ZMod.pow_card] using zero
  have x3 : p^d%3=1 := by
    change p^d ≡ 1 [MOD 3]
    simpa only [one_pow] using (show p ≡ 1 [MOD 3] from p3).pow d
  obtain ⟨t,tp,mt,t3,tax,td,no,ord⟩ := promote x3 mp m2 m3 xd
  rw [htotal] at td tax
  have nt : ¬t∣e := by
    intro dv
    have inS : t∈S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨tp,dv,eo.pos.ne'⟩,by omega,
      by have := rp.two_le; omega,t3,td⟩
    have := S.le_max' t inS
    change t≤ m at this
    omega
  have sm : s< m := sr.trans_le le
  have cop : s.Coprime m := (mp.coprime_iff_not_dvd.mpr (fun z => (not_le_of_gt sm) (Nat.le_of_dvd sp z))).symm
  have div : s∣d := cop.dvd_of_dvd_mul_right (de ▸ sd)
  obtain ⟨k,hk⟩ := div
  have ko := (Nat.odd_mul.mp (hk ▸ dodd)).2
  have qd : q∣p^d+1 := qs.trans (by rw [hk,pow_mul]; simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (p^s) 1)
  exact ⟨t,tp,le.trans_lt mt,fun eq => no (eq ▸ qd),t3,nt,td,tax⟩

theorem third {n p q r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (core : ∀ z,z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) (pm : p∈n.primeFactors)
    (ps : p∈S) (rs : r∈S) (p3 : p%3=1) (r3 : r%3=2)
    (uniq : ∀ t∈n.primeFactors,t%3=2 → t≠q → Even (n.factorization t))
    (po : Odd (n.factorization p)) (sd : s∣n.factorization p)
    (sp : 0<s) (qs : q∣p^s+1) (sr : s<r)
    (re : r∣n.factorization p) (rd : r∣p^n.factorization p+1) :
    3≤S.card ∧ ∃ t∈S,r<t ∧ t≠p ∧ t≠q ∧ t%3=2 ∧ ¬t∣n.factorization p ∧
      Odd ((p^n.factorization p+1).factorization t) ∧
      ∃ u∈n.primeFactors,u≠p ∧ u≠t ∧ t∣1+u^n.factorization u := by
  obtain ⟨rp,r2,_⟩ := (core r).mp rs
  obtain ⟨t,tp,gt,tq,t3,te,td,tax⟩ :=
    endpoint p3 po sd sp qs rp r2 r3 sr re rd
  have t2 : t≠2 := by have := rp.two_le; omega
  have all : 1+p^n.factorization p∣2*n :=
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn) ▸ dvd_prod_of_mem _ pm
  have tn := (tp.dvd_mul.mp ((show t∣1+p^n.factorization p by simpa only [add_comm] using td).trans all)).resolve_left
    (fun h => t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp h))
  have tm := Nat.mem_primeFactors.mpr ⟨tp,tn,hn.2.ne'⟩
  have ev := uniq t tm t3 tq
  have tpos := tp.factorization_pos_of_dvd hn.2.ne' tn
  have ts : t∈S := (core t).mpr ⟨tp,t2,(tp.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (by have := Nat.even_iff.mp ev; omega)⟩
  have diff : t≠p := by rintro rfl; omega
  have pr : p≠r := by rintro rfl; omega
  have cnt : 3≤S.card := by
    have incl : ({p,r,t}:Finset ℕ)⊆S := insert_subset ps (insert_subset rs (singleton_subset_iff.mpr ts))
    have h := card_le_card incl
    simpa [pr,diff.symm,ne_of_lt gt] using h
  obtain ⟨u,um,up,ud⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1.another_supplier hn tp t2 pm ev tax
  have ut : u≠t := by
    rintro rfl
    have self := dvd_pow_self u (show n.factorization u≠0 by omega)
    exact tp.not_dvd_one ((Nat.dvd_add_left self).mp ud)
  exact ⟨cnt,t,ts,gt,diff,tq,t3,te,tax,u,um,up,ut,ud⟩
/-- The same-order case with odd r-adic exponent in the merged cyclotomic reduction. -/
theorem shared_order {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (core : ∀ z,z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) (pm : p∈n.primeFactors)
    (ps : p∈S) (rs : r∈S) (p3 : p%3=1) (r3 : r%3=2)
    (uniq : ∀ t∈n.primeFactors,t%3=2 → n.factorization t%2=1 → t=q)
    (po : Odd (n.factorization p)) (rd : r∣p^n.factorization p+1)
    (odd : Odd ((n.factorization p).factorization r))
    (hs : 2<orderOf (-(p:ZMod q))) (sd : orderOf (-(p:ZMod q))∣n.factorization p)
    (div : orderOf (-(p:ZMod q))∣r-1) :
    3≤S.card ∧ ∃ t∈S,r<t ∧ t≠p ∧ t≠q ∧ t%3=2 ∧ ¬t∣n.factorization p ∧
      Odd ((p^n.factorization p+1).factorization t) ∧
      ∃ u∈n.primeFactors,u≠p ∧ u≠t ∧ t∣1+u^n.factorization u := by
  let s := orderOf (-(p:ZMod q))
  have rp := ((core r).mp rs).1
  obtain ⟨k,hk⟩ := sd
  have so := (Nat.odd_mul.mp (hk ▸ po)).1
  have pow := pow_orderOf_eq_one (x:=-(p:ZMod q))
  rw [so.neg_pow] at pow
  have qs : q∣p^s+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change (p:ZMod q)^orderOf (-(p:ZMod q))+1=0
    linear_combination -pow
  have re := Nat.dvd_of_mem_primeFactors (show r∈(n.factorization p).factorization.support from
    Finsupp.mem_support_iff.mpr (fun eq => (by decide : ¬Odd 0) (eq ▸ odd)))
  apply third hn S core pm ps rs p3 r3 _ po (s:=s) (show s∣n.factorization p from ⟨k,hk⟩) _ qs _ re rd
  · intro t mt t3 tq
    exact Nat.not_odd_iff_even.mp (fun h => tq (uniq t mt t3 (Nat.odd_iff.mp h)))
  · exact Nat.zero_lt_of_lt hs
  · have le := Nat.le_of_dvd (show 0<r-1 by have := rp.two_le; omega) div
    dsimp [s]
    omega

lemma simple_size {u t : ℕ} (up : u.Prime) (u2 : u≠2) (tp : t.Prime) (t2 : t≠2)
    (t3 : t%3=2) (dv : t∣u+1) : 4*t≤u+1 := by
  obtain ⟨d,hd⟩ := dv
  by_contra! small
  have low : d<4 := by
    by_contra! h
    have := Nat.mul_le_mul_left t h
    rw [Nat.mul_comm 4 t] at small
    omega
  have uo := Nat.odd_iff.mp (up.odd_of_ne_two u2)
  have odd := Nat.odd_iff.mp (tp.odd_of_ne_two t2)
  interval_cases d <;> first | omega | (
    have div : 3∣u := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp div
    omega)

theorem choices {n p t u : ℕ} (S : Finset ℕ) (core : ∀ z,z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (hn : Erdos1052.IsUnitaryPerfect n) (ts : t∈S) (t3 : t%3=2)
    (um : u∈n.primeFactors) (up : u≠p) (ut : u≠t) (ud : t∣1+u^n.factorization u) :
    t∣2^padicValNat 2 n+1 ∨
    (∃ z∈n.primeFactors,z≠2 ∧ z≠p ∧ z≠t ∧ n.factorization z=1 ∧ t∣z+1 ∧ 4*t≤z+1) ∨
    (∃ z∈S,z≠p ∧ z≠t ∧ t∣1+z^n.factorization z) := by
  by_cases even : u=2
  · subst u
    left
    simpa only [Nat.factorization_def n Nat.prime_two,add_comm] using ud
  have pr := Nat.prime_of_mem_primeFactors um
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors um)
  by_cases one : n.factorization u=1
  · have dv : t∣u+1 := by simpa [one,add_comm] using ud
    obtain ⟨tp,t2,_⟩ := (core t).mp ts
    exact Or.inr (Or.inl ⟨u,um,even,up,ut,one,dv,simple_size pr even tp t2 t3 dv⟩)
  · have sq := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization u by omega)
    exact Or.inr (Or.inr ⟨u,(core u).mpr ⟨pr,even,sq⟩,up,ut,ud⟩)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Odd ((n.factorization p).factorization r) ∧
           ∃ t∈S,r<t ∧ t≠p ∧ t≠q ∧ t%3=2 ∧ ¬t∣n.factorization p ∧
             Odd ((p^n.factorization p+1).factorization t) ∧ t ∣ 2 ^ padicValNat 2 n + 1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Odd ((n.factorization p).factorization r) ∧
           ∃ t∈S,r<t ∧ t≠p ∧ t≠q ∧ t%3=2 ∧ ¬t∣n.factorization p ∧
             Odd ((p^n.factorization p+1).factorization t) ∧ (∃ u∈n.primeFactors,u≠2 ∧ u≠p ∧ u≠t ∧ n.factorization u=1 ∧ t∣u+1 ∧ 4*t≤u+1))))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Odd ((n.factorization p).factorization r) ∧
           ∃ t∈S,r<t ∧ t≠p ∧ t≠q ∧ t%3=2 ∧ ¬t∣n.factorization p ∧
             Odd ((p^n.factorization p+1).factorization t) ∧ (∃ u∈S,u≠p ∧ u≠t ∧ t∣1+u^n.factorization u))))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn S core _ bad three parity ex cover
  obtain ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,
    free,ps,nonlin,old,hs,sd,sq,r,rs,rp,rq,r3,even,rd,ram,ord,div,odd⟩ := ex
  obtain ⟨cnt,t,ts,gt,tp,tq,t3,te,tax,u,um,up,ut,ud⟩ :=
    shared_order hn S core mp ps rs p3 r3 uniq (Nat.odd_iff.mpr pe) rd odd hs sd div
  rcases choices S core hn ts t3 um up ut ud with h|h|h
  · have lim := hA n hn S core cnt bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,ps,nonlin,old,
       hs,sd,sq,r,rs,rp,rq,r3,even,rd,ram,ord,div,odd,t,ts,gt,tp,tq,t3,te,tax,h⟩ cover
    omega
  · have lim := hB n hn S core cnt bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,ps,nonlin,old,
       hs,sd,sq,r,rs,rp,rq,r3,even,rd,ram,ord,div,odd,t,ts,gt,tp,tq,t3,te,tax,h⟩ cover
    omega
  · have lim := hC n hn S core cnt bad three parity
      ⟨q,mq,q3,q9,qe,uniq,bin,binAll,b4,b16,par,p,mp,ne,qd,pe,p3,free,ps,nonlin,old,
       hs,sd,sq,r,rs,rp,rq,r3,even,rd,ram,ord,div,odd,t,ts,gt,tp,tq,t3,te,tax,h⟩ cover
    omega
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1
