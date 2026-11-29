import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1
import Mathlib

/-! For a squarefree odd index with least prime p, the binary residue of its
cyclotomic factor at precision p+1 determines p exactly. When the index contains
at least two primes above three, a simple prime factor equal to the entire block
forces a smaller component through its odd successor. We use this for the
subfamily where the binary seed exhausts the ternary valuation. The remaining
families have an explicit additional ternary donor, or an exponent supported on
three and at most one larger prime.

The parent is due to @DPS0340. @scott-cmd11's reduction #63393 treats the
parity of the ternary exponent. The modulo-eight cyclotomic observation is due
to @aroth01 and @witeg4. The extraction of a prime congruent to two modulo
three follows @adammcarter. The product identity is due to Subbarao and Warren. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R2

open Finset Polynomial
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
/-- The expansion step used modulo eight by the preceding squarefree marker
extends to precision one binary digit beyond the least index prime. -/
theorem sharp_residues {p : ℕ} (pp : p.Prime) (p2 : p≠2) (T : Finset ℕ)
    (members : ∀ r∈T,r.Prime ∧ p<r) :
    let m := 2^(p+1)
    let c := (cyclotomic (2*(p*∏ r∈T,r)) (ZMod m)).eval 2
    (Even T.card → 3*c=1+(2:ZMod m)^p) ∧
    (Odd T.card → c=3+(2:ZMod m)^p) := by
  classical
  let m := 2^(p+1)
  let b : ZMod m := 2^p
  have ppos := pp.pos
  have twob : 2*b=0 := by
    dsimp [b,m]
    rw [← pow_succ',← Nat.cast_ofNat (R:=ZMod (2^(p+1))) (n:=2),← Nat.cast_pow,ZMod.natCast_self]
  have b2 : b*b=0 := by
    calc
      b*b = (2:ZMod m)^(p-1)*(2*b) := by change 2^p*b=_; rw [← mul_assoc,← pow_succ,show p-1+1=p by omega]
      _ = 0 := by rw [twob,mul_zero]
  have un : (1+b)*(1+b)=1 := by linear_combination twob+b2
  have tconv : 3*(1+b)=3+b := by linear_combination twob
  dsimp only
  change (Even T.card → 3*(cyclotomic (2*(p*∏ r∈T,r)) (ZMod m)).eval 2=1+b) ∧
    (Odd T.card → (cyclotomic (2*(p*∏ r∈T,r)) (ZMod m)).eval 2=3+b)
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty,mul_one,card_empty]
    have step := congrArg (Polynomial.eval (2:ZMod m))
      (cyclotomic_expand_eq_cyclotomic_mul pp (fun k : p∣2 => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp k)) (ZMod m))
    rw [expand_eval,eval_mul,cyclotomic_two,eval_add,eval_X,eval_one,eval_add,eval_X,eval_one] at step
    norm_num at step
    constructor
    · intro _; dsimp [b]; linear_combination -step
    · intro h; have := Nat.odd_iff.mp h; omega
  | @insert r T hnot ih =>
    have prevM (q : ℕ) (hq : q∈T) := members q (mem_insert_of_mem hq)
    have ⟨rp,pr⟩ := members r (mem_insert_self _ _)
    obtain ⟨prevE,prevO⟩ := ih prevM
    let d := p*∏ q∈T,q
    let x := (cyclotomic (2*d) (ZMod m)).eval 2
    let y := (cyclotomic (2*d*r) (ZMod m)).eval 2
    have dpos : 0<d := Nat.mul_pos pp.pos (prod_pos fun q hq => (prevM q hq).1.pos)
    have ndiv : ¬r ∣ 2*d := by
      intro h
      rcases rp.dvd_mul.mp h with h|h
      · have := Nat.le_of_dvd (by decide : 0<2) h
        have := pp.two_le
        omega
      · rcases rp.dvd_mul.mp h with h|h
        · exact (Nat.not_dvd_of_pos_of_lt pp.pos pr) h
        · obtain ⟨q,hq,k⟩ := (rp.prime.dvd_finsetProd_iff _).mp h
          exact hnot ((Nat.prime_dvd_prime_iff_eq rp (prevM q hq).1).mp k ▸ hq)
    have yz : y*x=1 := by
      have eq := congrArg (Polynomial.eval (2:ZMod m))
        (cyclotomic_expand_eq_cyclotomic_mul rp ndiv (ZMod m))
      rw [expand_eval,eval_mul] at eq
      have rz : (2:ZMod m)^r=0 := by
        have dvr : m ∣ 2^r := pow_dvd_pow _ (by omega)
        exact_mod_cast (ZMod.natCast_eq_zero_iff (2^r) m).mpr dvr
      rw [rz,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega)] at eq
      exact eq.symm
    rw [prod_insert hnot,card_insert_of_notMem hnot,
      show 2*(p*(r*∏ q∈T,q))=2*d*r by dsimp [d]; ring]
    change (Even (T.card+1) → 3*y=1+b) ∧ (Odd (T.card+1) → y=3+b)
    constructor
    · intro h
      have po : Odd T.card := by rw [Nat.even_iff] at h; rw [Nat.odd_iff]; omega
      have px : x=3+b := prevO po
      calc
        3*y = y*x*(1+b) := by rw [px,←tconv]; linear_combination -(3*y)*(un)
        _ = _ := by rw [yz,one_mul]
    · intro h
      have pe : Even T.card := by rw [Nat.odd_iff] at h; rw [Nat.even_iff]; omega
      have px : 3*x=1+b := prevE pe
      calc
        y = y*((1+b)*(1+b)) := by rw [un,mul_one]
        _ = y*x*(3*(1+b)) := by rw [←px]; ring
        _ = 3+b := by rw [yz,one_mul,tconv]

lemma sharp_digit {p x c : ℕ} (bound : c<2^p)
    (modulo : x ≡ c+2^p [MOD 2^(p+1)]) :
    c+2^p ≤ x ∧ (x-c).factorization 2=p := by
  have remainder : c+2^p < 2^(p+1) := by rw [pow_succ]; omega
  change x%2^(p+1)=(c+2^p)%2^(p+1) at modulo
  rw [Nat.mod_eq_of_lt remainder] at modulo
  let k := x/2^(p+1)
  have eq : x=c+2^p*(1+2*k) := by
    have h := Nat.mod_add_div x (2^(p+1))
    change x%2^(p+1)+2^(p+1)*k=x at h
    rw [modulo,pow_succ] at h
    rw [←h]; ring
  constructor
  · rw [eq]
    have := Nat.le_mul_of_pos_right (2^p) (show 0<1+2*k by omega)
    omega
  · have odd : ¬2∣1+2*k := by omega
    rw [eq,Nat.add_sub_cancel_left,Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd odd,add_zero]

theorem block_values {p : ℕ} (pp : p.Prime) (p2 : p≠2) (T : Finset ℕ)
    (members : ∀ r∈T,r.Prime ∧ p<r) :
    let C := ((cyclotomic (2*(p*∏ r∈T,r)) ℤ).eval 2).natAbs
    (Even T.card → 1+2^p≤3*C ∧ (3*C-1).factorization 2=p) ∧
    (Odd T.card → 3+2^p≤C ∧ (C-3).factorization 2=p) := by
  intro C
  let m := 2^(p+1)
  let i := 2*(p*∏ r∈T,r)
  have cast : (C:ZMod m)=(cyclotomic i (ZMod m)).eval 2 := by
    have hpos := cyclotomic_pos' i (show (1:ℤ)<2 by decide)
    change (((cyclotomic i ℤ).eval 2).natAbs:ZMod m)=_
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hpos]
    simpa using (cyclotomic.eval_apply (2:ℤ) i (Int.castRingHom (ZMod m))).symm
  have ⟨ev,od⟩ := sharp_residues pp p2 T members
  change (Even T.card → 3*(cyclotomic i (ZMod m)).eval 2=1+2^p) at ev
  change (Odd T.card → (cyclotomic i (ZMod m)).eval 2=3+2^p) at od
  rw [← cast] at ev od
  have large : 3<2^p := by
    have := Nat.pow_le_pow_right (by decide : 0<2) pp.two_le
    norm_num at this
    omega
  constructor
  · intro h
    apply sharp_digit (by omega)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using ev h
  · intro h
    apply sharp_digit large
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using od h

lemma cyclo_divides_add {d : ℕ} (pos : 0<d) :
    ((cyclotomic (2*d) ℤ).eval 2).natAbs ∣ 2^d+1 := by
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (n:=2*d) (d:=d) (Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩)
  have ev := map_dvd (evalRingHom (2:ℤ)) h
  change _ ∣ _ at ev
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at ev
  have eq : (2:ℤ)^(2*d)-1=(2^d-1)*(2^d+1) := by rw [Nat.mul_comm,pow_mul]; ring
  rw [eq] at ev
  have nz : (2:ℤ)^d-1≠0 := by have := one_lt_pow₀ (by decide : 1<(2:ℤ)) pos.ne'; omega
  have := (mul_dvd_mul_iff_left nz).mp ev
  rw [show (2:ℤ)^d+1=((2^d+1:ℕ):ℤ) by push_cast; rfl] at this
  exact Int.natAbs_dvd_natAbs.mpr this

lemma divides_seed {a d : ℕ} (odd : Odd a) (da : d ∣ a) :
    ((cyclotomic (2*d) ℤ).eval 2).natAbs ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := da
  have ok := (Nat.odd_mul.mp (hk ▸ odd)).2
  have dp := (Nat.odd_mul.mp (hk ▸ odd)).1.pos
  have dvs := Odd.nat_add_dvd_pow_add_pow (2^d) 1 ok
  rw [one_pow,← pow_mul,←hk] at dvs
  exact (cyclo_divides_add dp).trans dvs

lemma cyclo_mod_three {p : ℕ} (pp : p.Prime) (hp : 3<p) (T : Finset ℕ)
    (members : ∀ r∈T,r.Prime ∧ p<r) :
    let C := ((cyclotomic (2*(p*∏ r∈T,r)) ℤ).eval 2).natAbs
    C%3≠0 ∧ (T.Nonempty → C%3=1) := by
  let val (T : Finset ℕ) := (cyclotomic (2*(p*∏ r∈T,r)) (ZMod 3)).eval 2
  have cast (U : Finset ℕ) : (((cyclotomic (2*(p*∏ r∈U,r)) ℤ).eval 2).natAbs : ZMod 3)=val U := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (cyclotomic_pos' _ (show (1:ℤ)<2 by decide))]
    simpa [val] using (cyclotomic.eval_apply (2:ℤ) (2*(p*∏ r∈U,r)) (Int.castRingHom (ZMod 3))).symm
  have aux : val T ≠ 0 ∧ (T.Nonempty → val T=1) := by
    classical
    induction T using Finset.induction_on with
    | empty =>
      have : Fact p.Prime := ⟨pp⟩
      have po := pp.odd_of_ne_two (by omega)
      have e1 := congrArg (Polynomial.eval (2:ZMod 3))
        (cyclotomic_expand_eq_cyclotomic_mul pp pp.not_dvd_one (ZMod 3))
      have ro : (2:ZMod 3)^p=2 := by rw [show (2:ZMod 3)=-1 by decide,po.neg_one_pow]
      rw [expand_eval,eval_mul,one_mul,cyclotomic_one,eval_sub,eval_sub,eval_X,eval_X,eval_one,eval_one,ro] at e1
      have cp : (cyclotomic p (ZMod 3)).eval 2=1 := by
        norm_num at e1
        exact e1.symm
      have step := congrArg (Polynomial.eval (2:ZMod 3))
        (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two po.not_two_dvd_nat (ZMod 3))
      rw [expand_eval,eval_mul,show (2:ZMod 3)^2=1 by decide,eval_one_cyclotomic_prime,cp,mul_one,Nat.mul_comm] at step
      have pe : (p:ZMod 3)≠0 := by
        intro eq
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp ((ZMod.natCast_eq_zero_iff _ _).mp eq)
        omega
      simpa [val,←step] using pe
    | @insert r T hn ih =>
      have m (q : ℕ) (hq : q∈T) := members q (mem_insert_of_mem hq)
      have prev := (ih m).1
      obtain ⟨rp,pr⟩ := members r (mem_insert_self _ _)
      let d := 2*(p*∏ q∈T,q)
      have nd : ¬r ∣ d := by
        intro h
        rcases rp.dvd_mul.mp h with h|h
        · have := Nat.le_of_dvd (by decide : 0<2) h; omega
        · rcases rp.dvd_mul.mp h with h|h
          · exact (Nat.not_dvd_of_pos_of_lt pp.pos pr) h
          · obtain ⟨q,hq,dv⟩ := (rp.prime.dvd_finsetProd_iff _).mp h
            exact hn ((Nat.prime_dvd_prime_iff_eq rp (m q hq).1).mp dv ▸ hq)
      have eq := congrArg (Polynomial.eval (2:ZMod 3)) (cyclotomic_expand_eq_cyclotomic_mul rp nd (ZMod 3))
      rw [expand_eval,eval_mul,show (2:ZMod 3)^r=2 by
        rw [show (2:ZMod 3)=-1 by decide,(rp.odd_of_ne_two (by omega)).neg_one_pow]] at eq
      have h1 : (cyclotomic (d*r) (ZMod 3)).eval 2=1 := by
        apply mul_right_cancel₀ (show (cyclotomic d (ZMod 3)).eval 2 ≠ 0 from prev)
        rw [←eq,one_mul]
      have new : val (insert r T)=1 := by
        dsimp [val]; rw [prod_insert hn,show 2*(p*(r*∏ q∈T,q))=d*r by dsimp [d]; ring,h1]
      exact ⟨by rw [new]; decide,fun _ => new⟩
  intro C
  have eq := congrArg ZMod.val (cast T)
  rw [ZMod.val_natCast] at eq
  change C%3=(val T).val at eq
  constructor
  · intro bad
    exact aux.1 (by apply ZMod.val_injective; simpa [←eq] using bad)
  · intro ne
    rw [eq,aux.2 ne]; decide

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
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

lemma saturated_three {n a r : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (ha : a=n.factorization 2) (oa : Odd a) (rp : r.Prime) (r2 : r≠2)
    (rn : r ∣ n) (rm : r%3=2) : Even (n.factorization r) ∨ a.factorization 3+2≤n.factorization 3 := by
  by_cases h : Even (n.factorization r)
  · exact Or.inl h
  right
  let F := fun q => 1+q^n.factorization q
  have bal : (∏ q∈n.primeFactors,F q)=2*n := (sum_udiv_eq_prod up.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect up).2
  have rn' := Nat.mem_primeFactors.mpr ⟨rp,rn,up.2.ne'⟩
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by rw [←ha]; exact oa.pos.ne'),up.2.ne'⟩
  have sub : ({2,r}:Finset ℕ) ⊆ n.primeFactors := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro two rn'
  have dbl := prod_dvd_prod_of_subset {2,r} n.primeFactors F sub
  rw [bal,prod_insert (by simpa using r2.symm : 2∉({r}:Finset ℕ)),prod_singleton] at dbl
  have lift := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) oa
  simp only [one_pow,←Nat.factorization_def _ Nat.prime_three] at lift
  have seedv : (2^a+1).factorization 3=1+a.factorization 3 := by norm_num at lift; omega
  have first : 3^(1+a.factorization 3) ∣ F 2 := by
    dsimp [F]; rw [←ha,Nat.add_comm 1 (2^a)]
    exact (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr seedv.ge
  have second : 3 ∣ F r := by
    have o : Odd (n.factorization r) := Nat.not_even_iff_odd.mp h
    have v := Odd.nat_add_dvd_pow_add_pow r 1 o
    rw [one_pow] at v
    simpa [F,Nat.add_comm] using (show 3∣r+1 by omega).trans v
  have total := (Nat.mul_dvd_mul first second).trans dbl
  rw [←pow_succ] at total
  have rank := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) up.2.ne')).mp total
  rw [Nat.factorization_mul (by decide) up.2.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2)] at rank
  omega

theorem restricted_successor {p n a : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (ha : a=n.factorization 2)
    (oa : Odd a) (pp : p.Prime) (hp : 3<p) (T : Finset ℕ) (many : T.Nonempty)
    (members : ∀ r∈T,r.Prime ∧ p<r) (idx : (p*∏ r∈T,r) ∣ a)
    (seed : 2^a+1 ∣ n) :
    let C := ((cyclotomic (2*(p*∏ r∈T,r)) ℤ).eval 2).natAbs
    let y := (C+1)/4
    C.Prime → n.factorization C=1 →
      y ∣ n ∧ (Even T.card → y%24=11 ∧ (3*y-1).factorization 2=p-2) ∧
      (Odd T.card → y%24=17 ∧ (y-1).factorization 2=p-2) ∧
      ∃ r : ℕ, r.Prime ∧ r ∣ y ∧ r<C ∧ r%3=2 ∧
        (Even (n.factorization r) ∨ a.factorization 3+2≤n.factorization 3) := by
  intro C y cprime cs
  have pm : p≠2 := by omega
  have pl : 5≤p := by have := pp.odd_of_ne_two pm; rw [Nat.odd_iff] at this; omega
  have ⟨en,on⟩ := block_values pp pm T members
  change (Even T.card → 1+2^p≤3*C ∧ (3*C-1).factorization 2=p) at en
  change (Odd T.card → 3+2^p≤C ∧ (C-3).factorization 2=p) at on
  have C3 : C%3=1 := (cyclo_mod_three pp hp T members).2 many
  have big : 32≤2^p := show 2^5≤2^p from Nat.pow_le_pow_right (by decide) pl
  have eo : Even T.card → C%32=11 := by
    intro h
    obtain ⟨lo,v⟩ := en h
    have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3*C-1≠0)).mpr (pl.trans v.ge)
    change 32 ∣ 3*C-1 at dv
    omega
  have oo : Odd T.card → C%32=3 := by
    intro h
    obtain ⟨lo,v⟩ := on h
    have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : C-3≠0)).mpr (pl.trans v.ge)
    change 32 ∣ C-3 at dv
    omega
  have clazz : C%32=11 ∨ C%32=3 := (Nat.even_or_odd T.card).imp eo oo
  have ydef : y=(C+1)/4 := rfl
  have y3 : y%3=2 := by omega
  have yl : 1<y := by rcases Nat.even_or_odd T.card with h|h <;> first | have := (en h).1; omega | have := (on h).1; omega
  have y2 : ¬2∣y := by omega
  have co : C∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨cprime,(divides_seed oa idx).trans seed,up.2.ne'⟩
  have bal := (sum_udiv_eq_prod up.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect up).2
  have f : C+1 ∣ 2*n := by
    rw [←bal]
    simpa [cs,Nat.add_comm] using dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) co
  have yn : y∣n := ((Nat.prime_two.coprime_iff_not_dvd.mpr y2).symm.dvd_of_dvd_mul_left)
    ((Nat.div_dvd_of_dvd (by omega : 4∣C+1)).trans f)
  refine ⟨yn,fun h => ⟨by have := eo h; omega,?_⟩,fun h => ⟨by have := oo h; omega,?_⟩,?_⟩
  · have v := (en h).2
    rw [show 3*C-1=4*(3*y-1) by omega,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
      show (4:ℕ).factorization 2=2 from Nat.factorization_pow_self (n:=2) Nat.prime_two] at v
    omega
  · have v := (on h).2
    rw [show C-3=4*(y-1) by omega,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
      show (4:ℕ).factorization 2=2 from Nat.factorization_pow_self (n:=2) Nat.prime_two] at v
    omega
  · obtain ⟨r,rp,ry,rm⟩ := exists_prime_mod3 y y3
    have lr := Nat.le_of_dvd (by omega : 0<y) ry
    exact ⟨r,rp,ry,by omega,rm,saturated_three up ha oa rp (fun e => y2 (e ▸ ry)) (ry.trans yn) rm⟩

lemma ternary_exact {n a : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (ha : a=n.factorization 2) (oa : Odd a) :
    let D := (n.primeFactors.erase 2).filter (fun r => r%3=2 ∧ Odd (n.factorization r))
    n.factorization 3=1+a.factorization 3+
      ∑ r∈D, ((r+1).factorization 3+(n.factorization r).factorization 3) ∧
    1+a.factorization 3+D.card≤n.factorization 3 := by
  classical
  intro D
  let P := n.primeFactors.erase 2
  let F := fun q => 1+q^n.factorization q
  have eq : (∏ q∈n.primeFactors,F q)=2*n := (sum_udiv_eq_prod up.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect up).2
  have bal := congrArg (fun v : ℕ => v.factorization 3) eq
  change (∏ q∈n.primeFactors,F q).factorization 3=(2*n).factorization 3 at bal
  rw [Nat.factorization_prod_apply (by intro q _; dsimp [F]; positivity),Nat.factorization_mul (by decide) up.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),zero_add] at bal
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by rw [←ha]; exact oa.pos.ne'),up.2.ne'⟩
  have seed := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) oa
  simp only [one_pow,←Nat.factorization_def _ Nat.prime_three] at seed
  have twoV : (F 2).factorization 3=1+a.factorization 3 := by
    dsimp [F]; rw [←ha,Nat.add_comm 1]; norm_num at seed; omega
  have test (r : ℕ) (hr : r ∈ P) : 3 ∣ F r ↔ r%3=2 ∧ Odd (n.factorization r) := by
    have re := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr)).factorization_pos_of_dvd up.2.ne'
      (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hr))
    by_cases rm : r%3=2
    · have residue : (r:ZMod 3)=-1 := by
        have mod : r ≡ 2 [MOD 3] := by simpa [Nat.ModEq] using rm
        have cc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
        simpa only [show ((2:ℕ):ZMod 3)=-1 by decide] using cc
      rw [←ZMod.natCast_eq_zero_iff]
      dsimp [F]
      push_cast
      rw [residue]
      constructor
      · intro h
        refine ⟨rm,(neg_one_pow_eq_neg_one_iff_odd (show (-1:ZMod 3)≠1 by decide)).mp ?_⟩
        linear_combination h
      · rintro ⟨_,ho⟩
        rw [ho.neg_one_pow]; decide
    · have rem : r%3=0 ∨ r%3=1 := by omega
      rw [←ZMod.natCast_eq_zero_iff]; dsimp [F]; push_cast
      rcases rem with h|h
      · have z : (r:ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
        simp [z,zero_pow re.ne',rm]
      · have z : (r:ZMod 3)=1 := by
          exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (show r≡1 [MOD 3] by simpa [Nat.ModEq] using h)
        rw [z,one_pow]
        norm_num [rm]
        decide
  have valuation (r : ℕ) (h : r∈D) :
      (F r).factorization 3=(r+1).factorization 3+(n.factorization r).factorization 3 := by
    obtain ⟨_,rm,ore⟩ := mem_filter.mp h
    have v := padicValNat.pow_add_pow (p:=3) (x:=r) (y:=1) (by decide : Odd 3) (by omega : 3∣r+1) (by omega : ¬3∣r) ore
    simp only [one_pow,←Nat.factorization_def _ Nat.prime_three] at v
    simpa only [F,Nat.add_comm 1] using v
  have s : (∑ r∈P,(F r).factorization 3)=∑ r∈D,((r+1).factorization 3+(n.factorization r).factorization 3) := by
    calc
      _ = ∑ r∈D,(F r).factorization 3 := by
        symm
        apply sum_subset (filter_subset _ _)
        intro r hr out
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h
        exact out (mem_filter.mpr ⟨hr,(test r hr).mp h⟩)
      _ = _ := sum_congr rfl valuation
  have extracted := sum_erase_add n.primeFactors (fun q => (F q).factorization 3) two
  change (∑ r∈P,(F r).factorization 3)+(F 2).factorization 3=_ at extracted
  rw [twoV,bal,s] at extracted
  have le : D.card≤∑ r∈D,((r+1).factorization 3+(n.factorization r).factorization 3) := by
    calc
      _ = ∑ _∈D,1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro r h
        obtain ⟨_,rm,_⟩ := mem_filter.mp h
        have pos := (Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp (by omega : 3∣r+1)
        change 1≤(r+1).factorization 3 at pos
        omega
  omega

lemma sparse_support {a : ℕ} (oa : Odd a) (one : (a.primeFactors.erase 3).card ≤ 1) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ a=3^a.factorization 3*p^a.factorization p := by
  classical
  let P := a.primeFactors.erase 3
  have choosep : ∃ p : ℕ, p.Prime ∧ 5≤p ∧ P ⊆ {p} := by
    by_cases ne : P.Nonempty
    · obtain ⟨p,hp⟩ := ne
      have pi := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
      have p2 : p≠2 := fun e => oa.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp))
      have p3 := (mem_erase.mp hp).1
      have pp := pi.two_le
      have op := Nat.odd_iff.mp (pi.odd_of_ne_two p2)
      refine ⟨p,pi,by omega,fun q hq => mem_singleton.mpr ?_⟩
      exact card_le_one_iff.mp one hq hp
    · exact ⟨5,by decide,by decide,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
  obtain ⟨p,pp,pl,sub⟩ := choosep
  have cover : a.primeFactors ⊆ {3,p} := by
    intro q hq
    by_cases h : q=3
    · simp [h]
    · exact mem_insert_of_mem (sub (mem_erase.mpr ⟨h,hq⟩))
  have enlarge : (∏ q∈a.primeFactors,q^a.factorization q)=∏ q∈({3,p}:Finset ℕ),q^a.factorization q := by
    apply prod_subset cover
    intro q _ hq
    have zero : a.factorization q=0 := Finsupp.notMem_support_iff.mp hq
    rw [zero,pow_zero]
  rw [← Nat.prod_primeFactors_pow_factorization oa.pos.ne',prod_insert (by simpa using (show 3≠p by omega) : 3∉({p}:Finset ℕ)),prod_singleton] at enlarge
  exact ⟨p,pp,pl,enlarge⟩

/-- Positive odd-component expenditure beyond the binary seed. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let e := n.factorization
    let P := n.primeFactors.erase 2
    let D := P.filter (fun r => r%3=2 ∧ Odd (e r))
    ¬Squarefree (n/2^a) → Odd a → 3∣n → 2^a+1 ∣ n/2^a →
    n.primeFactors.card≤a+2 →
    (3≤a → (4/3:ℚ)≤∏ r∈P.erase 3,(1+((r:ℚ)^e r)⁻¹)) →
    D.Nonempty → e 3=1+a.factorization 3+∑ r∈D,((r+1).factorization 3+(e r).factorization 3) →
    1+a.factorization 3+D.card≤e 3 → a≤A

/-- The binary seed exhausts the ternary exponent and the index has sparse support. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let e := n.factorization
    let P := n.primeFactors.erase 2
    let D := P.filter (fun r => r%3=2 ∧ Odd (e r))
    ¬Squarefree (n/2^a) → Odd a → 3∣n → 2^a+1 ∣ n/2^a →
    n.primeFactors.card≤a+2 →
    (3≤a → (4/3:ℚ)≤∏ r∈P.erase 3,(1+((r:ℚ)^e r)⁻¹)) →
    D=∅ → e 3=1+a.factorization 3 →
    ∀ p : ℕ, p.Prime → 5≤p → a=3^a.factorization 3*p^a.factorization p → a≤A

/-- Full ternary expenditure by the seed forces even-exponent descendants of each simple prime block. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let e := n.factorization
    let P := n.primeFactors.erase 2
    let D := P.filter (fun r => r%3=2 ∧ Odd (e r))
    ¬Squarefree (n/2^a) → Odd a → 3∣n → 2^a+1 ∣ n/2^a →
    n.primeFactors.card≤a+2 →
    (3≤a → (4/3:ℚ)≤∏ r∈P.erase 3,(1+((r:ℚ)^e r)⁻¹)) →
    D=∅ → e 3=1+a.factorization 3 → 2≤(a.primeFactors.erase 3).card →
    (∀ (p : ℕ) (T : Finset ℕ), p.Prime → 3<p → T.Nonempty →
      (∀ r∈T,r.Prime ∧ p<r) → (p*∏ r∈T,r) ∣ a →
      let C := ((cyclotomic (2*(p*∏ r∈T,r)) ℤ).eval 2).natAbs
      let y := (C+1)/4
      C∣n ∧ (Even T.card → 1+2^p≤3*C ∧ (3*C-1).factorization 2=p) ∧
      (Odd T.card → 3+2^p≤C ∧ (C-3).factorization 2=p) ∧
      (C.Prime → e C=1 → y∣n ∧
        (Even T.card → y%24=11 ∧ (3*y-1).factorization 2=p-2) ∧
        (Odd T.card → y%24=17 ∧ (y-1).factorization 2=p-2) ∧
        ∃ r : ℕ, r.Prime ∧ r∣y ∧ r<C ∧ r%3=2 ∧ Even (e r) ∧ 2≤e r)) → a≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n up nonsq oa three _ _ _ count tail divides _ _
  let a := padicValNat 2 n
  let P := n.primeFactors.erase 2
  let D := P.filter (fun r => r%3=2 ∧ Odd (n.factorization r))
  have ha : a=n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  obtain ⟨ledger,capacity⟩ := ternary_exact up ha oa
  by_cases pos : D.Nonempty
  · exact (hA n up nonsq oa three divides count tail pos ledger capacity).trans (le_max_left _ _)
  have empty : D=∅ := not_nonempty_iff_eq_empty.mp pos
  have sat : n.factorization 3=1+a.factorization 3 := by
    change n.factorization 3=1+a.factorization 3+∑ r∈D,((r+1).factorization 3+(n.factorization r).factorization 3) at ledger
    simpa only [empty,sum_empty,add_zero] using ledger
  by_cases one : (a.primeFactors.erase 3).card ≤ 1
  · obtain ⟨p,pp,large,form⟩ := sparse_support oa one
    exact (hB n up nonsq oa three divides count tail empty sat p pp large form).trans ((le_max_left B C).trans (le_max_right A _))
  · have d2 : 2^a ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization up.2.ne').mpr ha.le
    have seed : 2^a+1 ∣ n := divides.trans (Nat.div_dvd_of_dvd d2)
    apply le_trans (hC n up nonsq oa three divides count tail empty sat (by change 2≤(a.primeFactors.erase 3).card; omega) ?_) ((le_max_right B C).trans (le_max_right A _))
    intro p T pp high ne mem idx block y
    have ⟨e,o⟩ := block_values pp (by omega) T mem
    refine ⟨(divides_seed oa idx).trans seed,e,o,?_⟩
    intro bp simple
    obtain ⟨yn,ev,od,r,rp,ry,rb,rm,even⟩ := restricted_successor up ha oa pp high T ne mem idx seed bp simple
    have re := rp.factorization_pos_of_dvd up.2.ne' (ry.trans yn)
    have oe : Even (n.factorization r) := even.resolve_right (by omega)
    exact ⟨yn,ev,od,r,rp,ry,rb,rm,oe,by rw [Nat.even_iff] at oe; omega⟩
end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R2
