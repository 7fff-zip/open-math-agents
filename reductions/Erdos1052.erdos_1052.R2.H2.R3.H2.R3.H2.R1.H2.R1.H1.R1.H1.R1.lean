import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
At a jump of binary exponent e, set G = 1 + f(i) - f(i+1). Then
G = f(i+1)(2^e - 1). For odd e ≥ 15 every prime factor q of the
Mersenne cofactor is at least 2*minFac(e)+1 and is 1 or 7 modulo 8.
At least one is 7 modulo 8. A composite cofactor has at least two
distinct prime factors. The reverse cutoff comparison uses a divisor
of 2^r-1 whenever r divides e. These comparisons transfer the rough
tail from exponents to observable prime gaps in both directions.
The prime-power Mersenne dichotomy below is from the MersenneIndex
argument in the fixed-764 reduction ending R2.H3.R1.H1.R1.H1.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1

open Nat Finset
open scoped BigOperators Classical

/-- Rough high gaps whose cofactor is a prime 7 modulo 40. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ C K : ℕ, 3≤C ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors,(1+p^b.factorization p)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i≤L, f i∈S) →
    (∀ i<L, 32∣1+f i ∧ ordCompl[2] (1+f i)=f (i+1)) →
    (∀ i<L, f i%480=223 ∧ f (i+1)%480=223 ∧ (1+f i).factorization 2%4=3) →
    let gap (i : ℕ) := 1+f i-f (i+1)
    ((range L).filter (fun i => 32768∣1+f i ∧ (∀ q, q.Prime → q∣gap i → C<q) ∧
      ∃ q : ℕ, q.Prime ∧ q%40=7 ∧ q≠f (i+1) ∧ gap i=f (i+1)*q)).card ≤ K

/-- Rough high gaps whose cofactor has at least two distinct large prime divisors. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ C K : ℕ, 3≤C ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors,(1+p^b.factorization p)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i≤L, f i∈S) →
    (∀ i<L, 32∣1+f i ∧ ordCompl[2] (1+f i)=f (i+1)) →
    (∀ i<L, f i%480=223 ∧ f (i+1)%480=223 ∧ (1+f i).factorization 2%4=3) →
    let gap (i : ℕ) := 1+f i-f (i+1)
    ((range L).filter (fun i => 32768∣1+f i ∧ (∀ q, q.Prime → q∣gap i → C<q) ∧
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q%8=7 ∧ (r%8=1 ∨ r%8=7) ∧
        f (i+1)*(q*r) ∣ gap i)).card ≤ K

private theorem odd_geometric_quotient {b : ℕ} (hb : Odd b) (k : ℕ) :
    ∃ c : ℕ, b^(2*k+1)+1=(b+1)*(2*c+1) := by
  obtain ⟨h,rfl⟩ := hb
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨c,e⟩ := ih
    refine ⟨(2*h+1)^2*c+(2*h+1)*h,?_⟩
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    nlinarith only [congrArg (fun n : ℕ => n*(2*h+1)^2) e]

/-- A prime power one below a power of two of exponent at least two is prime. -/
theorem prime_power_mersenne {u : ℕ} (hu : 2≤u) (power : IsPrimePow (2^u-1)) :
    (2^u-1).Prime := by
  obtain ⟨p,s,hp,hs,eq⟩ := (isPrimePow_nat_iff _).mp power
  have pp := hp.pos
  have evenU : 4 ∣ 2^u := by
    change 2^2 ∣ 2^u
    exact pow_dvd_pow 2 hu
  have ep : p^s+1=2^u := by rw [eq,Nat.sub_add_cancel Nat.one_le_two_pow]
  have p2 : p≠2 := by
    intro w
    subst p
    have evs := dvd_pow_self 2 hs.ne'
    omega
  have od := hp.odd_of_ne_two p2
  rcases Nat.even_or_odd s with hs0 | hs1
  · obtain ⟨k,ek⟩ := hs0
    have sqn : Odd (p^k) := od.pow
    obtain ⟨z,hz⟩ := sqn
    rw [ek,pow_add,hz] at ep
    have ev : (2*z+1)*(2*z+1)+1=4*(z*z+z)+2 := by ring
    omega
  · obtain ⟨k,ek⟩ := hs1
    obtain ⟨c,ec⟩ := odd_geometric_quotient od k
    rw [←ek,ep] at ec
    have dc : 2*c+1∣2^u := ec ▸ dvd_mul_left _ _
    obtain ⟨j,_,ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dc
    have zer : j=0 := by
      by_contra ne
      have twodiv := dvd_pow_self 2 ne
      omega
    rw [zer,pow_zero] at ej
    rw [ej,mul_one] at ec
    have same : p^s=p^1 := by simp only [pow_one]; omega
    have se := Nat.pow_right_injective hp.one_lt same
    rw [←eq,se,pow_one]
    exact hp

/-- Precisely the prime Mersenne indices can have a singleton factor support. -/
theorem mersenne_dichotomy {u : ℕ} (hu : 2≤u) :
    (u.Prime ∧ (2^u-1).Prime) ∨ 2≤(2^u-1).primeFactors.card := by
  by_cases h : 2≤(2^u-1).primeFactors.card
  · exact Or.inr h
  have big : 1<2^u-1 := by have := Nat.pow_le_pow_right (by decide : 0<2) hu; omega
  have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr big)
  have p := prime_power_mersenne hu (isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega))
  exact Or.inl ⟨Nat.Prime.of_mersenne p,p⟩

theorem gap_identity {x y e : ℕ} (edge : 1+x=2^e*y) : 1+x-y=(2^e-1)*y := by
  rw [edge,Nat.sub_mul,one_mul]

theorem factor_constraints {e q : ℕ} (cls : e%4=3) (pq : q.Prime) (dvd : q ∣ 2^e-1) :
    2*e.minFac ≤ q-1 ∧ (q%8=1 ∨ q%8=7) := by
  let : Fact q.Prime := ⟨pq⟩
  have epos : 0<e := by omega
  have powPos : 1≤(2:ℕ)^e := Nat.one_le_two_pow
  have unity : (2:ZMod q)^e=1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr dvd
    rw [Nat.cast_sub powPos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have nz : (2:ZMod q)≠0 := by
    intro zero
    rw [zero,zero_pow epos.ne'] at unity
    exact zero_ne_one unity
  have q2 : q≠2 := fun eq => nz ((ZMod.natCast_eq_zero_iff 2 q).mpr (eq ▸ dvd_rfl))
  let d := orderOf (2:ZMod q)
  have de : d∣e := orderOf_dvd_of_pow_eq_one unity
  have dp : d∣q-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have dpos : 0<d := Nat.pos_of_dvd_of_pos de epos
  have d1 : d≠1 := by
    intro h
    have twoOne := orderOf_eq_one_iff.mp h
    have : (1:ZMod q)=0 := by linear_combination twoOne
    exact one_ne_zero this
  have primeD := Nat.minFac_prime d1
  have emin := (Nat.minFac_le_of_dvd primeD.two_le ((Nat.minFac_dvd d).trans de)).trans
    (Nat.minFac_le dpos)
  obtain ⟨k,eqk⟩ := dp
  have deOdd : ¬2 ∣ d := by
    intro t
    have := t.trans de
    omega
  have evenQ : 2 ∣ q-1 := (even_iff_two_dvd.mp (pq.even_sub_one q2))
  have qge := pq.two_le
  have k2 : 2≤k := by
    by_contra! below
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · rw [Nat.mul_zero] at eqk
      omega
    · rw [Nat.mul_one] at eqk
      exact deOdd (eqk ▸ evenQ)
  have twice := Nat.mul_le_mul_left d k2
  have eodd : e=e/2+e/2+1 := by omega
  have twoSq : IsSquare (2:ZMod q) := by
    refine ⟨2^(e/2+1),?_⟩
    rw [←pow_add,show e/2+1+(e/2+1)=e+1 by omega,pow_succ,unity,one_mul]
  exact ⟨by omega,(ZMod.exists_sq_eq_two_iff q2).mp twoSq⟩

theorem product_one {l : List ℕ} (good : ∀ p∈l, p%8=1) : l.prod%8=1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.prod_cons,Nat.mul_mod,good p (by simp),ih (fun q h => good q (by simp [h]))]

theorem cofactor_residue {e : ℕ} (cls : e%4=3) :
    (2^e-1)%40=7 := by
  have big : 8≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤e)
  have eight : (8:ℕ) ∣ 2^e := pow_dvd_pow 2 (by omega : 3≤e)
  have phase (n : ℕ) : 2^n%5=if n%4=0 then 1 else if n%4=1 then 2 else if n%4=2 then 4 else 3 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ,Nat.mul_mod,ih]; split_ifs <;> omega
  have value := phase e
  rw [cls] at value
  norm_num at value
  have f5 : Nat.ModEq 5 (2^e-1) 7 := by change (2^e-1)%5=2; omega
  have f8 : Nat.ModEq 8 (2^e-1) 7 := by change (2^e-1)%8=7; omega
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 8)).mp ⟨f5,f8⟩

theorem cofactor_shapes {e y : ℕ} (cls : e%4=3) (res : y%480=223) :
    (∃ q : ℕ, q.Prime ∧ q%40=7 ∧ q≠y ∧ (2^e-1)*y=y*q) ∨
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q%8=7 ∧ (r%8=1 ∨ r%8=7) ∧
      y*(q*r) ∣ (2^e-1)*y) := by
  let n : ℕ := 2^e-1
  have n40 : n%40=7 := cofactor_residue cls
  rcases mersenne_dichotomy (by omega : 2≤e) with ⟨_,prime⟩|many
  · exact Or.inl ⟨n,prime,n40,by omega,Nat.mul_comm ..⟩
  · have n0 : n≠0 := by omega
    have someSeven : ∃ q∈n.primeFactors, q%8=7 := by
      by_contra! missing
      have ones (q : ℕ) (hq : q∈n.primeFactorsList) : q%8=1 := by
        have mem : q∈n.primeFactors := by simpa using hq
        have pair := Nat.mem_primeFactors.mp mem
        exact ((factor_constraints cls pair.1 pair.2.1).2).resolve_right (missing q mem)
      have small := product_one ones
      rw [Nat.prod_primeFactorsList n0] at small
      omega
    obtain ⟨q,hq,seven⟩ := someSeven
    obtain ⟨r,hr,diff⟩ := Finset.exists_mem_ne (s:=n.primeFactors) (by exact many) q
    have pq := Nat.prime_of_mem_primeFactors hq
    have pr := Nat.prime_of_mem_primeFactors hr
    have dq := Nat.dvd_of_mem_primeFactors hq
    have dr := Nat.dvd_of_mem_primeFactors hr
    have cop := (Nat.coprime_primes pq pr).mpr (Ne.symm diff)
    have pair := cop.mul_dvd_of_dvd_of_dvd dq dr
    exact Or.inr ⟨q,r,pq,pr,diff.symm,seven,(factor_constraints cls pr dr).2,
      by change y*(q*r) ∣ n*y; rw [Nat.mul_comm n y]; exact Nat.mul_dvd_mul_left y pair⟩

theorem small_successors {L B : ℕ} (f : ℕ → ℕ) (desc : ∀ i<L, f (i+1)<f i) :
    ((range L).filter (fun i => f (i+1)≤B)).card ≤ B+1 := by
  classical
  have steps (i k : ℕ) (hl : i+k≤L) : f (i+k)+k ≤ f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have now := desc (i+k) (by omega)
      change f (i+k+1)+(k+1) ≤ f i
      omega
  rw [←card_range (B+1)]
  apply card_le_card_of_injOn (fun i => f (i+1))
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  · intro i hi j hj eq
    change f (i+1)=f (j+1) at eq
    have il := mem_range.mp (mem_filter.mp hi).1
    have jl := mem_range.mp (mem_filter.mp hj).1
    rcases lt_trichotomy i j with lt|same|gt
    · have h := steps (i+1) (j-i) (by omega)
      rw [show i+1+(j-i)=j+1 by omega] at h
      omega
    · exact same
    · have h := steps (j+1) (i-j) (by omega)
      rw [show j+1+(i-j)=i+1 by omega] at h
      omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro single several c odd powerful
  obtain ⟨C,A,C3,hA⟩ := single c odd powerful
  obtain ⟨D,B,D3,hB⟩ := several c odd powerful
  let cutoff := max C D
  refine ⟨cutoff,cutoff+1+(A+B),C3.trans (le_max_left ..),?_⟩
  intro a S b u a5 four sub prime balance L f member step res e
  let gap (i : ℕ) := 1+f i-f (i+1)
  let rough (t i : ℕ) := ∀ q : ℕ, q.Prime → q∣gap i → t<q
  let primeGap (i : ℕ) := 32768∣1+f i ∧ rough C i ∧
    ∃ q : ℕ, q.Prime ∧ q%40=7 ∧ q≠f (i+1) ∧ gap i=f (i+1)*q
  let compositeGap (i : ℕ) := 32768∣1+f i ∧ rough D i ∧
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q%8=7 ∧ (r%8=1 ∨ r%8=7) ∧ f (i+1)*(q*r)∣gap i
  have edge (i : ℕ) (hi : i<L) : 1+f i=2^(e i)*f (i+1) := by
    rw [←(step i hi).2]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have desc (i : ℕ) (hi : i<L) : f (i+1)<f i := by
    have cls := (res i hi).2.2
    change e i%4=3 at cls
    have scale : 2≤(2:ℕ)^(e i) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤e i)
    have big := Nat.mul_le_mul_right (f (i+1)) scale
    have positive := (prime _ (member (i+1) (by omega))).1.two_le
    have now := edge i hi
    omega
  have covered : (range L).filter (fun i => 32768∣1+f i ∧ cutoff<(e i).minFac) ⊆
      (range L).filter (fun i => f (i+1)≤cutoff) ∪
      ((range L).filter primeGap ∪ (range L).filter compositeGap) := by
    intro i hi
    obtain ⟨mem,high,roughE⟩ := mem_filter.mp hi
    have il := mem_range.mp mem
    by_cases small : f (i+1)≤cutoff
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,small⟩)
    apply mem_union_right
    have identity : gap i=(2^(e i)-1)*f (i+1) := gap_identity (edge i il)
    have cls : e i%4=3 := (res i il).2.2
    have clean (q : ℕ) (qp : q.Prime) (qd : q∣gap i) : cutoff<q := by
      rw [identity] at qd
      rcases qp.dvd_mul.mp qd with factor|successor
      · have bound := (factor_constraints cls qp factor).1
        omega
      · have eq := (Nat.prime_dvd_prime_iff_eq qp (prime _ (member (i+1) (by omega))).1).mp successor
        omega
    rcases cofactor_shapes cls (res i il).2.1 with one|many
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem,high,fun q pr dv => lt_of_le_of_lt (le_max_left C D) (clean q pr dv),identity.symm ▸ one⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem,high,fun q pr dv => lt_of_le_of_lt (le_max_right C D) (clean q pr dv),identity.symm ▸ many⟩
  have aBound := hA a S a5 four sub prime balance L f member step res
  have bBound := hB a S a5 four sub prime balance L f member step res
  exact (card_le_card covered).trans ((card_union_le ..).trans (Nat.add_le_add
    (small_successors f desc) ((card_union_le ..).trans (Nat.add_le_add aBound bBound))))

theorem cutoff_back {B e g y : ℕ} (cls : e%4=3) (eq : g=(2^e-1)*y)
    (rough : ∀ q : ℕ, q.Prime → q∣g → 2^B<q) : B<e.minFac := by
  by_contra! small
  let r := e.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have large : 4≤(2:ℕ)^r := Nat.pow_le_pow_right (by decide : 0<2) rp.two_le
  let q := (2^r-1).minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  have qsmall : q≤2^r-1 := Nat.minFac_le (by omega)
  have divisor : q∣2^e-1 := (Nat.minFac_dvd (2^r-1)).trans
    (Nat.pow_sub_one_dvd_pow_sub_one (x:=2) (Nat.minFac_dvd e))
  have hit : q∣g := eq ▸ dvd_mul_of_dvd_left divisor _
  have ub := Nat.pow_le_pow_right (by decide : 0<2) (show r≤B from small)
  have cap : q≤2^B := qsmall.trans ((Nat.sub_le _ _).trans ub)
  exact (rough q qp hit).not_ge cap

theorem estimates_of_target (target : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1.H1) : H1 ∧ H2 := by
  classical
  constructor <;> intro c odd powerful <;> obtain ⟨B,K,lb,orig⟩ := target c odd powerful <;>
    refine ⟨2^B,K,by have := Nat.pow_le_pow_right (by decide : 0<2) lb; omega,?_⟩ <;>
    intro a S b u a5 four sub prime balance L f member step res gap
  all_goals
    have bound := orig a S a5 four sub prime balance L f member step res
    apply le_trans _ bound
    apply card_le_card
    intro i hi
    obtain ⟨mem,high,rough,_⟩ := mem_filter.mp hi
    have il := mem_range.mp mem
    have edge : 1+f i=2^((1+f i).factorization 2)*f (i+1) := by
      rw [←(step i il).2]
      exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    exact mem_filter.mpr ⟨mem,high,cutoff_back (res i il).2.2 (gap_identity edge) rough⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1
