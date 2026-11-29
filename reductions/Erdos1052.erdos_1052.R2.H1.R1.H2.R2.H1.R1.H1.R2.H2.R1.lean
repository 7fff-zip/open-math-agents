import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2
import Mathlib

/-! A repeated prime occurring just once in the product of the simple
shifts has a second source among the remaining prime powers. Separate
such sources by their valuation and compare the incoming and outgoing
prime powers across the resulting subsets of the unitary prime factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1 (simple_supplier_ge_two_mul)

/-- The valuation of a product can be summed only over rows that supply
the specified prime. -/
private theorem factor_rows {S : Finset ℕ} (f : ℕ → ℕ) (nonzero : ∀ r∈S,f r≠0) (q : ℕ) :
    (∏ r∈S,f r).factorization q=∑ r∈S.filter (fun r => q∣f r),(f r).factorization q := by
  rw [Nat.factorization_prod_apply nonzero]
  symm
  apply sum_subset (filter_subset ..)
  intro r rs absent
  exact Nat.factorization_eq_zero_of_not_dvd (fun divides => absent (mem_filter.mpr ⟨rs,divides⟩))

/-- A valuation of one in the simple-shift product identifies a unique
supplying prime, where the occurrence is also simple. -/
theorem one_simple_occurrence {S : Finset ℕ} {q : ℕ} (qp : q.Prime) :
    (∏ p∈S,(p+1)).factorization q=1 ↔
    (S.filter (fun p => q∣p+1)).card=1 ∧ ∃p∈S,q∣p+1 ∧ ¬q^2∣p+1 := by
  classical
  let J := S.filter (fun p => q∣p+1)
  have m := factor_rows (S:=S) (fun p => p+1) (fun _ _ => Nat.succ_ne_zero _) q
  change (∏ p∈S,(p+1)).factorization q=∑ p∈J,(p+1).factorization q at m
  rw [m]
  have cost : J.card≤∑ p∈J,(p+1).factorization q := by
    calc J.card=∑ _p∈J,1 := by simp
         _ ≤ _ := sum_le_sum fun p hp =>
           (qp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp (mem_filter.mp hp).2
  constructor
  · intro eq
    have non : J.Nonempty := by
      by_contra no
      have empty : J=∅ := not_nonempty_iff_eq_empty.mp no
      simp [empty] at eq
    have size : J.card=1 := by have := card_pos.mpr non; omega
    obtain ⟨p,one⟩ := card_eq_one.mp size
    have jp : p∈J := by simp [one]
    obtain ⟨ps,pd⟩ := mem_filter.mp jp
    have val : (p+1).factorization q=1 := by simpa only [one,sum_singleton] using eq
    exact ⟨size,p,ps,pd,fun square => by
      have ge : 2≤(p+1).factorization q := (qp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp square
      rw [val] at ge
      exact (by decide : ¬(2:ℕ)≤1) ge⟩
  · rintro ⟨size,p,ps,d,ns⟩
    obtain ⟨r,one⟩ := card_eq_one.mp (show J.card=1 from size)
    have jp : p∈J := mem_filter.mpr ⟨ps,d⟩
    have same : p=r := mem_singleton.mp (one ▸ jp)
    have pos : 1≤(p+1).factorization q := (qp.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp d
    have low : ¬2≤(p+1).factorization q :=
      fun le => ns ((qp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr le)
    have val : (p+1).factorization q=1 := by omega
    simpa only [one,sum_singleton,←same] using val

private theorem simple_no_square {S : Finset ℕ} {q p : ℕ} (qp : q.Prime)
    (one : (∏s∈S,(s+1)).factorization q=1) (ps : p∈S) : ¬q^2∣p+1 := by
  intro sq
  have up := sq.trans (dvd_prod_of_mem (fun s : ℕ => s+1) ps)
  have high := (qp.pow_dvd_iff_le_factorization
    (prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _))).mp up
  rw [one] at high
  omega

/-- All remaining copies are in the binary and repeated prime-power
rows. This identity is valid for every odd prime q. -/
theorem external_valuation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let F := n.primeFactors
    let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
    let T := F\S
    let w := fun r : ℕ => 1+r^n.factorization r
    let U := ∏ p∈S,(p+1)
    let D := fun q : ℕ => T.filter (fun r => q∣w r)
    ∀ q : ℕ, q.Prime → q≠2 → n.factorization q=U.factorization q+∑r∈D q,(w r).factorization q := by
  classical
  intro F S T w U D q qp q2
  have sub : S⊆F := filter_subset ..
  have total : (∏r∈F,w r)=2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have simple : (∏p∈S,w p)=U := by
    apply prod_congr rfl
    intro p ps
    have e := (mem_filter.mp ps).2.2
    simp only [w,e,pow_one,Nat.add_comm 1]
  have part : U*(∏r∈T,w r)=2*n := by
    rw [←simple,Nat.mul_comm,prod_sdiff sub]
    exact total
  have w0 (r : ℕ) : w r≠0 := by dsimp [w]; positivity
  have u0 : U≠0 := prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
  have t0 : (∏r∈T,w r)≠0 := prod_ne_zero_iff.mpr (fun r _ => w0 r)
  have v := congrArg (fun m : ℕ => m.factorization q) part
  rw [Nat.factorization_mul u0 t0,Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_apply,
    if_neg (Ne.symm q2),zero_add,factor_rows w (fun r _ => w0 r) q] at v
  exact v.symm

/-- The original prime set can be reconstructed without preselecting the
repeated primes of n. The unitary equation detects repetition from one
simple occurrence and a nonempty set of outside donors. -/
theorem reconstruct_marks {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let F := n.primeFactors
    let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := F.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let T := F\S
    let w := fun r : ℕ => 1+r^n.factorization r
    let U := ∏ p∈S,(p+1)
    let A := U.primeFactors.filter (fun q => 7≤q ∧ U.factorization q=1)
    let D := fun q : ℕ => T.filter (fun r => q∣w r)
    (R.filter (fun q => 7≤q ∧ 2≤n.factorization q ∧ (S.filter (fun p => q∣p+1)).card=1 ∧
      ∃ p∈S,2*q≤p+1 ∧ q∣p+1 ∧ ¬q^2∣p+1)) = A.filter (fun q => (D q).Nonempty) := by
  classical
  intro F S R T w U A D
  have u0 : U≠0 := prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
  have balance := external_valuation hn
  ext q
  constructor
  · intro mem
    obtain ⟨qr,lo,rep,one,p,ps,_,qd,ns⟩ := mem_filter.mp mem
    have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp qr).1
    have q2 : q≠2 := by omega
    have val : U.factorization q=1 := (one_simple_occurrence qp).mpr ⟨one,p,ps,qd,ns⟩
    have qu := Nat.mem_primeFactors.mpr ⟨qp,(qp.dvd_iff_one_le_factorization u0).mpr val.ge,u0⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨qu,lo,val⟩,?_⟩
    by_contra no
    have empty : D q=∅ := not_nonempty_iff_eq_empty.mp no
    have eq : n.factorization q=U.factorization q+∑r∈D q,(w r).factorization q := balance q qp q2
    simp only [empty,sum_empty,add_zero,val] at eq
    omega
  · intro mem
    obtain ⟨qa,r,rd⟩ := mem_filter.mp mem
    obtain ⟨qu,lo,val⟩ := mem_filter.mp qa
    have qp := Nat.prime_of_mem_primeFactors qu
    have q2 : q≠2 := by omega
    have eq : n.factorization q=U.factorization q+∑r∈D q,(w r).factorization q := balance q qp q2
    have w0 : w r≠0 := by dsimp [w]; positivity
    have pos := (qp.dvd_iff_one_le_factorization w0).mp (mem_filter.mp rd).2
    have term := single_le_sum (fun s (_ : s∈D q) => Nat.zero_le ((w s).factorization q)) rd
    have rep : 2≤n.factorization q := by omega
    have qf := Nat.mem_primeFactors.mpr ⟨qp,(qp.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega),hn.2.ne'⟩
    have qr : q∈R := mem_filter.mpr ⟨qf,q2,by omega⟩
    obtain ⟨one,p,ps,pd,simple⟩ := (one_simple_occurrence qp).mp val
    exact mem_filter.mpr ⟨qr,lo,rep,one,p,ps,simple_supplier_ge_two_mul qr ps pd,pd,simple⟩

/-- An active supplier contributes its Fermat valuation plus the valuation of its exponent. -/
theorem donor_lte {q b k : ℕ} (qp : q.Prime) (qbig : 2<q) (bb : 1<b) (kp : 0<k)
    (active : q∣1+b^k) :
    (1+b^k).factorization q = (b^(q-1)-1).factorization q + k.factorization q ∧
    1≤(b^(q-1)-1).factorization q := by
  let : Fact q.Prime := ⟨qp⟩
  have odd := qp.odd_of_ne_two (by omega)
  have noBase : ¬q∣b := by
    intro d
    exact qp.not_dvd_one ((Nat.dvd_add_left (d.trans (dvd_pow_self b kp.ne'))).mp active)
  have fer : q∣b^(q-1)-1 := by
    have eqm := Nat.ModEq.pow_totient (qp.coprime_iff_not_dvd.mpr noBase).symm
    rw [Nat.totient_prime qp] at eqm
    exact eqm.symm.dvd'
  have qpos : 0<q-1 := by omega
  have baseLo := Nat.one_lt_pow (a:=b) (n:=q-1) qpos.ne' bb
  have xLo := Nat.one_lt_pow (a:=b) (n:=k) kp.ne' bb
  have no2 := Nat.not_dvd_of_pos_of_lt (by decide : 0<2) qbig
  have qprev : ¬q∣q-1 := Nat.not_dvd_of_pos_of_lt qpos (by omega)
  have noPrev : ¬q∣b^k-1 := by
    intro d
    have both : q∣(b^k-1)+2 := by rwa [show b^k-1+2=1+b^k by omega]
    exact no2 ((Nat.dvd_add_right d).mp both)
  have difference : (b^k)^2-1 = (b^k-1)*(1+b^k) := by
    simpa only [one_pow, Nat.add_comm 1] using
      (Nat.pow_two_sub_pow_two (b^k) 1).trans (Nat.mul_comm _ _)
  have dSquare : q∣(b^k)^2-1 := difference ▸ dvd_mul_of_dvd_right active _
  have left := padicValNat.pow_sub_pow (x:=b^(q-1)) (y:=1) odd baseLo fer
    (fun d => noBase (qp.dvd_of_dvd_pow d)) (show 2*k≠0 by positivity)
  have right := padicValNat.pow_sub_pow (x:=(b^k)^2) (y:=1) odd
    (Nat.one_lt_pow (by decide : (2:ℕ)≠0) xLo) dSquare
    (fun d => noBase (qp.dvd_of_dvd_pow (qp.dvd_of_dvd_pow d))) qpos.ne'
  simp only [one_pow] at left right
  have same : (b^(q-1))^(2*k) = ((b^k)^2)^(q-1) := by
    rw [←pow_mul,←pow_mul,←pow_mul]
    congr 1
    ring
  rw [same,right,padicValNat.eq_zero_of_not_dvd qprev,add_zero, difference,
    padicValNat.mul (by omega) (by positivity),padicValNat.eq_zero_of_not_dvd noPrev,
    zero_add,padicValNat.mul (by decide) kp.ne',padicValNat.eq_zero_of_not_dvd no2,
    zero_add] at left
  exact ⟨by simpa only [Nat.factorization_def _ qp] using left,
    (qp.dvd_iff_one_le_factorization (by omega)).mp fer⟩

/-- The donor count is the whole external valuation precisely when every Fermat
valuation is one and none of the contributing exponents is divisible by the target. -/
theorem donor_budget {q e : ℕ} (U : Finset ℕ) (k : ℕ → ℕ)
    (qp : q.Prime) (qbig : 2<q) (valid : ∀ b∈U, 1<b ∧ 0<k b ∧ q∣1+b^(k b))
    (budget : e=1+∑ b∈U,(1+b^(k b)).factorization q) :
    e = 1+U.card+∑ b∈U,((b^(q-1)-1).factorization q-1+(k b).factorization q) ∧
    (e=1+U.card ↔ ∀ b∈U, ¬q∣k b ∧ ¬q^2∣b^(q-1)-1) ∧
    (e=2 → ∃ b, U={b} ∧ ¬q∣k b ∧ ¬q^2∣b^(q-1)-1) := by
  let w := fun b:ℕ => (b^(q-1)-1).factorization q-1+(k b).factorization q
  have val (b : ℕ) (hb : b∈U) := donor_lte qp qbig (valid b hb).1
    (valid b hb).2.1 (valid b hb).2.2
  have total : e=1+U.card+∑ b∈U,w b := by
    calc
      e = 1+∑ b∈U,(1+b^(k b)).factorization q := budget
      _ = 1+∑ b∈U,(1+w b) := by
        congr 1
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨eq,lb⟩ := val b hb
        dsimp [w]
        omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp [Nat.add_assoc]
  have zero (b : ℕ) (hb : b∈U) : w b=0 ↔ ¬q∣k b ∧ ¬q^2∣b^(q-1)-1 := by
    have pos := Nat.one_lt_pow (a:=b) (n:=q-1) (by omega) (valid b hb).1
    rw [qp.dvd_iff_one_le_factorization (valid b hb).2.1.ne',
      qp.pow_dvd_iff_le_factorization (by omega : b^(q-1)-1≠0)]
    dsimp [w]
    omega
  have normal : e=1+U.card ↔ ∀ b∈U, ¬q∣k b ∧ ¬q^2∣b^(q-1)-1 := by
    constructor
    · intro eq b hb
      have low : w b≤∑ x∈U,w x := Finset.single_le_sum (fun x _ => Nat.zero_le (w x)) hb
      exact (zero b hb).mp (by omega)
    · intro all
      have van : ∑ b∈U,w b=0 := Finset.sum_eq_zero (fun b hb => (zero b hb).mpr (all b hb))
      omega
  refine ⟨total,normal,?_⟩
  intro two
  have non : U.Nonempty := by
    by_contra! empty
    simp [empty] at budget
    omega
  have up := Finset.card_pos.mpr non
  have one : U.card=1 := by omega
  obtain ⟨b,each⟩ := Finset.card_eq_one.mp one
  exact ⟨b,each,normal.mp (by omega) b (by simp [each])⟩

/-- The cofactor of a return to a base congruent to minus one is itself
congruent to minus one, so it costs at least q−1. -/
theorem return_cofactor_floor {q p m : ℕ} (edge : q∣p+1) (back : p∣q*m+1) :
    p*(q-1) ≤ q*m+1 := by
  obtain ⟨c,hc⟩ := back
  have eq : (p+1)*c = q*m+(c+1) := by rw [Nat.add_mul,one_mul,←hc]; omega
  have d := dvd_mul_of_dvd_left edge c
  rw [eq] at d
  have cmin := Nat.le_of_dvd (Nat.succ_pos c) ((Nat.dvd_add_right (dvd_mul_right q m)).mp d)
  rw [hc]
  exact Nat.mul_le_mul_left p (by omega)

/-- Neither the quadratic nor the cubic shift returns to its simple supplier. -/
theorem no_quadratic_cubic_return {q p : ℕ} (hq : 4≤q) (pp : p.Prime)
    (edge : q∣p+1) (size : 2*q≤p+1) : (¬p∣q^2+1) ∧ (¬p∣q^3+1) := by
  have gap : q*q+1<p*(q-1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show 4+a-1=3+a by omega]
    have low : 7+2*a≤p := by omega
    nlinarith only [Nat.mul_le_mul_right (3+a) low, Nat.zero_le (a^2), Nat.zero_le a]
  refine ⟨fun bad => (not_lt_of_ge (return_cofactor_floor edge (by simpa [pow_two] using bad))) gap,?_⟩
  intro bad
  have factor : q^3+1 = (q+1)*(q*(q-1)+1) := by
    generalize v : q-1=s
    have h : q=s+1 := by omega
    rw [h]
    ring
  rw [factor] at bad
  rcases pp.dvd_mul.mp bad with small | large
  · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<q+1) (by omega : q+1<p)) small
  · have le := Nat.add_le_add_right (Nat.mul_le_mul_left q (Nat.sub_le q 1)) 1
    exact (not_lt_of_ge ((return_cofactor_floor edge large).trans le)) gap

/-- The multiplicity lost by deleting the unique simple row is recovered
from the number of outside donors and their Fermat and exponent valuations.
A quadratic or cubic target cannot supply its own simple supplier. -/
theorem marked_profiles {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
  let F := n.primeFactors
  let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := F\S
  let w := fun r : ℕ => 1+r^n.factorization r
  let U := ∏p∈S,(p+1)
  let A := U.primeFactors.filter (fun q => 7≤q ∧ U.factorization q=1)
  let D := fun q : ℕ => T.filter (fun r => q∣w r)
  let M := A.filter (fun q => (D q).Nonempty)
    ∀ q∈M,
      let d := D q
      let ex := n.factorization q
      let excess := ∑ r∈d,((r^(q-1)-1).factorization q-1+(n.factorization r).factorization q)
      ex=1+d.card+excess ∧
      (ex=1+d.card ↔ ∀r∈d,¬q∣n.factorization r ∧ ¬q^2∣r^(q-1)-1) ∧
      (ex=2 → ∃r,d={r} ∧ ¬q∣n.factorization r ∧ ¬q^2∣r^(q-1)-1) ∧
      (∀p∈S,q∣p+1 → (ex=2 ∨ ex=3) → ¬p∣q^ex+1) := by
  classical
  intro F S T w U A D M q qm d ex excess
  obtain ⟨qa,_⟩ := mem_filter.mp qm
  obtain ⟨qu,lo,one⟩ := mem_filter.mp qa
  have qp := Nat.prime_of_mem_primeFactors qu
  have eq : ex=U.factorization q+∑ r∈d,(1+r^n.factorization r).factorization q :=
    external_valuation hn q qp (by omega)
  rw [one] at eq
  have vr (r : ℕ) (rd : r∈d) : 1<r ∧ 0<n.factorization r ∧ q∣1+r^n.factorization r := by
    have rf : r∈F := (mem_sdiff.mp (mem_filter.mp rd).1).1
    have rp := Nat.prime_of_mem_primeFactors rf
    exact ⟨rp.one_lt,rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rf),
      (mem_filter.mp rd).2⟩
  obtain ⟨count,iffNormal,two⟩ := donor_budget d (fun r => n.factorization r) qp (by omega) vr eq
  refine ⟨count,iffNormal,two,?_⟩
  intro p ps div low
  have original := reconstruct_marks hn
  change _=M at original
  have mark := mem_filter.mp (original.symm ▸ qm)
  have size := simple_supplier_ge_two_mul mark.1 ps div
  have pprime := Nat.prime_of_mem_primeFactors (mem_filter.mp ps).1
  obtain ⟨no2,no3⟩ := no_quadratic_cubic_return (by omega) pprime div size
  rcases low with low|low
  · simpa only [low] using no2
  · simpa only [low] using no3

/-- Adjoining the simple suppliers to a family of marked primes adds
at most one prime per member of the family. -/
theorem supplier_card {Q S : Finset ℕ}
    (once : ∀q∈Q,(S.filter (fun p => q∣p+1)).card=1) :
    let P := S.filter (fun p => ∃q∈Q,q∣p+1)
    P.card≤Q.card := by
  classical
  intro P
  have covered : P⊆Q.biUnion (fun q => S.filter (fun p => q∣p+1)) := by
    intro p hp
    obtain ⟨ps,q,qq,d⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨q,qq,mem_filter.mpr ⟨ps,d⟩⟩
  calc P.card≤(Q.biUnion (fun q => S.filter (fun p => q∣p+1))).card := card_le_card covered
       _ ≤ ∑q∈Q,(S.filter (fun p => q∣p+1)).card := card_biUnion_le
       _ = ∑_q∈Q,1 := sum_congr rfl once
       _ = Q.card := by simp

open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod
  prod_primeFactors_pow_self small_two_exponent)

/-- After reserving one factor of two from each row in an odd cut, the
remaining outgoing mass determines the incoming mass within a factor of two. -/
theorem singleval_cut {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {C : Finset ℕ} (sub : C ⊆ n.primeFactors) (odd : 2 ∉ C) :
    let F := n.primeFactors
    let w := fun r : ℕ => 1 + r ^ n.factorization r
    let G := ∏ r ∈ F \ C, ∏ s ∈ C, s ^ (w r).factorization s
    let O := ∏ r ∈ C, ∏ s ∈ (F \ C).erase 2, s ^ (w r).factorization s
    let E := 2 ^ (∑ r ∈ C, ((w r).factorization 2 - 1))
    2 ^ C.card * (E * O) < 2 * G ∧ G ≤ 2 ^ C.card * (E * O) := by
  classical
  intro F w G O E
  let b := fun r : ℕ => r ^ n.factorization r
  let m := fun r s : ℕ => s ^ (w r).factorization s
  let N := F \ C
  let P := ∏ r ∈ C, b r
  let W := ∏ r ∈ C, w r
  let I := ∏ r ∈ C, ∏ s ∈ C, m r s
  let D := 2 ^ C.card * (E * O)
  change D < 2 * G ∧ G ≤ D
  obtain ⟨np, eqn⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod np.ne'] at eqn
  have wb (r : ℕ) : w r = 1 + b r := rfl
  have wpos (r : ℕ) : 0 < w r := by rw [wb]; omega
  have bpos (r : ℕ) (hr : r ∈ F) : 0 < b r := pow_pos (Nat.prime_of_mem_primeFactors hr).pos _
  have allw : (∏ r ∈ F, w r) = 2*n := eqn
  have allb : (∏ r ∈ F, b r) = n := prod_primeFactors_pow_self np.ne'
  have twoF : 2 ∈ F := by
    by_contra h
    have z : n.factorization 2 = 0 := by
      change 2 ∉ n.primeFactors at h
      simpa only [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] using h
    apply h
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two,?_,np.ne'⟩
    rcases small_two_exponent hn (by omega) with hn6 | hn60 | hn90 <;> omega
  have twoN : 2 ∈ N := mem_sdiff.mpr ⟨twoF,odd⟩
  have mpos (r s : ℕ) (hs : s ∈ F) : 0 < m r s :=
    pow_pos (Nat.prime_of_mem_primeFactors hs).pos _
  have gp : 0 < G := prod_pos fun r _ => prod_pos fun s hs => mpos r s (sub hs)
  have pp : 0 < P := prod_pos fun r hr => bpos r (sub hr)
  have ledger (s : ℕ) (sc : s ∈ C) : (∑ r ∈ F, (w r).factorization s) = n.factorization s := by
    have sn : s ≠ 2 := fun h => odd (h ▸ sc)
    have val := congrArg (fun z : ℕ => z.factorization s) allw
    simpa only [Nat.factorization_prod_apply (fun r _ => (wpos r).ne'),
      Nat.factorization_mul (by decide : (2:ℕ)≠0) np.ne',Finsupp.add_apply,
      Nat.prime_two.factorization,Finsupp.single_apply,if_neg (Ne.symm sn),zero_add] using val
  have internal : G*I=P := by
    calc G*I = ∏ r ∈ F, ∏ s ∈ C, m r s := prod_sdiff (f:=fun r => ∏ s ∈ C, m r s) sub
         _ = ∏ s ∈ C, ∏ r ∈ F, m r s := prod_comm
         _ = P := by
           refine prod_congr rfl fun s sc => ?_
           change (∏ r ∈ F, s ^ (w r).factorization s) = s ^ n.factorization s
           rw [prod_pow_eq_pow_sum,ledger s sc]
  have row (r : ℕ) (rc : r ∈ C) : w r =
      (∏ s ∈ C, m r s) * (2 * 2 ^ ((w r).factorization 2 - 1)) *
      (∏ s ∈ N.erase 2, m r s) := by
    have rowd : w r ∣ 2*n := allw ▸ dvd_prod_of_mem w (sub rc)
    have within : (w r).primeFactors ⊆ F := by
      intro s hs
      have sp := Nat.prime_of_mem_primeFactors hs
      rcases sp.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hs).trans rowd) with hd|hd
      · exact (Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp hd ▸ twoF
      · exact Nat.mem_primeFactors.mpr ⟨sp,hd,np.ne'⟩
    have fullrow : (∏ s ∈ F, m r s) = w r := by
      calc (∏ s ∈ F, m r s) = ∏ s ∈ (w r).primeFactors, m r s := (prod_subset within (by
             intro s _ hs
             have vs : (w r).factorization s = 0 := by
               simpa only [← Nat.support_factorization,Finsupp.mem_support_iff,not_not] using hs
             simp [m,vs])).symm
           _ = w r := prod_primeFactors_pow_self (wpos r).ne'
    have ro := (Nat.prime_of_mem_primeFactors (sub rc)).odd_of_ne_two
      (fun eq => odd (eq ▸ rc))
    have dvd2 : 2 ∣ w r := by
      have evenr := ro.pow (n:=n.factorization r)
      rw [wb]; change 2 ∣ 1 + r ^ n.factorization r
      exact (show Even (1 + r ^ n.factorization r) from (by simpa [add_comm] using evenr.add_one)).two_dvd
    have vpos := Nat.prime_two.factorization_pos_of_dvd (wpos r).ne' dvd2
    have vstep : m r 2 = 2 * 2 ^ ((w r).factorization 2 - 1) := by
      change 2 ^ (w r).factorization 2 = _
      nth_rw 1 [show (w r).factorization 2 = ((w r).factorization 2 - 1) + 1 by omega]
      rw [pow_succ,Nat.mul_comm]
    calc w r = (∏ s ∈ N, m r s)*(∏ s ∈ C, m r s) := fullrow.symm.trans (prod_sdiff sub).symm
         _ = _ := by rw [← mul_prod_erase N (m r) twoN,vstep]; ring
  have output : W = I*D := by
    calc W = ∏ r ∈ C, ((∏ s ∈ C, m r s)*(2*2^((w r).factorization 2-1))*(∏ s ∈ N.erase 2, m r s)) :=
            prod_congr rfl row
         _ = I*D := by
           rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum]
           dsimp only [I,D,E,O,m,N]
           ring
  have cross : D*P=G*W := by rw [←internal,output]; ring
  have p_w : P ≤ W := prod_le_prod' fun r _ => by rw [wb]; omega
  have w_2p : W < 2*P := by
    have remainder : (∏ r ∈ N,b r) < ∏ r ∈ N,w r := prod_lt_prod_of_nonempty
      (fun r hr => bpos r (mem_sdiff.mp hr).1) (fun r _ => by rw [wb]; omega) ⟨2,twoN⟩
    have complete : (∏ r ∈ N,w r)*W = 2*((∏ r ∈ N,b r)*P) := by
      rw [show (∏ r ∈ N,w r)*W = ∏ r ∈ F,w r from prod_sdiff sub,
        show (∏ r ∈ N,b r)*P = ∏ r ∈ F,b r from prod_sdiff sub,allw,allb]
    have restpos : 0 < ∏ r ∈ N,b r := prod_pos fun r hr => bpos r (mem_sdiff.mp hr).1
    apply (Nat.mul_lt_mul_left restpos).mp
    calc (∏ r ∈ N,b r)*W < (∏ r ∈ N,w r)*W := Nat.mul_lt_mul_of_pos_right remainder (pp.trans_le p_w)
         _ = (∏ r ∈ N,b r)*(2*P) := by rw [complete]; ring
  constructor
  · apply (Nat.mul_lt_mul_right pp).mp
    rw [cross,Nat.mul_assoc,Nat.mul_comm G P,←Nat.mul_assoc,Nat.mul_comm 2 P]
    nlinarith only [Nat.mul_lt_mul_of_pos_left w_2p gp]
  · apply Nat.le_of_mul_le_mul_right _ pp
    rw [cross]
    exact Nat.mul_le_mul_left G p_w

private theorem single_base_valuation {q p : ℕ} (hq : q.Prime)
    (hit : q ∣ p+1) (one : ¬q^2 ∣ p+1) : (p+1).factorization q = 1 := by
  have a := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p) (k := 1)).mp (by simpa using hit)
  have b : ¬2 ≤ (p+1).factorization q := mt (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr one
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge b)) a

private theorem single_base_coprime {q p : ℕ} (hq : q.Prime) (hit : q ∣ p+1) : ¬q ∣ p := by
  intro hp
  exact hq.not_dvd_one (by simpa using Nat.dvd_sub hit hp)

private theorem single_odd_power_valuation {q p j : ℕ} (hq : q.Prime) (h3 : 2<q)
    (hit : q ∣ p+1) (one : ¬q^2 ∣ p+1) (odd : Odd j) :
    (p^j+1).factorization q = 1+j.factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  have law := padicValNat.pow_add_pow (hq.odd_of_ne_two (by omega)) hit (single_base_coprime hq hit) odd
  simp only [one_pow, ← Nat.factorization_def _ hq] at law
  rw [law, single_base_valuation hq hit one]

private theorem single_even_period {q p k t : ℕ} (hq : q.Prime) (h3 : 2<q) (hp : 1<p)
    (hit : q ∣ p+1) (one : ¬q^2 ∣ p+1) :
    p^(2*t) ≡ 1 [MOD q^(k+1)] ↔ q^k ∣ t := by
  rcases t with _ | t
  · simp [Nat.ModEq]
  let : Fact q.Prime := ⟨hq⟩
  have nod : ¬q ∣ p-1 := by
    intro h
    have two : q ∣ 2 := by simpa [show p+1-(p-1)=2 by omega] using Nat.dvd_sub hit h
    exact (not_le_of_gt h3) (Nat.le_of_dvd (by decide) two)
  have fac : p^2-1 = (p+1)*(p-1) := by simpa using Nat.pow_two_sub_pow_two p 1
  have scale : (p^2-1).factorization q = 1 := by
    rw [fac, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      single_base_valuation hq hit one, Nat.factorization_eq_zero_of_not_dvd nod, add_zero]
  have pd : q ∣ p^2-1 := by rw [fac]; exact dvd_mul_of_dvd_left hit _
  have big : 1 < p^2 := one_lt_pow₀ hp (by decide)
  have notsq : ¬q ∣ p^2 := fun h => single_base_coprime hq hit (hq.dvd_of_dvd_pow h)
  have law := padicValNat.pow_sub_pow (hq.odd_of_ne_two (by omega)) big pd notsq (Nat.succ_ne_zero t)
  simp only [one_pow, ← Nat.factorization_def _ hq, scale] at law
  have gt : 1 < (p^2)^(t+1) := one_lt_pow₀ big (Nat.succ_ne_zero t)
  rw [pow_mul, Nat.ModEq.comm, Nat.modEq_iff_dvd' gt.le, hq.pow_dvd_iff_le_factorization (by omega), law,
    hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)]
  omega

private theorem single_separate {q p k i j : ℕ} (hq : q.Prime) (h3 : 2<q) (hp : 1<p)
    (hit : q ∣ p+1) (one : ¬q^2 ∣ p+1) (hi : i < q^k) (hj : j < q^k)
    (same : p^(2*i+1) ≡ p^(2*j+1) [MOD q^(k+1)]) : i=j := by
  suffices ∀ a b, a<b → b<q^k → ¬p^(2*a+1) ≡ p^(2*b+1) [MOD q^(k+1)] by
    rcases lt_trichotomy i j with h|h|h
    · exact (this i j h hj same).elim
    · exact h
    · exact (this j i h hi same.symm).elim
  intro a b hab hb h
  have decomp : 2*b+1 = (2*a+1)+2*(b-a) := by omega
  rw [decomp, pow_add p (2*a+1) (2*(b-a))] at h
  have cop := ((hq.coprime_iff_not_dvd.mpr (single_base_coprime hq hit)).pow_left (k+1)).pow_right (2*a+1)
  have unit : 1 ≡ p^(2*(b-a)) [MOD q^(k+1)] :=
    Nat.ModEq.cancel_left_of_coprime cop (by simpa only [mul_one] using h)
  have divides := (single_even_period hq h3 hp hit one).mp unit.symm
  have := Nat.le_of_dvd (show 0<b-a by omega) divides
  omega

private theorem single_full_period {q p k m : ℕ} (hq : q.Prime) (h3 : 2<q) (hp : 1<p)
    (hit : q ∣ p+1) (one : ¬q^2 ∣ p+1) :
    p^m ≡ 1 [MOD q^(k+1)] ↔ 2*q^k ∣ m := by
  constructor
  · intro h
    by_cases he : Even m
    · obtain ⟨t,ht⟩ := he
      have ht' : m=2*t := by omega
      rw [ht'] at h ⊢
      exact Nat.mul_dvd_mul_left 2 ((single_even_period hq h3 hp hit one).mp h)
    · have odd : Odd m := Nat.not_even_iff_odd.mp he
      have divides : q ∣ p^m+1 := dvd_trans hit (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow p 1)
      have two : q ∣ 2 := ((h.add_right 1).dvd_iff (dvd_pow_self q (Nat.succ_ne_zero k))).mp divides
      exact (not_le_of_gt h3 (Nat.le_of_dvd (by decide) two)).elim
  · rintro ⟨u,hu⟩
    rw [hu, mul_assoc]
    exact (single_even_period hq h3 hp hit one).mpr (dvd_mul_right _ _)

theorem single_supplier_order {q p : ℕ} (hq : q.Prime) (h3 : 2<q) (hp : 1<p)
    (hit : q ∣ p+1) (one : ¬q^2 ∣ p+1) (k : ℕ) :
    orderOf (p : ZMod (q^(k+1))) = 2*q^k := by
  have cmp (m : ℕ) : (p : ZMod (q^(k+1)))^m = 1 ↔ 2*q^k ∣ m := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (q^(k+1))), ZMod.natCast_eq_natCast_iff]
    exact single_full_period hq h3 hp hit one
  apply (orderOf_eq_iff (by positivity)).mpr
  refine ⟨(cmp _).mpr (dvd_refl _), ?_⟩
  intro b small positive h
  exact (Nat.not_le_of_gt small) (Nat.le_of_dvd positive ((cmp b).mp h))

theorem single_supplier_index {q p : ℕ} (hq : q.Prime) (h3 : 2<q) (hp : 1<p)
    (hit : q ∣ p+1) (one : ¬q^2 ∣ p+1) (k x : ℕ) (hx : q ∣ x+1) :
    ∃! j : ℕ, Odd j ∧ j < 2*q^k ∧ x ≡ p^j [MOD q^(k+1)] := by
  let f : Fin (q^k) → Fin (q^k) := fun i =>
    ⟨((p^(2*i.val+1)+1)/q) % q^k, Nat.mod_lt _ (pow_pos hq.pos _)⟩
  have divides (i : ℕ) : q ∣ p^(2*i+1)+1 :=
    dvd_trans hit (by simpa only [one_pow] using (show Odd (2*i+1) from ⟨i,rfl⟩).nat_add_dvd_pow_add_pow p 1)
  have recover {x y : ℕ} (dx : q ∣ x+1) (dy : q ∣ y+1)
      (h : (x+1)/q ≡ (y+1)/q [MOD q^k]) : x ≡ y [MOD q^(k+1)] := by
    have h' := h.mul_left' q
    rw [Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dy, ← pow_succ' q k] at h'
    exact h'.add_right_cancel' 1
  have inj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact single_separate hq h3 hp hit one i.isLt j.isLt
      (recover (divides _) (divides _) (congrArg Fin.val h))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj
    (⟨((x+1)/q)%q^k, Nat.mod_lt _ (pow_pos hq.pos _)⟩ : Fin (q^k))
  have hxi : p^(2*i.val+1) ≡ x [MOD q^(k+1)] := recover (divides _) hx (congrArg Fin.val hi)
  refine ⟨2*i.val+1, ⟨⟨i.val,rfl⟩,by have := i.isLt; omega,hxi.symm⟩, ?_⟩
  rintro j ⟨⟨s,hs⟩,bound,cong⟩
  rw [hs] at cong bound ⊢
  have equal := single_separate hq h3 hp hit one (show s<q^k by omega) i.isLt (cong.symm.trans hxi.symm)
  rw [equal]

theorem single_supplier_digits {q p k x j : ℕ} (hq : q.Prime) (h3 : 2<q)
    (hit : q ∣ p+1) (one : ¬q^2 ∣ p+1) (odd : Odd j) (matchIndex : x ≡ p^j [MOD q^(k+1)]) :
    ∀ h, h≤k → (q^(h+1) ∣ x+1 ↔ q^h ∣ j) := by
  intro h bound
  rw [(matchIndex.add_right 1).dvd_iff (pow_dvd_pow q (Nat.succ_le_succ bound)),
    hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _), single_odd_power_valuation hq h3 hit one odd,
    hq.pow_dvd_iff_le_factorization odd.pos.ne']
  omega

theorem single_supplier_valuation {q p k x j : ℕ} (hq : q.Prime) (h3 : 2<q)
    (hit : q ∣ p+1) (one : ¬q^2 ∣ p+1) (odd : Odd j) (matchIndex : x ≡ p^j [MOD q^(k+1)])
    (below : (x+1).factorization q < k+1) : (x+1).factorization q = 1+j.factorization q := by
  have iff (i : ℕ) (hi : i ≤ k+1) : i ≤ (x+1).factorization q ↔ i ≤ 1+j.factorization q := by
    rw [← hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero x),
        (matchIndex.add_right 1).dvd_iff (pow_dvd_pow q hi),
        hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _), single_odd_power_valuation hq h3 hit one odd]
  have a := (iff ((x+1).factorization q) (by omega)).mp le_rfl
  have b := (iff ((x+1).factorization q+1) (by omega)).not.mp (by omega)
  omega

private theorem single_packet_dvd (J : Finset ℕ) (w : ℕ → ℕ) (x : ℕ)
    (primes : ∀ q ∈ J, q.Prime) :
    (∏ q ∈ J, q^(w q)) ∣ x ↔ ∀ q ∈ J, q^(w q) ∣ x := by
  have sep : Set.Pairwise (J : Set ℕ) (Nat.Coprime.onFun (fun q => q^(w q))) := by
    intro q hq r hr distinct
    exact (((Nat.coprime_primes (primes q hq) (primes r hr)).mpr distinct).pow_left _).pow_right _
  rw [← Finset.lcm_eq_prod sep, Finset.lcm_dvd_iff]

theorem packet_period (p : ℕ) (J : Finset ℕ) (e : ℕ → ℕ) (hne : J.Nonempty)
    (data : ∀ q ∈ J, q.Prime ∧ 2<q ∧ 2≤e q ∧ q∣p+1 ∧ ¬q^2∣p+1) (b : ℕ) :
    (∏ q ∈ J, q^(e q)) ∣ p^b+1 ↔ Odd b ∧ (∏ q ∈ J, q^(e q-1)) ∣ b := by
  have primes (q) (hq : q∈J) : q.Prime := (data q hq).1
  rw [single_packet_dvd J e _ primes, single_packet_dvd J (fun q => e q-1) _ primes]
  have localIff (odd : Odd b) (q) (hq : q∈J) : q^(e q) ∣ p^b+1 ↔ q^(e q-1) ∣ b := by
    obtain ⟨prime,great,twice,hit,one⟩ := data q hq
    rw [prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _), single_odd_power_valuation prime great hit one odd,
      prime.pow_dvd_iff_le_factorization odd.pos.ne']
    omega
  constructor
  · intro all
    have odd : Odd b := by
      by_contra no
      obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp no
      obtain ⟨q,hq⟩ := hne
      obtain ⟨prime,great,twice,hit,one⟩ := data q hq
      have pb : 1<p := by have := Nat.le_of_dvd (Nat.succ_pos p) hit; omega
      have modOne : p^b ≡ 1 [MOD q] := by
        rw [show b=2*t by omega]
        simpa only [zero_add,pow_one] using (single_even_period (k := 0) prime great pb hit one).mpr (one_dvd t)
      have qhit := dvd_trans (dvd_pow_self q (show e q≠0 by omega)) (all q hq)
      have two : q ∣ 2 := ((modOne.add_right 1).dvd_iff (dvd_refl _)).mp qhit
      exact (not_le_of_gt great) (Nat.le_of_dvd (by decide) two)
    exact ⟨odd, fun q hq => (localIff odd q hq).mp (all q hq)⟩
  · rintro ⟨odd,all⟩ q hq
    exact (localIff odd q hq).mpr (all q hq)

/-- A uniform exterior-flow bound bounds the size of any selected family.
A uniform mark count conversely bounds its exterior flow, even if some
simple rows supply several targets. -/
theorem family_estimates {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Q : Finset ℕ) :
  let F := n.primeFactors
  let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := F\S
  let w := fun r : ℕ => 1+r^n.factorization r
  let U := ∏p∈S,(p+1)
  let A := U.primeFactors.filter (fun q => 7≤q ∧ U.factorization q=1)
  let D := fun q : ℕ => T.filter (fun r => q∣w r)
  let M := A.filter (fun q => (D q).Nonempty)
  let P := S.filter (fun p => ∃q∈Q,q∣p+1)
  let C := Q∪P
  let G := ∏r∈F\C,∏s∈C,s^(w r).factorization s
  let O := ∏r∈C,∏s∈(F\C).erase 2,s^(w r).factorization s
  let E := 2^(∑r∈C,((w r).factorization 2-1))
  Q⊆M →
  (∀K : ℕ, G≤K*(E*O) → Q.card≤2*K) ∧ (∀K : ℕ, Q.card≤K → G≤2^(2*K)*(E*O)) := by
  classical
  intro F S T w U A D M P C G O E sub
  have once (q : ℕ) (qq : q∈Q) : (S.filter (fun p => q∣p+1)).card=1 := by
    obtain ⟨qa,_⟩ := mem_filter.mp (sub qq)
    obtain ⟨qu,_,one⟩ := mem_filter.mp qa
    exact ((one_simple_occurrence (Nat.prime_of_mem_primeFactors qu)).mp one).1
  have original := reconstruct_marks hn
  change _=M at original
  have qOdd (q : ℕ) (qq : q∈Q) : q∈F ∧ q≠2 := by
    have originalMark := (mem_filter.mp (original.symm ▸ sub qq)).1
    exact ⟨(mem_filter.mp originalMark).1,(mem_filter.mp originalMark).2.1⟩
  have oddC (r : ℕ) (rc : r∈C) : r∈F ∧ r≠2 := by
    rcases mem_union.mp rc with rq|rp
    · exact qOdd r rq
    · have rs := (mem_filter.mp rp).1
      exact ⟨(mem_filter.mp rs).1,(mem_filter.mp rs).2.1⟩
  have inside : C⊆F := by intro r hr; exact (oddC r hr).1
  obtain ⟨lower,upper⟩ := singleval_cut hn (C:=C) inside (fun h => (oddC _ h).2 rfl)
  change 2^C.card*(E*O)<2*G at lower
  change G≤2^C.card*(E*O) at upper
  have qsub : Q⊆C := subset_union_left
  have cp : C.card≤2*Q.card := by
    have small : P.card≤Q.card := supplier_card once
    have span : C.card≤Q.card+P.card := card_union_le ..
    omega
  have op : 0<O := by
    apply prod_pos
    intro r _
    apply prod_pos
    intro s hs
    have sf : s∈F := (mem_sdiff.mp (mem_of_mem_erase hs)).1
    exact pow_pos (Nat.prime_of_mem_primeFactors sf).pos _
  have ep : 0<E := pow_pos (by decide : 0<(2:ℕ)) _
  constructor
  · intro K bound
    have scaled : 2^C.card*(E*O)<(2*K)*(E*O) := calc
      2^C.card*(E*O)<2*G := lower
      _ ≤ 2*(K*(E*O)) := Nat.mul_le_mul_left 2 bound
      _ = _ := by ring
    have cost := (Nat.mul_lt_mul_right (Nat.mul_pos ep op)).mp scaled
    exact ((card_le_card qsub).trans C.card.lt_two_pow_self.le).trans cost.le
  · intro K bound
    exact upper.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)))

/-- For each individual outside row the unique simple supplier gives an
odd exponent encoding the complete contribution up to target precision. -/
theorem marked_coordinates {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
  let F := n.primeFactors
  let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := F\S
  let w := fun r : ℕ => 1+r^n.factorization r
  let U := ∏p∈S,(p+1)
  let A := U.primeFactors.filter (fun q => 7≤q ∧ U.factorization q=1)
  let D := fun q : ℕ => T.filter (fun r => q∣w r)
  let M := A.filter (fun q => (D q).Nonempty)
  ∀q∈M, ∀p∈S, q∣p+1 → ∀r∈D q,
    ∃! j : ℕ, Odd j ∧ j<2*q^(n.factorization q-1) ∧
      r^n.factorization r ≡ p^j [MOD q^n.factorization q] ∧
      (w r).factorization q=1+j.factorization q := by
  classical
  intro F S T w U A D M q qm p ps hit r rd
  obtain ⟨qa,_⟩ := mem_filter.mp qm
  obtain ⟨qu,lo,one⟩ := mem_filter.mp qa
  have qp := Nat.prime_of_mem_primeFactors qu
  have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp ps).1
  have noSquare : ¬q^2∣p+1 := simple_no_square qp one ps
  have eq : n.factorization q=U.factorization q+∑s∈D q,(w s).factorization q := external_valuation hn q qp (by omega)
  have term := single_le_sum (fun s (_ : s∈D q) => Nat.zero_le ((w s).factorization q)) rd
  have less : (w r).factorization q<n.factorization q := by omega
  have pos : 0<n.factorization q := by omega
  let k := n.factorization q-1
  have prec : k+1=n.factorization q := by dsimp [k]; omega
  have dr : q∣r^n.factorization r+1 := by simpa only [w,Nat.add_comm 1] using (mem_filter.mp rd).2
  obtain ⟨j,⟨oj,range,cong⟩,unique⟩ := single_supplier_index qp (by omega) pp.one_lt hit noSquare k _ dr
  have v : (r^n.factorization r+1).factorization q<k+1 := by
    rw [prec,Nat.add_comm _ 1]
    exact less
  have digit := single_supplier_valuation qp (by omega) hit noSquare oj cong v
  refine ⟨j,⟨oj,range,prec ▸ cong,?_⟩,?_⟩
  · simpa only [w,Nat.add_comm 1] using digit
  · rintro b ⟨bo,br,bc,_⟩
    exact unique b ⟨bo,br,prec.symm ▸ bc⟩

/-- One simple row gives a simultaneous period modulo all full repeated
prime powers assigned to it. -/
theorem marked_packet {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Q : Finset ℕ) :
  let F := n.primeFactors
  let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := F\S
  let w := fun r : ℕ => 1+r^n.factorization r
  let U := ∏p∈S,(p+1)
  let A := U.primeFactors.filter (fun q => 7≤q ∧ U.factorization q=1)
  let D := fun q : ℕ => T.filter (fun r => q∣w r)
  let M := A.filter (fun q => (D q).Nonempty)
  let P := S.filter (fun p => ∃q∈Q,q∣p+1)
  Q⊆M → ∀p∈P, let J := Q.filter (fun q => q∣p+1)
    ∀b : ℕ, (∏q∈J,q^n.factorization q)∣p^b+1 ↔ Odd b ∧ (∏q∈J,q^(n.factorization q-1))∣b := by
  classical
  intro F S T w U A D M P sub p pp J b
  obtain ⟨ps,q,qq,hit⟩ := mem_filter.mp pp
  have ne : J.Nonempty := ⟨q,mem_filter.mpr ⟨qq,hit⟩⟩
  refine packet_period p J n.factorization ne ?_ b
  intro r rj
  obtain ⟨rq,rd⟩ := mem_filter.mp rj
  have rm := sub rq
  obtain ⟨ru,lo,one⟩ := mem_filter.mp (mem_filter.mp rm).1
  have prime := Nat.prime_of_mem_primeFactors ru
  have original := reconstruct_marks hn
  change _=M at original
  have rep := (mem_filter.mp (original.symm ▸ rm)).2.2.1
  exact ⟨prime,by omega,rep,rd,simple_no_square prime one ps⟩

/-- Bound the normalized incoming mass when each target has a single ordinary donor among the binary and repeated rows. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, ∀ Q : Finset ℕ,
  let F := n.primeFactors
  let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := F\S
  let w := fun r : ℕ => 1+r^n.factorization r
  let U := ∏p∈S,(p+1)
  let A := U.primeFactors.filter (fun q => 7≤q ∧ U.factorization q=1)
  let D := fun q : ℕ => T.filter (fun r => q∣w r)
  let M := A.filter (fun q => (D q).Nonempty)
  let P := S.filter (fun p => ∃q∈Q,q∣p+1)
  let C := Q∪P
  let G := ∏r∈F\C,∏s∈C,s^(w r).factorization s
  let O := ∏r∈C,∏s∈(F\C).erase 2,s^(w r).factorization s
  let E := 2^(∑r∈C,((w r).factorization 2-1))
  Erdos1052.IsUnitaryPerfect n → 4≤S.card → Q⊆M →
  (∀q∈Q, n.factorization q=2 ∧ ∃r,D q={r} ∧ ¬q∣n.factorization r ∧ ¬q^2∣r^(q-1)-1) →
  (∀q∈Q, n.factorization q=1+(D q).card+
    ∑r∈D q,((r^(q-1)-1).factorization q-1+(n.factorization r).factorization q)) →
  (∀q∈Q, ∀p∈S,q∣p+1 → (n.factorization q=2 ∨ n.factorization q=3) →
    ¬p∣q^n.factorization q+1) →
  (∀q∈Q, ∀p∈S,q∣p+1 → ∀r∈D q, ∃!j : ℕ, Odd j ∧ j<2*q^(n.factorization q-1) ∧
    r^n.factorization r ≡ p^j [MOD q^n.factorization q] ∧ (w r).factorization q=1+j.factorization q) →
  (∀p∈P, let J := Q.filter (fun q => q∣p+1)
    ∀b : ℕ, (∏q∈J,q^n.factorization q)∣p^b+1 ↔ Odd b ∧ (∏q∈J,q^(n.factorization q-1))∣b) →
  G≤K*(E*O)

/-- Bound the normalized incoming mass when at least two binary or repeated rows supply each target. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, ∀ Q : Finset ℕ,
  let F := n.primeFactors
  let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := F\S
  let w := fun r : ℕ => 1+r^n.factorization r
  let U := ∏p∈S,(p+1)
  let A := U.primeFactors.filter (fun q => 7≤q ∧ U.factorization q=1)
  let D := fun q : ℕ => T.filter (fun r => q∣w r)
  let M := A.filter (fun q => (D q).Nonempty)
  let P := S.filter (fun p => ∃q∈Q,q∣p+1)
  let C := Q∪P
  let G := ∏r∈F\C,∏s∈C,s^(w r).factorization s
  let O := ∏r∈C,∏s∈(F\C).erase 2,s^(w r).factorization s
  let E := 2^(∑r∈C,((w r).factorization 2-1))
  Erdos1052.IsUnitaryPerfect n → 4≤S.card → Q⊆M →
  (∀q∈Q, 2≤(D q).card ∧ 3≤n.factorization q) →
  (∀q∈Q, n.factorization q=1+(D q).card+
    ∑r∈D q,((r^(q-1)-1).factorization q-1+(n.factorization r).factorization q)) →
  (∀q∈Q, ∀p∈S,q∣p+1 → (n.factorization q=2 ∨ n.factorization q=3) →
    ¬p∣q^n.factorization q+1) →
  (∀q∈Q, ∀p∈S,q∣p+1 → ∀r∈D q, ∃!j : ℕ, Odd j ∧ j<2*q^(n.factorization q-1) ∧
    r^n.factorization r ≡ p^j [MOD q^n.factorization q] ∧ (w r).factorization q=1+j.factorization q) →
  (∀p∈P, let J := Q.filter (fun q => q∣p+1)
    ∀b : ℕ, (∏q∈J,q^n.factorization q)∣p^b+1 ↔ Odd b ∧ (∏q∈J,q^(n.factorization q-1))∣b) →
  G≤K*(E*O)

/-- Bound the normalized incoming mass for single binary or repeated donors with an exponent or a Fermat valuation lift. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, ∀ Q : Finset ℕ,
  let F := n.primeFactors
  let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := F\S
  let w := fun r : ℕ => 1+r^n.factorization r
  let U := ∏p∈S,(p+1)
  let A := U.primeFactors.filter (fun q => 7≤q ∧ U.factorization q=1)
  let D := fun q : ℕ => T.filter (fun r => q∣w r)
  let M := A.filter (fun q => (D q).Nonempty)
  let P := S.filter (fun p => ∃q∈Q,q∣p+1)
  let C := Q∪P
  let G := ∏r∈F\C,∏s∈C,s^(w r).factorization s
  let O := ∏r∈C,∏s∈(F\C).erase 2,s^(w r).factorization s
  let E := 2^(∑r∈C,((w r).factorization 2-1))
  Erdos1052.IsUnitaryPerfect n → 4≤S.card → Q⊆M →
  (∀q∈Q, 3≤n.factorization q ∧ ∃r,D q={r} ∧ (q∣n.factorization r ∨ q^2∣r^(q-1)-1)) →
  (∀q∈Q, n.factorization q=1+(D q).card+
    ∑r∈D q,((r^(q-1)-1).factorization q-1+(n.factorization r).factorization q)) →
  (∀q∈Q, ∀p∈S,q∣p+1 → (n.factorization q=2 ∨ n.factorization q=3) →
    ¬p∣q^n.factorization q+1) →
  (∀q∈Q, ∀p∈S,q∣p+1 → ∀r∈D q, ∃!j : ℕ, Odd j ∧ j<2*q^(n.factorization q-1) ∧
    r^n.factorization r ≡ p^j [MOD q^n.factorization q] ∧ (w r).factorization q=1+j.factorization q) →
  (∀p∈P, let J := Q.filter (fun q => q∣p+1)
    ∀b : ℕ, (∏q∈J,q^n.factorization q)∣p^b+1 ↔ Odd b ∧ (∏q∈J,q^(n.factorization q-1))∣b) →
  G≤K*(E*O)

/-- The three exterior-flow bounds cover every marked repeated prime. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2.H2 := by
  classical
  rintro ⟨K₁,one⟩ ⟨K₂,two⟩ ⟨K₃,heavy⟩
  refine ⟨2*(K₁+K₂+K₃),?_⟩
  intro n hn
  let F := n.primeFactors
  let S := F.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := F\S
  let w := fun r : ℕ => 1+r^n.factorization r
  let U := ∏p∈S,(p+1)
  let A := U.primeFactors.filter (fun q => 7≤q ∧ U.factorization q=1)
  let D := fun q : ℕ => T.filter (fun r => q∣w r)
  let M := A.filter (fun q => (D q).Nonempty)
  dsimp only
  intro four
  change 4≤S.card at four
  have original := reconstruct_marks hn
  change _=M at original
  suffices total : M.card≤2*(K₁+K₂+K₃) by
    rw [←original] at total
    exact total
  let Q₁ := M.filter (fun q => n.factorization q=2)
  let Q₂ := M.filter (fun q => 2≤(D q).card)
  let Q₃ := M.filter (fun q => n.factorization q≠2 ∧ (D q).card=1)
  have sub₁ : Q₁⊆M := filter_subset ..
  have sub₂ : Q₂⊆M := filter_subset ..
  have sub₃ : Q₃⊆M := filter_subset ..
  have profile := marked_profiles hn
  have digits := marked_coordinates hn
  have packet := marked_packet hn
  have data_eq (q : ℕ) (qm : q∈M) := (profile q qm).1
  have no_return (q : ℕ) (qm : q∈M) := (profile q qm).2.2.2
  have bound₁ : Q₁.card≤2*K₁ := by
    apply (family_estimates hn Q₁ sub₁).1 K₁
    apply one n Q₁ hn four sub₁ _ (fun q qq => data_eq q (sub₁ qq))
      (fun q qq => no_return q (sub₁ qq)) (fun q qq => digits q (sub₁ qq)) (packet Q₁ sub₁)
    intro q qq
    obtain ⟨qm,exp⟩ := mem_filter.mp qq
    exact ⟨exp,(profile q qm).2.2.1 exp⟩
  have bound₂ : Q₂.card≤2*K₂ := by
    apply (family_estimates hn Q₂ sub₂).1 K₂
    apply two n Q₂ hn four sub₂ _ (fun q qq => data_eq q (sub₂ qq))
      (fun q qq => no_return q (sub₂ qq)) (fun q qq => digits q (sub₂ qq)) (packet Q₂ sub₂)
    intro q qq
    obtain ⟨qm,many⟩ := mem_filter.mp qq
    have eq := data_eq q qm
    change n.factorization q=1+(D q).card+_ at eq
    exact ⟨many,by omega⟩
  have bound₃ : Q₃.card≤2*K₃ := by
    apply (family_estimates hn Q₃ sub₃).1 K₃
    apply heavy n Q₃ hn four sub₃ _ (fun q qq => data_eq q (sub₃ qq))
      (fun q qq => no_return q (sub₃ qq)) (fun q qq => digits q (sub₃ qq)) (packet Q₃ sub₃)
    intro q qq
    obtain ⟨qm,larger,size⟩ := mem_filter.mp qq
    have eq := data_eq q qm
    change n.factorization q=1+(D q).card+_ at eq
    obtain ⟨r,only⟩ := card_eq_one.mp (show (D q).card=1 from size)
    refine ⟨by omega,r,only,?_⟩
    by_contra! regular
    have allOrdinary (b : ℕ) (bd : b∈D q) : ¬q∣n.factorization b ∧ ¬q^2∣b^(q-1)-1 := by
      have same := mem_singleton.mp (only ▸ bd)
      simpa only [same] using regular
    have ex := (profile q qm).2.1.mpr allOrdinary
    change n.factorization q=1+(D q).card at ex
    rw [size] at ex
    exact larger ex
  have cover : M⊆Q₁∪(Q₂∪Q₃) := by
    intro q qm
    by_cases low : n.factorization q=2
    · exact mem_union_left _ (mem_filter.mpr ⟨qm,low⟩)
    · apply mem_union_right
      by_cases many : 2≤(D q).card
      · exact mem_union_left _ (mem_filter.mpr ⟨qm,many⟩)
      · have positive := card_pos.mpr (mem_filter.mp qm).2
        exact mem_union_right _ (mem_filter.mpr ⟨qm,low,by omega⟩)
  have all := card_le_card cover
  have first := card_union_le Q₁ (Q₂∪Q₃)
  have second := card_union_le Q₂ Q₃
  omega

/-- A bound on the original count controls the normalized cut ratio for
every subfamily in all three cases. -/
theorem converse (parent : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2.H2) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨K,bound⟩ := parent
  refine ⟨?_,?_,?_⟩ <;> refine ⟨2^(2*K),?_⟩ <;>
    intro n Q F S T w U A D M P C G O E hn four sub _ _ _ _ _
  all_goals
    have original := reconstruct_marks hn
    change _=M at original
    have parentBound := bound n hn four
    rw [original] at parentBound
    exact (family_estimates hn Q sub).2 K ((card_le_card sub).trans parentBound)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1
