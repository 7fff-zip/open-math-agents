import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Eighteen smooth shifts through three six-shift factor counts

At N = 2^(2h), write the interval as three blocks of six shifts. Each block
counts endpoints admitting an interior trilinear factorization at every
shift. The first question counts independent choices of three block
endpoints in the same residue class modulo 2^h. The second estimates a
signed sum of pairwise imbalances when the modulus doubles, all the way to N.

The square multiplication table has zero density. This is proved here using
finite-prime variance over complete residue periods. Together with a
Chebyshev bound on prime shells, this permits any fixed factor margin and
removes the moving cutoff in the parent. Four sufficiently large prescribed
anchor divisors determine a block endpoint. The block sets count the
endpoints themselves, even when their factorizations are nonunique.

At each binary refinement there are only three quadratic terms. Their
weighted sum recovers the exact incidence of the three blocks. Both
directions of the reduction hold for positive upper density.

The argument draws on Paul Erdős's multiplication-table theorem, Pafnuty
Chebyshev's prime estimates, and Scott Hazlitt's parent formulation.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R1

namespace PrimeBands
open Finset
open scoped Classical

/-- An elementary consequence of Chebyshev's theta upper bound. -/
theorem dyadic_primes (a : ℕ) :
    a*(((2^(a+1):ℕ).primesLE \ (2^a:ℕ).primesLE).card) ≤ 4*2^a := by
  let S := (2^(a+1):ℕ).primesLE \ (2^a:ℕ).primesLE
  have lg : 0<Real.log 2 := Real.log_pos (by norm_num)
  have per (p : ℕ) (hp : p∈S) : (a:ℝ)*Real.log 2≤Real.log p := by
    have hr := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primesLE hr.1
    have l : 2^a≤p := Nat.le_of_lt <| lt_of_not_ge (fun u=>hr.2 (Nat.mem_primesLE.mpr ⟨u,pr⟩))
    have lr : (2:ℝ)^a≤p := by exact_mod_cast l
    simpa only [Real.log_pow] using Real.log_le_log (by positivity : 0<(2:ℝ)^a) lr
  have add := (sum_le_sum per).trans (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=>Real.log (p:ℝ))
    (show S⊆(2^(a+1):ℕ).primesLE from sdiff_subset) (fun p _ _ => Real.log_natCast_nonneg p))
  have theta := Chebyshev.theta_le_log4_mul_x (show 0≤((2^(a+1):ℕ):ℝ) by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at theta
  have top:=add.trans theta
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at top
  have log4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  rw [log4,pow_succ] at top
  have realB : (a:ℝ)*S.card≤4*(2:ℝ)^a := by
    apply (mul_le_mul_iff_of_pos_right lg).mp
    linarith only [top]
  exact_mod_cast realB

/-- Count all shifts and all primes in a single dyadic shell without a floor-function error. -/
theorem shell_one (N k a : ℕ) :
    a*((range N).filter (fun n => k≤n ∧ ∃ i<k,∃p : ℕ,
      p.Prime ∧ 2^a<p ∧ p≤2^(a+1) ∧ p∣n-i)).card ≤ 4*k*N := by
  let S := (2^(a+1):ℕ).primesLE \ (2^a:ℕ).primesLE
  let rows := ((range k) ×ˢ S) ×ˢ Icc 1 (N/(2^a))
  let emit (x : (ℕ×ℕ)×ℕ) := x.1.1+x.1.2*x.2
  have sub : ((range N).filter (fun n => k≤n ∧ ∃ i<k,∃p : ℕ,
      p.Prime ∧ 2^a<p ∧ p≤2^(a+1) ∧ p∣n-i)) ⊆ rows.image emit := by
    intro n hn
    obtain ⟨nN,kn,i,ik,p,pp,lo,hi,z,dz⟩ := mem_filter.mp hn
    have nN' := mem_range.mp nN
    have zp : 0<z := by by_contra! h; rw [show z=0 by omega,mul_zero] at dz; omega
    have zm : (2^a)*z≤N := (Nat.mul_le_mul_right z lo.le).trans (by omega)
    have zq : z≤N/2^a := (Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).mpr (by simpa only [Nat.mul_comm z] using zm)
    have ps : p∈S := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hi,pp⟩,
      fun small => lo.not_ge (Nat.mem_primesLE.mp small).1⟩
    refine mem_image.mpr ⟨((i,p),z),mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr ik,ps⟩,
      mem_Icc.mpr ⟨zp,zq⟩⟩,?_⟩
    dsimp [emit]; omega
  have size := (card_le_card sub).trans card_image_le
  simp only [rows,card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel] at size
  have primeB : a*S.card≤4*2^a := dyadic_primes a
  calc
    _ ≤ a*(k*S.card*(N/2^a)) := Nat.mul_le_mul_left _ size
    _ = k*(a*S.card)*(N/2^a) := by ring
    _ ≤ k*(4*2^a)*(N/2^a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ primeB)
    _ = (4*k)*((N/2^a)*2^a) := by ring
    _ ≤ 4*k*N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- Uniform in N, the logarithmic width w, and the number of consecutive shifts k.
The prime interval is open at 2^a and closed at 2^(a+w). -/
theorem shell (N k a w : ℕ) :
    a*((range N).filter (fun n => k≤n ∧ ∃ i<k,∃p : ℕ,
      p.Prime ∧ 2^a<p ∧ p≤2^(a+w) ∧ p∣n-i)).card ≤ (4*k)*w*N := by
  let S (l h : ℕ) := (range N).filter (fun n => k≤n ∧ ∃ i<k,∃p : ℕ,
      p.Prime ∧ 2^l<p ∧ p≤2^h ∧ p∣n-i)
  change a*(S a (a+w)).card ≤ (4*k)*w*N
  induction w with
  | zero =>
    have empty : S a (a+0)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro n hn
      obtain ⟨_,_,_,_,_,_,l,h,_⟩ := mem_filter.mp hn
      simp only [Nat.add_zero] at h
      exact l.not_ge h
    rw [empty];simp
  | succ w ih =>
    have sub : S a (a+(w+1)) ⊆ S a (a+w) ∪ S (a+w) ((a+w)+1) := by
      intro n hn
      obtain ⟨hnN,kn,i,ik,p,pp,lo,hi,div⟩ := mem_filter.mp hn
      by_cases mid : p≤2^(a+w)
      · exact mem_union_left _ (mem_filter.mpr ⟨hnN,kn,i,ik,p,pp,lo,mid,div⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hnN,kn,i,ik,p,pp,by omega,by simpa only [Nat.add_assoc] using hi,div⟩)
    have card := (card_le_card sub).trans (card_union_le _ _)
    have last : a*(S (a+w) ((a+w)+1)).card≤4*k*N :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right a w)).trans (shell_one N k (a+w))
    calc
      _ ≤ a*((S a (a+w)).card+(S (a+w) ((a+w)+1)).card) := Nat.mul_le_mul_left a card
      _ = a*(S a (a+w)).card+a*(S (a+w) ((a+w)+1)).card := Nat.mul_add _ _ _
      _ ≤ (4*k)*w*N+4*k*N := Nat.add_le_add ih last
      _ = _ := by ring

end PrimeBands

namespace PrimeBands
open Finset
open scoped Classical

/-- Beyond twice the shift, moving the endpoint of the square-root test by i does not change it. -/
theorem local_square {n i p : ℕ} (low : i≤n) (gap : 2*i<p) (dv : p∣n-i) :
    p^2≤2*n ↔ p^2≤2*(n-i) := by
  obtain ⟨z,hz⟩ := dv
  constructor
  · intro test
    have le : p≤2*z := by
      by_contra! bad
      have bound := Nat.mul_le_mul_left p (show 2*z+1≤p by omega)
      have nx : p*z+i=n := by omega
      nlinarith only [bound,nx,test,gap]
    have hit := Nat.mul_le_mul_left p le
    rw [hz];nlinarith only [hit]
  · exact fun h => h.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))

private theorem shell_for (N k a w : ℕ) (B : Finset ℕ)
    (members : ∀ n∈B, n<N ∧ k≤n ∧ ∃i<k,∃p:ℕ,p.Prime ∧ 2^a<p ∧ p≤2^(a+w) ∧ p∣n-i) :
    a*B.card≤4*k*w*N := by
  apply le_trans (Nat.mul_le_mul_left a (card_le_card ?_)) (shell N k a w)
  intro n hn
  obtain ⟨nr,hit⟩ := members n hn
  exact mem_filter.mpr ⟨mem_range.mpr nr,hit⟩

/-- Quantitative transfer, valid for every subset S of the desk's successful endpoints. -/
theorem subset_loss (c : ℕ) : ∃L : ℕ, ∀N≥L, ∀ S : Finset ℕ,
    S⊆(range N).filter (fun n => 18≤n ∧ ∀ i<18, ∀p : ℕ,p.Prime → 34<p →
      4*p≤N → p∣n-i → p^2≤2*n) →
    c*S.card≤c*(S.filter (fun n => ∀i<18,∀p : ℕ,p.Prime → p∣n-i → p^2≤2*(n-i))).card+N := by
  refine ⟨max (2^(432*c+2)) (1190*c),?_⟩
  intro N L S sub
  have scale : 2^(432*c+2)≤N := (le_max_left _ _).trans L
  have nn : N≠0 := (lt_of_lt_of_le (Nat.two_pow_pos _) scale).ne'
  let a := Nat.log 2 N-2
  have loglo := (Nat.le_log_iff_pow_le (by decide : 1<2) nn).mpr scale
  have aa : 432*c≤a := by dsimp [a];omega
  have hi : N≤2^(a+3) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    have eq : a+3 = (Nat.log 2 N).succ := by dsimp [a];omega
    rw [eq];exact hh.le
  have lo : 4*2^a≤N := by
    have eq : a+2=Nat.log 2 N := by dsimp [a];omega
    calc
      4*2^a = 2^(a+2) := by ring
      _ ≤ N := eq ▸ Nat.pow_log_le_self 2 nn
  let B := (range N).filter (fun n => 18≤n ∧ ∃i<18,∃p:ℕ,p.Prime ∧
      2^a<p ∧ p≤2^(a+3) ∧ p∣n-i)
  let G := S.filter (fun n => ∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i))
  have inclusion : S⊆G∪(range 595∪B) := by
    intro n hn
    obtain ⟨nr,lower,test⟩ := mem_filter.mp (sub hn)
    have nN := mem_range.mp nr
    by_cases ready : ∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i)
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,ready⟩)
    · apply mem_union_right
      by_cases early : n<595
      · exact mem_union_left _ (mem_range.mpr early)
      · apply mem_union_right
        push Not at ready
        obtain ⟨i,ik,p,pp,dv,large⟩ := ready
        have high : 34<p := by
          by_contra! small
          have sq := Nat.pow_le_pow_left small 2
          norm_num1 at sq
          omega
        have pN : p≤N := (Nat.le_of_dvd (by omega : 0<n-i) dv).trans (by omega)
        have top : N<4*p := by
          by_contra! cut
          have val := (local_square (by omega : i≤n) (by omega : 2*i<p) dv).mp (test i ik p pp high cut dv)
          omega
        have pl : 2^a < p := by omega
        simp only [B, Finset.mem_filter]
        exact ⟨nr,lower,i,ik,p,pp,pl,pN.trans hi,dv⟩
  have cb : S.card≤G.card+595+B.card := by
    have inf := (card_le_card inclusion).trans (card_union_le _ _)
    have inn := card_union_le (range 595) B
    rw [card_range] at inn
    omega
  have primeLimit : a*B.card≤(4*18)*3*N := by
    apply shell_for N 18 a 3 B
    intro n hn
    simpa only [B,Finset.mem_filter,Finset.mem_range] using hn
  have scaled := (Nat.mul_le_mul_right B.card aa).trans primeLimit
  have frontLimit : 1190*c≤N := (le_max_right (2^(432*c+2)) (1190*c)).trans L
  have total := Nat.mul_le_mul_left c cb
  change c*S.card≤c*G.card+N
  nlinarith only [scaled,frontLimit,total]

/-- Requiring all shifts to be smooth and requiring the medium-prime endpoint test have
the same positive upper-density subfamilies. U can choose a different set at each scale. -/
theorem density_iff (U : ℕ→Finset ℕ) :
    (∃c:ℕ, 1≤c ∧ ∀ L:ℕ, ∃N≥L, 2*N<c*((U N ∩ (range N).filter (fun n => 18≤n ∧
      ∀ i<18,∀p:ℕ,p.Prime → 34<p → 4*p≤N → p∣n-i → p^2≤2*n))).card) ↔
    (∃c:ℕ, 1≤c ∧ ∀ L:ℕ, ∃N≥L, 2*N<c*((U N ∩ (range N).filter (fun n => 18≤n ∧
      ∀ i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i)))).card) := by
  constructor
  · rintro ⟨c,positive,frequent⟩
    obtain ⟨L0,hL⟩ := subset_loss c
    refine ⟨2*c,by omega,?_⟩
    intro L
    obtain ⟨N,above,dense⟩ := frequent (max L L0)
    refine ⟨N,(le_max_left _ _).trans above,?_⟩
    let A := (range N).filter (fun n => 18≤n ∧ ∀ i<18,∀p:ℕ,p.Prime → 34<p → 4*p≤N →
      p∣n-i → p^2≤2*n)
    let P (n : ℕ) := ∀ i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i)
    let G := (range N).filter (fun n => 18≤n ∧ P n)
    have loss := hL N ((le_max_right _ _).trans above) (U N∩A) inter_subset_right
    have sub : (U N∩A).filter P ⊆ U N∩G := by
      intro n hn
      obtain ⟨hm,full⟩ := mem_filter.mp hn
      obtain ⟨hu,ha⟩ := mem_inter.mp hm
      obtain ⟨nr,lo,_⟩ := mem_filter.mp ha
      exact mem_inter.mpr ⟨hu,mem_filter.mpr ⟨nr,lo,full⟩⟩
    have cap := Nat.mul_le_mul_left c (card_le_card sub)
    change c*(U N∩A).card≤c*((U N∩A).filter P).card+N at loss
    change 2*N<c*(U N∩A).card at dense
    change 2*N<2*c*(U N∩G).card
    nlinarith only [dense,loss,cap]
  · rintro ⟨c,positive,frequent⟩
    refine ⟨c,positive,?_⟩
    intro L
    obtain ⟨N,above,dense⟩:=frequent L
    refine ⟨N,above,dense.trans_le (Nat.mul_le_mul_left c (card_le_card ?_))⟩
    apply inter_subset_inter_left
    intro n hn
    obtain ⟨nr,lo,full⟩:=mem_filter.mp hn
    exact mem_filter.mpr ⟨nr,lo,fun i hi p pp _ _ dv =>
      (full i hi p pp dv).trans (Nat.mul_le_mul_left 2 (Nat.sub_le n i))⟩

end PrimeBands

namespace MultiplicationTable
open Finset

private theorem hits {p X : ℕ} (pp : 0<p) (dvd : p∣X) :
    (∑n∈Ioc 0 X, if p∣n then (1:ℝ) else 0) = (X:ℝ)/p := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div dvd (by exact_mod_cast pp.ne')

private theorem center_two {p q X : ℕ} (hp : p.Prime) (hq : q.Prime)
    (np : p≠q) (dv : p*q∣X) :
    ∑n∈Ioc 0 X, ((if p∣n then (1:ℝ) else 0)-1/p)*((if q∣n then (1:ℝ) else 0)-1/q)=0 := by
  let A (n:ℕ) : ℝ := if p∣n then 1 else 0
  let B (n:ℕ) : ℝ := if q∣n then 1 else 0
  have ap : (∑n∈Ioc 0 X,A n)=(X:ℝ)/p := hits hp.pos ((dvd_mul_right _ _).trans dv)
  have bq : (∑n∈Ioc 0 X,B n)=(X:ℝ)/q := hits hq.pos ((dvd_mul_left _ _).trans dv)
  have both : (∑n∈Ioc 0 X,A n*B n)=(X:ℝ)/(p*q) := by
    rw [←Nat.cast_mul,←hits (Nat.mul_pos hp.pos hq.pos) dv]
    refine sum_congr rfl fun n _ => ?_
    have iff : p*q∣n ↔ p∣n ∧ q∣n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => ((Nat.coprime_primes hp hq).mpr np).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases a : p∣n <;> by_cases b : q∣n <;> simp [A,B,iff,a,b]
  have expan (n) : (A n-1/p)*(B n-1/q)=A n*B n-A n*(1/q)-B n*(1/p)+(1/p)*(1/q) := by ring
  change (∑n∈Ioc 0 X,(A n-1/p)*(B n-1/q))=0
  simp only [expan,sum_add_distrib,sum_sub_distrib,←sum_mul,both,ap,bq,sum_const,
    Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  ring

private theorem center_one {p X : ℕ} (hp : p.Prime) (dv : p∣X) :
    ∑n∈Ioc 0 X, ((if p∣n then (1:ℝ) else 0)-1/p)^2 ≤ (X:ℝ)/p := by
  let A (n:ℕ) : ℝ := if p∣n then 1 else 0
  have ap : (∑n∈Ioc 0 X,A n)=(X:ℝ)/p := hits hp.pos dv
  have ex (n) : (A n-1/p)^2=A n-A n*(2/p)+(1/p)^2 := by
    dsimp [A]; split_ifs <;> ring
  change (∑n∈Ioc 0 X,(A n-1/p)^2)≤_
  simp only [ex,sum_add_distrib,sum_sub_distrib,←sum_mul,ap,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  simp only [div_eq_mul_inv] at *
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) (sq_nonneg ((p:ℝ)⁻¹))]

theorem variance (P : Finset ℕ) {X : ℕ} (pr : ∀ p ∈ P, p.Prime) (period : (∏p∈P,p)∣X) :
    ∑ n∈Ioc 0 X, ((∑p∈P,if p∣n then (1:ℝ) else 0) - ∑p∈P,(1:ℝ)/p)^2
      ≤ (X:ℝ)*(∑p∈P,(1:ℝ)/p) := by
  classical
  let Z (p n : ℕ) : ℝ := (if p∣n then 1 else 0)-1/p
  have dv (p) (h : p∈P) : p∣X := (dvd_prod_of_mem id h).trans period
  have pdv (p q) (pP : p∈P) (qP : q∈P) (ne : p≠q) : p*q∣X :=
    ((Nat.coprime_primes (pr p pP) (pr q qP)).mpr ne).mul_dvd_of_dvd_of_dvd (dv _ pP) (dv _ qP)
  have diagonal (p) (h : p∈P) : (∑q∈P,∑n∈Ioc 0 X,Z p n*Z q n)≤(X:ℝ)/p := by
    rw [sum_eq_single_of_mem p h]
    · simpa only [Z,←sq] using center_one (pr p h) (dv _ h)
    · intro q hq ne; exact center_two (pr p h) (pr q hq) ne.symm (pdv _ _ h hq ne.symm)
  have expansion (n) :
      ((∑p∈P,if p∣n then (1:ℝ) else 0) - ∑p∈P,(1:ℝ)/p)^2 = ∑p∈P,∑q∈P,Z p n*Z q n := by
    rw [←sum_sub_distrib,sq, sum_mul]
    exact sum_congr rfl (fun r _ => by rw [mul_sum])
  simp_rw [expansion]
  rw [sum_comm]
  simp_rw [sum_comm (s:=Ioc 0 X) (t:=P)]
  rw [mul_sum]
  exact sum_le_sum fun p h => by simpa [div_eq_mul_inv] using diagonal p h

private theorem harmonic (D : ℕ) : ∃ P : Finset ℕ, (∀ p∈P, p.Prime ∧ D≤p) ∧
    (D:ℝ) ≤ ∑p∈P,(1:ℝ)/p := by
  classical
  obtain ⟨T,hT⟩ : ∃ T : Finset Nat.Primes, (2*D:ℝ)<∑p∈T,(1:ℝ)/(p:ℕ) := by
    by_contra! small
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) small)
  let S := T.map (Function.Embedding.subtype (fun p : ℕ => p.Prime))
  have move : (∑p∈S,(1:ℝ)/p)=∑p∈T,(1:ℝ)/(p:ℕ) :=
    Finset.sum_map T (Function.Embedding.subtype (fun p : ℕ => p.Prime)) (fun p : ℕ => (1:ℝ)/p)
  have high : 2*(D:ℝ)<∑p∈S,(1:ℝ)/p := by rw [move]; exact hT
  let P := S.filter fun p => D≤p
  let E := S.filter fun p => ¬D≤p
  have Spr {p:ℕ} (h:p∈S) : p.Prime := by
    obtain ⟨z,_,hz⟩ := mem_map.mp h
    exact hz ▸ z.property
  have bound : (∑p∈E,(1:ℝ)/p)≤D := calc
    _ ≤ ∑p∈E,(1:ℝ) := by
      apply sum_le_sum
      intro p h
      have lo : 1≤(p:ℝ) := by exact_mod_cast (Spr ((mem_filter.mp h).1)).one_le
      exact one_div_le_one_div_of_le (by norm_num) lo |>.trans (by norm_num)
    _ = (E.card:ℝ) := by simp
    _ ≤ D := by
      exact_mod_cast (show E.card≤D from (card_le_card (show E ⊆ range D from
        fun p h => mem_range.mpr (by have := (mem_filter.mp h).2; omega))).trans (card_range D).le)
  have total : (∑p∈P,(1:ℝ)/p)+(∑p∈E,(1:ℝ)/p)=∑p∈S,(1:ℝ)/p :=
    sum_filter_add_sum_filter_not S (fun p => D≤p) _
  exact ⟨P,fun p h => ⟨Spr (mem_filter.mp h).1,(mem_filter.mp h).2⟩,by linarith⟩

private theorem tail {α : Type*} (S : Finset α) (w : α→ℝ) (good : α→Prop)
    [DecidablePred good] (c : ℝ) (nonneg : ∀ x∈S, 0≤w x)
    (lb : ∀x∈S,good x→c≤w x) :
    (((S.filter good).card:ℝ)*c) ≤ ∑x∈S,w x := calc
  _ = ∑_x∈S.filter good,c := by simp
  _ ≤ ∑x∈S.filter good,w x := sum_le_sum fun x h => lb x (mem_filter.mp h).1 (mem_filter.mp h).2
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x h _ => nonneg x h)

private theorem concentration (P : Finset ℕ) {X : ℕ} (pr : ∀p∈P,p.Prime)
    (period : (∏p∈P,p)∣X) (μ : ℝ) (mass : μ=∑p∈P,(1:ℝ)/p) (muPos : 0<μ) :
    let score (n:ℕ) := ∑p∈P, if p∣n then (1:ℝ) else 0
    (((Ioc 0 X).filter (fun n => score n<3*μ/4)).card:ℝ)*μ≤16*X ∧
    (((Ioc 0 X).filter (fun n => 5*μ/4 ≤ score n)).card:ℝ)*μ≤16*X := by
  classical
  intro score
  have v : (∑n∈Ioc 0 X,(score n-μ)^2)≤(X:ℝ)*μ := by
    simpa only [score,mass] using variance P pr period
  have trim (bad : ℕ→Prop) [DecidablePred bad] (gap : ∀n, bad n → μ^2/16≤(score n-μ)^2) :
      (((Ioc 0 X).filter bad).card:ℝ)*μ ≤ 16*X := by
    have h := (tail (Ioc 0 X) (fun n => (score n-μ)^2) bad (μ^2/16)
      (fun _ _ => sq_nonneg _) (fun n _ => gap n)).trans v
    apply le_of_mul_le_mul_right (a:=μ) _ muPos
    nlinarith only [h]
  constructor
  · apply trim; intro n h
    have non : 0≤3*μ/4-score n := by linarith
    nlinarith only [sq_nonneg (3*μ/4-score n), mul_nonneg muPos.le non]
  · apply trim; intro n h
    have non : 0 ≤ score n-5*μ/4 := by linarith
    nlinarith only [sq_nonneg (score n-5*μ/4),mul_nonneg muPos.le non]

private theorem overlaps (P : Finset ℕ) {X D : ℕ} (pr : ∀p∈P,p.Prime ∧ D≤p)
    (period : (∏p∈P,p)∣X) (μ : ℝ) (mass : μ=∑p∈P,(1:ℝ)/p) (pos : 0<μ) :
    let meet (z : ℕ×ℕ) := ∑p∈P,
      (if p∣z.1 then (1:ℝ) else 0)*(if p∣z.2 then (1:ℝ) else 0)
    ((((Ioc 0 X) ×ˢ (Ioc 0 X)).filter fun z => μ/4 < meet z).card:ℝ)*D ≤ 4*(X:ℝ)^2 := by
  classical
  intro meet
  let R := Ioc 0 X
  have h (p) (hp : p∈P) : (∑n∈R, if p∣n then (1:ℝ) else 0)=(X:ℝ)/p :=
    hits (pr p hp).1.pos ((dvd_prod_of_mem id hp).trans period)
  have calcSum : (∑z∈R×ˢR,meet z) = ∑p∈P,((X:ℝ)/p)^2 := by
    change (∑z∈R×ˢR,∑p∈P,_) = _
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    rw [Finset.sum_product]
    change (∑a∈R,∑c∈R, (if p∣a then (1:ℝ) else 0)*(if p∣c then (1:ℝ) else 0)) = _
    simp only [←mul_sum,h p hp,←sum_mul,sq]
  have total : (∑z∈R×ˢR,meet z)*(D:ℝ) ≤ (X:ℝ)^2*μ := by
    rw [calcSum,mass,sum_mul,mul_sum]
    apply sum_le_sum
    intro p hp
    have high : (D:ℝ)≤p := by exact_mod_cast (pr p hp).2
    have pp : (0:ℝ)<p := by exact_mod_cast (pr p hp).1.pos
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left high (sq_nonneg (X:ℝ))]
  have nh (z:ℕ×ℕ) : 0 ≤ meet z := by
    dsimp only [meet]
    exact sum_nonneg fun p _ => by split_ifs <;> norm_num
  have bnd := tail (R×ˢR) meet (fun z => μ/4 < meet z) (μ/4) (fun x _ => nh x) (fun _ _ e => e.le)
  have bound := (mul_le_mul_of_nonneg_right bnd (Nat.cast_nonneg D)).trans total
  apply le_of_mul_le_mul_right (a:=μ) _ pos
  nlinarith only [bound]

private theorem at_period (D X : ℕ) (dpos : 0 < D) (P : Finset ℕ)
    (pr : ∀ p∈P, p.Prime ∧ D ≤ p) (mass : (D:ℝ) ≤ ∑p∈P,(1:ℝ)/p)
    (period : (∏p∈P,p)∣X) :
    D * (((Ioc 0 X) ×ˢ (Ioc 0 X)).image (fun ab : ℕ×ℕ => ab.1*ab.2)).card ≤ 52*X^2 := by
  classical
  let μ := ∑p∈P,(1:ℝ)/p
  let F (n : ℕ) := ∑p∈P, if p∣n then (1:ℝ) else 0
  let G (z : ℕ×ℕ) := ∑p∈P,
    (if p∣z.1 then (1:ℝ) else 0)*(if p∣z.2 then (1:ℝ) else 0)
  let R := Ioc 0 X
  let U := Ioc 0 (X^2)
  let E := R.filter fun n => F n < 3*μ/4
  let H := U.filter fun n => 5*μ/4 ≤ F n
  let J := (R×ˢR).filter fun z => μ/4 < G z
  let mult (z : ℕ×ℕ) := z.1*z.2
  let T := (R×ˢR).image mult
  have big : (D:ℝ)≤μ := mass
  have pos : 0<μ := lt_of_lt_of_le (by exact_mod_cast dpos) big
  have expan (a b : ℕ) : F (a*b)=F a+F b-G (a,b) := by
    dsimp only [F,G]
    rw [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    by_cases ap : p∣a <;> by_cases bp : p∣b <;>
      simp [(pr _ hp).1.dvd_mul,ap,bp]
  have cover : T ⊆ H ∪ (((E×ˢR) ∪ (R×ˢE)) ∪ J).image mult := by
    intro n hn
    obtain ⟨⟨a,b⟩,hh,rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    have member (h : (a,b)∈(E×ˢR) ∪ (R×ˢE) ∪ J) := mem_union_right H (mem_image_of_mem mult h)
    by_cases ae : a∈E
    · exact member (mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨ae,hb⟩)))
    by_cases be : b∈E
    · exact member (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨ha,be⟩)))
    by_cases jb : (a,b)∈J
    · exact member (mem_union_right _ jb)
    have good (x) (hx : x∈R) (he : x∉E) : 3*μ/4≤F x :=
      le_of_not_gt fun small => he (mem_filter.mpr ⟨hx,small⟩)
    have mild : G (a,b)≤μ/4 := le_of_not_gt fun h => jb (mem_filter.mpr ⟨hh,h⟩)
    obtain ⟨ap,aX⟩ := mem_Ioc.mp ha
    obtain ⟨bp,bX⟩ := mem_Ioc.mp hb
    apply mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos ap bp,?low⟩,?high⟩)
    case low => simpa [mult,sq] using Nat.mul_le_mul aX bX
    case high => change 5*μ/4≤F (a*b); linarith only [expan a b,good a ha ae,good b hb be,mild]
  have cardT : T.card ≤ H.card+2*X*E.card+J.card := by
    have hs := (card_le_card cover).trans (card_union_le _ _)
    have hmap := (card_image_le (f:=mult) (s:=(E×ˢR) ∪ (R×ˢE) ∪ J)).trans (card_union_le _ _)
    have rr : R.card=X := by simp [R]
    have hu : ((E×ˢR) ∪ (R×ˢE)).card ≤ E.card*X + X*E.card := by
      simpa only [card_product,rr] using card_union_le (E×ˢR) (R×ˢE)
    rw [Nat.mul_comm E.card X] at hu
    rw [Nat.mul_assoc 2 X E.card]
    omega
  have both := concentration P (fun p h => (pr p h).1) period μ rfl pos
  have double : (∏p∈P,p)∣X^2 := period.trans (by rw [sq]; exact dvd_mul_right _ _)
  have upper := (concentration P (fun p h => (pr p h).1) double μ rfl pos).2
  have eLow : (E.card:ℝ)*D ≤ 16*X :=
    (mul_le_mul_of_nonneg_left big (Nat.cast_nonneg _)).trans both.1
  have eHigh : (H.card:ℝ)*D ≤ 16*(X:ℝ)^2 := by
    change (H.card:ℝ)*μ ≤ 16*((X^2:ℕ):ℝ) at upper
    have upper' : (H.card:ℝ)*μ ≤ 16*(X:ℝ)^2 := by simpa only [Nat.cast_pow] using upper
    exact (mul_le_mul_of_nonneg_left big (Nat.cast_nonneg _)).trans upper'
  have eMeet : (J.card:ℝ)*D ≤ 4*(X:ℝ)^2 := overlaps P pr period μ rfl pos
  have rc : (T.card:ℝ) ≤ H.card+2*(X:ℝ)*E.card+J.card := by exact_mod_cast cardT
  have result : D*(T.card:ℝ) ≤ 52*(X:ℝ)^2 := calc
    _ ≤ D*(H.card+2*(X:ℝ)*E.card+J.card) := mul_le_mul_of_nonneg_left rc (Nat.cast_nonneg _)
    _ = (H.card:ℝ)*D+2*X*((E.card:ℝ)*D)+(J.card:ℝ)*D := by ring
    _ ≤ 16*(X:ℝ)^2+2*X*(16*X)+4*(X:ℝ)^2 := by gcongr
    _ = _ := by ring
  exact_mod_cast result

theorem sparse (K : ℕ) : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
    K * (((Ioc 0 Y) ×ˢ (Ioc 0 Y)).image (fun ab : ℕ × ℕ => ab.1*ab.2)).card ≤ Y^2 := by
  classical
  let D := 208*(K+1)
  have pos : 0 < D := by dsimp [D]; positivity
  obtain ⟨P,hp,mass⟩ := harmonic D
  let M := ∏ p∈P,p
  have mp : 0<M := Finset.prod_pos fun p h => (hp p h).1.pos
  refine ⟨M,?_⟩
  intro Y large
  let X := M*(Y/M+1)
  have lower : Y≤X := by
    dsimp [X]; rw [Nat.mul_add,Nat.mul_one]
    have := Nat.div_add_mod Y M
    have := Nat.mod_lt Y mp
    omega
  have upper : X≤2*Y := by
    dsimp [X]; rw [Nat.mul_add,Nat.mul_one]
    have := Nat.div_add_mod Y M
    omega
  have sub : Ioc 0 Y⊆Ioc 0 X := fun a h => mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans lower⟩
  let mult (z : ℕ×ℕ) := z.1*z.2
  have toc := card_le_card (Finset.image_mono (f:=mult) (Finset.product_subset_product sub sub))
  have cap := at_period D X pos P hp mass (dvd_mul_right M _)
  have bnd := (Nat.mul_le_mul_left D toc).trans cap
  change D*((Ioc 0 Y×ˢIoc 0 Y).image mult).card≤52*X^2 at bnd
  refine Nat.le_of_mul_le_mul_left (c:=208) ?_ (by decide)
  calc
    208*(K*((Ioc 0 Y×ˢIoc 0 Y).image mult).card) ≤ D*((Ioc 0 Y×ˢIoc 0 Y).image mult).card := by
      rw [←mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    _ ≤ 52*X^2 := bnd
    _ ≤ 52*(2*Y)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)
    _ = 208*Y^2 := by ring

end MultiplicationTable

namespace DyadicPrefixes
open Finset
open scoped Classical

theorem prefix_equiv (P : ℕ→Prop) [DecidablePred P] :
    (∃c:ℕ,1≤c ∧ ∀L:ℕ,∃N≥L,2*N<c*((range N).filter P).card) ↔
    (∃c:ℕ,1≤c ∧ ∀L:ℕ,∃h≥L,2*2^(2*h)<c*((range (2^(2*h))).filter P).card) := by
  constructor
  · rintro ⟨c,hc,freq⟩
    refine ⟨4*c,by omega,?_⟩
    intro L
    obtain ⟨N,ln,dense⟩ := freq (4^L)
    have nn := (lt_of_lt_of_le (pow_pos (by decide : 0<4) L) ln).ne'
    let h := Nat.log 4 N + 1
    have hL : L≤h := (Nat.le_log_iff_pow_le (by decide : 1<4) nn).mpr ln |>.trans (by dsimp [h];omega)
    have square : (2:ℕ)^(2*h)=4^h := by rw [pow_mul];rfl
    have lo : N≤2^(2*h) := by rw [square];exact (Nat.lt_pow_succ_log_self (by decide : 1<4) N).le
    have hi : 2^(2*h)≤4*N := by
      rw [square,show h=Nat.log 4 N+1 by rfl,pow_succ,Nat.mul_comm _ 4]
      exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 4 nn)
    have card := card_le_card (filter_subset_filter P (range_mono lo))
    refine ⟨h,hL,?_⟩
    have cm := Nat.mul_le_mul_left c card
    nlinarith only [hi,dense,cm]
  · rintro ⟨c,hc,freq⟩
    refine ⟨c,hc,?_⟩
    intro L
    obtain ⟨h,above,dense⟩ := freq L
    have hpow : h≤2^(2*h) := (Nat.le_of_lt (Nat.lt_two_pow_self (n:=h))).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    exact ⟨2^(2*h),above.trans hpow,dense⟩

/-- Union over consecutive shifts costs only k times the unshifted exceptional set. -/
theorem shift_card (N k : ℕ) (T : Finset ℕ) :
    ((range N).filter (fun n => k≤n ∧ ∃i<k,n-i∈T)).card≤k*T.card := by
  have sub : ((range N).filter (fun n => k≤n ∧ ∃i<k,n-i∈T)) ⊆
      ((range k) ×ˢ T).image (fun z : ℕ×ℕ => z.1+z.2) := by
    intro n hn
    obtain ⟨_,kn,i,ik,mem⟩ := mem_filter.mp hn
    exact mem_image.mpr ⟨(i,n-i),mem_product.mpr ⟨mem_range.mpr ik,mem⟩,by dsimp; omega⟩
  exact (card_le_card sub).trans (by simpa only [card_product,card_range] using
    (card_image_le (s:=(range k) ×ˢ T) (f:=fun z : ℕ×ℕ => z.1+z.2)))

theorem rare_table (T : ℕ→Finset ℕ) (sparse:∀ c:ℕ,∃L:ℕ,∀Y≥L,c*(T Y).card≤Y^2)
    (k c K : ℕ) (kp : 0<K) :
    ∃L:ℕ,∀N≥L,c*((range N).filter (fun n => k≤n ∧
      ∃i<k,n-i∈T (K*((2*N).sqrt+1)))).card≤N := by
  obtain ⟨L,hL⟩ := sparse ((8*K^2)*(c*k))
  refine ⟨max 1 (L^2),?_⟩
  intro N above
  have npos : 0<N := (le_max_left _ _).trans above
  let z := (2*N).sqrt
  let Y := K*(z+1)
  have zpos : 0<z := Nat.sqrt_pos.mpr (by omega)
  have large : L≤Y := by
    have a : L^2≤2*N := ((le_max_right _ _).trans above).trans (by omega)
    have := Nat.le_sqrt'.mpr a
    exact (le_trans (show L≤z from this) (Nat.le_succ z)).trans (Nat.le_mul_of_pos_left _ kp)
  have sq : (z+1)^2≤8*N := by
    have h₁ : z+1≤2*z := by omega
    have h₂ := Nat.pow_le_pow_left h₁ 2
    have h₃ := Nat.sqrt_le' (2*N)
    change z^2≤2*N at h₃
    nlinarith only [h₂,h₃]
  have up : Y^2≤(8*K^2)*N := by
    dsimp only [Y];rw [mul_pow]
    have := Nat.mul_le_mul_left (K^2) sq
    nlinarith only [this]
  have sc := (hL Y large).trans up
  rw [Nat.mul_assoc] at sc
  have cancel := Nat.le_of_mul_le_mul_left sc (by positivity : 0<8*K^2)
  have sh:=Nat.mul_le_mul_left c (shift_card N k (T Y))
  change c*((range N).filter (fun n => k≤n ∧ ∃i<k,n-i∈T Y)).card≤N
  exact sh.trans (by simpa only [Nat.mul_assoc] using cancel)

theorem parent_iff_full :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1 ↔
    ∃c:ℕ,1≤c ∧ ∀L:ℕ,∃N≥L,2*N<c*((range N).filter (fun n => 18≤n ∧
      ∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i))).card := by
  simpa only [OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1,
    inter_eq_right.mpr (filter_subset _ _)] using PrimeBands.density_iff range

theorem dyadic_avoiding (T : ℕ→Finset ℕ) (sparse:∀ d:ℕ,∃L:ℕ,∀Y≥L,d*(T Y).card≤Y^2)
    (original : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1) :
    ∃c:ℕ,1≤c ∧ ∀K:ℕ,0<K → ∀L:ℕ,∃h≥L,
      let N : ℕ := 2^(2*h)
      2*N<c*((range N).filter (fun n => 18≤n ∧
        (∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i)) ∧
        ∀i<18,n-i∉T (K*((2*N).sqrt+1)))).card := by
  obtain ⟨d,dp,dh⟩ := (prefix_equiv (fun n:ℕ=>18≤n ∧ ∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i))).mp
    (parent_iff_full.mp original)
  refine ⟨2*d,by omega,?_⟩
  intro K kp L
  obtain ⟨L0,hL⟩:=rare_table T sparse 18 d K kp
  obtain ⟨h,above,dense⟩ := dh (max L L0)
  refine ⟨h,(le_max_left _ _).trans above,?_⟩
  let N : ℕ := 2^(2*h)
  let Y := K*((2*N).sqrt+1)
  have hN : h≤N := (Nat.le_of_lt (Nat.lt_two_pow_self (n:=h))).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  let A := (range N).filter (fun n => 18≤n ∧ ∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i))
  let B := (range N).filter (fun n => 18≤n ∧ ∃i<18,n-i∈T Y)
  let G := (range N).filter (fun n => 18≤n ∧
        (∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i)) ∧ ∀i<18,n-i∉T Y)
  have sub : A⊆G∪B := by
    intro n hn
    obtain ⟨nr,lo,full⟩ := mem_filter.mp hn
    by_cases out : ∀i<18,n-i∉T Y
    · apply mem_union_left; simp only [G,mem_filter];exact ⟨nr,lo,full,out⟩
    · push Not at out
      apply mem_union_right; simp only [B,mem_filter];exact ⟨nr,lo,out⟩
  have cost := hL N (((le_max_right _ _).trans above).trans hN)
  change d*B.card≤N at cost
  have add := Nat.mul_le_mul_left d ((card_le_card sub).trans (card_union_le _ _))
  change 2*N<d*A.card at dense
  change 2*N<2*d*G.card
  nlinarith only [cost,dense,add]

end DyadicPrefixes

namespace DyadicPrefixes
open Finset
open scoped Classical

theorem table_avoidance
    (original : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1) :
    ∃c:ℕ,1≤c ∧ ∀K:ℕ,0<K → ∀L:ℕ,∃h≥L,
      let N : ℕ := 2^(2*h)
      let Y : ℕ := K*((2*N).sqrt+1)
      2*N<c*((range N).filter (fun n => 18≤n ∧
        (∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i)) ∧
        ∀i<18,n-i∉((Ioc 0 Y) ×ˢ (Ioc 0 Y)).image (fun uv:ℕ×ℕ=>uv.1*uv.2))).card :=
  dyadic_avoiding (fun Y=>((Ioc 0 Y) ×ˢ (Ioc 0 Y)).image (fun uv:ℕ×ℕ=>uv.1*uv.2))
    MultiplicationTable.sparse original

/-- Every number between the two square-root thresholds belongs to the excluded table. -/
theorem strict_off_table {N x K : ℕ} (xp:0<x) (xN:x≤N) (kp:0<K)
    (full : ∀p:ℕ,p.Prime → p∣x → p^2≤2*x)
    (out : x∉((Ioc 0 (K*((2*N).sqrt+1))) ×ˢ (Ioc 0 (K*((2*N).sqrt+1)))).image
      (fun uv:ℕ×ℕ=>uv.1*uv.2)) : ∀p:ℕ,p.Prime → p∣x → p^2≤x := by
  intro p pp dvd
  by_contra! bad
  obtain ⟨z,eq⟩ := dvd
  have big := full p pp ⟨z,eq⟩
  have pl := Nat.le_sqrt'.mpr (big.trans (Nat.mul_le_mul_left 2 xN))
  have zl : z<p := by
    by_contra! opp
    have bound := Nat.mul_le_mul_left p opp
    rw [pow_two] at bad
    omega
  have zp : 0<z := by by_contra! h;rw [show z=0 by omega,mul_zero] at eq; omega
  have cap : p≤K*((2*N).sqrt+1) :=
    (pl.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ kp)
  apply out
  exact mem_image.mpr ⟨(p,z),mem_product.mpr ⟨mem_Ioc.mpr ⟨pp.pos,cap⟩,
    mem_Ioc.mpr ⟨zp,zl.le.trans cap⟩⟩,eq.symm⟩

theorem table_avoidance_strict
    (original : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1) :
    ∃c:ℕ,1≤c ∧ ∀K:ℕ,0<K → ∀L:ℕ,∃h≥L,
      let N : ℕ := 2^(2*h)
      let Y : ℕ := K*((2*N).sqrt+1)
      2*N<c*((range N).filter (fun n => 18≤n ∧
        (∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤n-i) ∧
        ∀i<18,n-i∉((Ioc 0 Y) ×ˢ (Ioc 0 Y)).image (fun uv:ℕ×ℕ=>uv.1*uv.2))).card := by
  obtain ⟨c,cp,h⟩ := table_avoidance original
  refine ⟨c,cp,?_⟩
  intro K kp L
  obtain ⟨j,above,rich⟩ := h K kp L
  refine ⟨j,above,rich.trans_le (Nat.mul_le_mul_left c (card_le_card ?_))⟩
  intro n hn
  simp only [mem_filter,mem_range] at hn ⊢
  obtain ⟨nN,low,full,out⟩ := hn
  refine ⟨nN,low,?_,out⟩
  intro i small
  exact strict_off_table (by omega : 0<n-i) ((Nat.sub_le n i).trans nN.le) kp (full i small) (out i small)

theorem dyadic_to_parent
    (dense : ∃c:ℕ,1≤c ∧ ∀L:ℕ,∃h≥L,2*2^(2*h)<c*((range (2^(2*h))).filter
      (fun n=>18≤n ∧ ∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i))).card) :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1 :=
  parent_iff_full.mpr ((prefix_equiv (fun n:ℕ=>18≤n ∧ ∀i<18,∀p:ℕ,p.Prime → p∣n-i →
    p^2≤2*(n-i))).mpr dense)

end DyadicPrefixes

namespace ThreeFactors
open Finset
open scoped Classical

/-- Pack a product below the next square into three bounded factors. -/
theorem pack (Y x : ℕ) (hy : 0 < Y) (hx : 0 < x) (ht : x < (Y+1)^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ Y) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ a≤Y ∧ b≤Y ∧ c≤Y ∧ a*b*c=x := by
  revert hx ht hs
  induction x using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _ _
    exact ⟨1,1,1,by decide,by decide,by decide,hy,hy,hy,by decide⟩
  | prime_mul p x hp ih =>
    intro hx ht hs
    have xp : 0<x := Nat.pos_of_mul_pos_left hx
    have le : x≤p*x := Nat.le_mul_of_pos_left _ hp.pos
    obtain ⟨a,b,c,ap,bp,cp,ay,by',cy,h⟩ := ih xp (lt_of_le_of_lt le ht)
      (fun q hq hqx => hs q hq (dvd_trans hqx (dvd_mul_left _ _)))
    have py := hs p hp (dvd_mul_right _ _)
    by_cases pa : p*a ≤ Y
    · exact ⟨p*a,b,c,Nat.mul_pos hp.pos ap,bp,cp,pa,by',cy,by rw [←h]; ring⟩
    · have bc : b*c ≤ Y := by
        by_contra! no
        have m := Nat.mul_le_mul (show Y+1 ≤ p*a by omega) (show Y+1 ≤ b*c by omega)
        rw [←h] at ht
        rw [pow_two] at ht
        have same : p*a*(b*c)=p*(a*b*c) := by ring
        omega
      exact ⟨p,a,b*c,hp.pos,ap,Nat.mul_pos bp cp,py,ay,bc,by rw [←h]; ring⟩

/-- Primes of a product are bounded by its three positive factors. -/
theorem unpack {a b c Y x : ℕ} (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (ay : a≤Y) (by' : b≤Y) (cy : c≤Y) (eq : a*b*c=x) :
    ∀ p : ℕ, p.Prime → p ∣ x → p≤Y := by
  intro p hp hd
  rw [←eq] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact (Nat.le_of_dvd ap h).trans ay
    · exact (Nat.le_of_dvd bp h).trans by'
  · exact (Nat.le_of_dvd cp h).trans cy

/-- Outside a square multiplication table all three complementary products are large. -/
theorem pair_large {a b c Y K : ℕ} (ck : 0<c) (cy : c≤Y) (kp : 0<K) (ap : 0<a) (bp : 0<b)
    (out : a*b*c ∉ ((Ioc 0 (K*Y)) ×ˢ (Ioc 0 (K*Y))).image (fun t : ℕ×ℕ => t.1*t.2)) :
    K*Y < a*b := by
  by_contra! h
  apply out
  exact mem_image.mpr ⟨(a*b,c),mem_product.mpr
    ⟨mem_Ioc.mpr ⟨Nat.mul_pos ap bp,h⟩,mem_Ioc.mpr ⟨ck,cy.trans (Nat.le_mul_of_pos_left _ kp)⟩⟩,rfl⟩

/-- At a square scale every factor and complementary product avoids both boundaries. -/
theorem interior {a b c Y K x : ℕ} (yp : 0<Y) (kp : 0<K)
    (ap : 0<a) (bp : 0<b) (cp : 0<c) (ay : a≤Y) (by' : b≤Y) (cy : c≤Y)
    (hx : a*b*c=x) (xy : x≤Y^2)
    (out : x ∉ ((Ioc 0 (K*Y)) ×ˢ (Ioc 0 (K*Y))).image (fun t : ℕ×ℕ => t.1*t.2)) :
    K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧
      K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a := by
  have rotate : b*c*a=x := by rw [←hx]; ring
  have rotate' : c*a*b=x := by rw [←hx]; ring
  have ab := pair_large cp cy kp ap bp (hx ▸ out)
  have bc := pair_large ap ay kp bp cp (rotate ▸ out)
  have ca := pair_large bp by' kp cp ap (rotate' ▸ out)
  have upper {u v : ℕ} (up : 0<u) (vl : K*Y<v) (eq : v*u=x) : K*u<Y := by
    apply Nat.lt_of_mul_lt_mul_right (a := Y)
    calc
      (K*u)*Y = (K*Y)*u := by ring
      _ < v*u := Nat.mul_lt_mul_of_pos_right vl up
      _ = x := eq
      _ ≤ Y*Y := by simpa [pow_two] using xy
  have au := upper ap bc rotate
  have bu := upper bp ca rotate'
  have cu := upper cp ab hx
  have lower {u v : ℕ} (up : 0<u) (uv : K*Y<u*v) (vu : K*v<Y) : K^2<u := by
    apply Nat.lt_of_mul_lt_mul_right (a := Y)
    calc
      K^2*Y = K*(K*Y) := by ring
      _ < K*(u*v) := Nat.mul_lt_mul_of_pos_left uv kp
      _ = u*(K*v) := by ring
      _ < u*Y := Nat.mul_lt_mul_of_pos_left vu up
  exact ⟨lower ap ab bu,lower bp bc cu,lower cp ca au,au,bu,cu,ab,bc,ca⟩

end ThreeFactors

open Finset

namespace DivisorAnchors

theorem distance_product_general {k m : ℕ} (hk : k ≤ m) :
    (∏ i ∈ (range (m+1)).erase k, (max k i-min k i)) ∣ Nat.factorial m := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  let gap : ℕ → ℕ := fun i => if i = k then 1 else max k i-min k i
  have hk' : k ∈ range (k+l+1) := mem_range.mpr (by omega)
  have hker : (∏ i ∈ (range (k+l+1)).erase k, (max k i - min k i)) =
      ∏ i ∈ range (k+l+1), gap i := by
    rw [← Finset.prod_erase_mul _ _ hk']
    simp only [gap, if_true, mul_one]
    exact prod_congr rfl (fun i hi => (if_neg (mem_erase.mp hi).1).symm)
  have hleft : (∏ i∈range k, gap i) = Nat.factorial k := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hik := mem_range.mp hi
    simp [gap, hik.ne, max_eq_left hik.le, min_eq_right hik.le]
  have hright : (∏ i∈range (l+1), gap (k+i)) = Nat.factorial l := by
    rw [Finset.prod_range_succ', ← Finset.prod_range_add_one_eq_factorial]
    simp only [Nat.add_zero, gap, if_true, mul_one]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [if_neg (by omega), max_eq_right (by omega), min_eq_left (by omega)]
    omega
  rw [hker, show k+l+1 = k+(l+1) by omega, Finset.prod_range_add, hleft, hright]
  exact Nat.factorial_mul_factorial_dvd_factorial_add k l

theorem product_dvd_width_lcm {m : ℕ} {I : Finset ℕ} {d : ℕ → ℕ} {n : ℕ}
    (hI : I ⊆ range (m+1)) (hn : m ≤ n) (hd : ∀ i ∈ I, 0 < d i)
    (hv : ∀ i ∈ I, d i ∣ n-i) :
    (∏ i ∈ I, d i) ∣ Nat.factorial m * I.lcm d := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  have hdz : ∀ i ∈ I, d i ≠ 0 := fun i hi => (hd i hi).ne'
  have hL := Finset.lcm_ne_zero_iff.mpr hdz
  apply (Nat.factorization_prime_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hdz)
    (mul_ne_zero (Nat.factorial_ne_zero m) hL)).mp
  intro p hp
  obtain ⟨k, hk, hmax⟩ := I.exists_max_image (fun i => (d i).factorization p) hne
  have hk18 := Finset.mem_range.mp (hI hk)
  have hpow : (∏ i ∈ I.erase k, p ^ (d i).factorization p) ∣
      ∏ i ∈ I.erase k, (max k i - min k i) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    obtain ⟨_, hm⟩ := Finset.mem_erase.mp hi
    have hi18 := Finset.mem_range.mp (hI hm)
    have hid : p ^ (d i).factorization p ∣ n-i :=
      (Nat.ordProj_dvd (d i) p).trans (hv i hm)
    have hkd : p ^ (d i).factorization p ∣ n-k :=
      ((hp.pow_dvd_iff_le_factorization (hdz k hk)).mpr (hmax i hm)).trans (hv k hk)
    rcases le_total i k with hik | hki
    · rw [max_eq_left hik, min_eq_right hik]
      rw [show k - i = (n-i)-(n-k) by omega]
      exact Nat.dvd_sub hid hkd
    · rw [max_eq_right hki, min_eq_left hki]
      rw [show i - k = (n-k)-(n-i) by omega]
      exact Nat.dvd_sub hkd hid
  have hsub : I.erase k ⊆ (range (m+1)).erase k := by
    intro i hi
    obtain ⟨hik, hiI⟩ := mem_erase.mp hi
    exact mem_erase.mpr ⟨hik, hI hiI⟩
  have hbound := hpow.trans ((Finset.prod_dvd_prod_of_subset _ _
    (fun i => max k i - min k i) hsub).trans (distance_product_general (by omega : k ≤ m)))
  rw [Finset.prod_pow_eq_pow_sum] at hbound
  have hb := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero m)).mp hbound
  have hlk := (Nat.factorization_le_iff_dvd (hdz k hk) hL).mpr (Finset.dvd_lcm hk) p
  rw [Nat.factorization_prod_apply hdz,
    Nat.factorization_mul (Nat.factorial_ne_zero m) hL, Finsupp.add_apply]
  rw [← Finset.sum_erase_add _ _ hk]
  exact Nat.add_le_add hb hlk

theorem lcm_dvd_difference {I : Finset ℕ} {d : ℕ → ℕ} {b n : ℕ}
    (hi : ∀ i ∈ I, i ≤ b) (hb : b ≤ n)
    (vb : ∀ i ∈ I, d i ∣ b-i) (vn : ∀ i ∈ I, d i ∣ n-i) :
    I.lcm d ∣ n-b := by
  apply Finset.lcm_dvd
  intro i hiI
  have hib := hi i hiI
  rw [show n-b = (n-i)-(b-i) by omega]
  exact Nat.dvd_sub (vn i hiI) (vb i hiI)

theorem four_product {d : ℕ → ℕ} {C N : ℕ} (hC : 0 < C) (hN : 216*C^4 ≤ N)
    (hmin : ∀ i < 4, N ≤ C*(d i)^3) : 6*N ≤ ∏ i ∈ range 4, d i := by
  have hp : N^4 ≤ C^4*(∏ i ∈ range 4, d i)^3 := by
    calc
      N^4 = ∏ _ ∈ range 4, N := by simp
      _ ≤ ∏ i ∈ range 4, C*(d i)^3 := by
        apply Finset.prod_le_prod'
        exact fun i hi => hmin i (mem_range.mp hi)
      _ = _ := by rw [Finset.prod_mul_distrib, ← Finset.prod_pow]; simp
  have hcut : C^4 * (6*N)^3 ≤ N^4 := by
    have h := Nat.mul_le_mul_right (N^3) hN
    nlinarith only [h]
  by_contra! h
  have hcube : (∏ i ∈ range 4, d i)^3 < (6*N)^3 := Nat.pow_lt_pow_left h (by decide)
  have hlt := Nat.mul_lt_mul_of_pos_left hcube (Nat.pow_pos hC (n := 4))
  omega

theorem four_anchor_injective {d : ℕ → ℕ} {s n n' N C : ℕ} (hn : s+3 ≤ n)
    (hn' : s+3 ≤ n') (hNn : n < N) (hNn' : n' < N) (hC : 0 < C)
    (hN : 216*C^4 ≤ N) (hmin : ∀ i < 4, N ≤ C*(d i)^3)
    (hv : ∀ i < 4, d i ∣ n-(s+i)) (hv' : ∀ i < 4, d i ∣ n'-(s+i)) : n = n' := by
  wlog hnn : n ≤ n' generalizing n n'
  · exact (this hn' hn hNn' hNn hv' hv (by omega)).symm
  have hd : ∀ i ∈ range 4, 0 < d i := by
    intro i hi
    by_contra! hz
    have he := hmin i (mem_range.mp hi)
    rw [show d i=0 by omega] at he
    simp at he
    omega
  have hvn : ∀ i ∈ range 4, d i ∣ (n-s)-i := fun i hi => by
    rw [Nat.sub_sub]
    exact hv i (mem_range.mp hi)
  have hvn' : ∀ i ∈ range 4, d i ∣ (n'-s)-i := fun i hi => by
    rw [Nat.sub_sub]
    exact hv' i (mem_range.mp hi)
  have hprod := product_dvd_width_lcm (m := 3) (n := n-s) (by exact Finset.Subset.rfl)
    (by omega) hd hvn
  have hL := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i hi => (hd i hi).ne'))
  have he := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos 3) hL) hprod
  have hprod' := four_product hC hN hmin
  norm_num at he
  have hdiff := lcm_dvd_difference (d := d) (b := n-s) (n := n'-s)
    (fun i hi => by have := mem_range.mp hi; omega) (by omega) hvn hvn'
  by_contra hne
  have hh := Nat.le_of_dvd (by omega : 0 < (n'-s)-(n-s)) hdiff
  omega

end DivisorAnchors

namespace BinaryRefinement
open Finset
open scoped Classical

theorem residue_lifts {q r x : ℕ} (hq : 0<q) (hr : r<q) :
    x%q=r ↔ x%(q+q)=r ∨ x%(q+q)=r+q := by
  let u := x%(q+q)
  have um : u%q=x%q := Nat.mod_mod_of_dvd _ (by exact ⟨2,by omega⟩)
  have uh : u<q+q := Nat.mod_lt _ (by omega)
  change x%q=r ↔ u=r ∨ u=r+q
  by_cases sm : u<q
  · rw [Nat.mod_eq_of_lt sm] at um
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q≤u), Nat.mod_eq_of_lt (by omega : u-q<q)] at um
    omega

theorem counts_add (B : Finset ℕ) {j r : ℕ} (hr : r<2^j) :
    (B.filter (fun n => n%2^j=r)).card =
      (B.filter (fun n => n%2^(j+1)=r)).card +
      (B.filter (fun n => n%2^(j+1)=r+2^j)).card := by
  have pos : 0<(2:ℕ)^j := Nat.two_pow_pos _
  rw [show (2:ℕ)^(j+1)=2^j+2^j by rw [pow_succ];omega]
  rw [←card_union_of_disjoint]
  · congr 1
    ext n
    simp only [mem_filter,mem_union,residue_lifts pos hr]
    tauto
  · rw [Finset.disjoint_left]
    intro n hn hn'
    have := (mem_filter.mp hn).2
    have := (mem_filter.mp hn').2
    omega

/-- The three-factor polarization identity has no third-order difference term. -/
theorem binary (a b c A B C : ℤ) :
    4*(a*b*c+A*B*C)-(a+A)*(b+B)*(c+C) =
      (a+A)*(b-B)*(c-C)+(b+B)*(c-C)*(a-A)+(c+C)*(a-A)*(b-B) := by ring

/-- F are the three block masses in each low-bit class; D are the signed high-bit contrasts. -/
theorem increment (F : ℕ→ℕ→ℕ→ℤ) (j : ℕ)
    (split : ∀ k r, r<2^j → F k j r=F k (j+1) r+F k (j+1) (r+2^j)) :
    let D (k r : ℕ) := F k (j+1) r-F k (j+1) (r+2^j)
    4*(∑ r ∈ range (2^(j+1)), F 0 (j+1) r*F 1 (j+1) r*F 2 (j+1) r) -
       (∑ r ∈ range (2^j), F 0 j r*F 1 j r*F 2 j r) =
         ∑ r ∈ range (2^j), (F 0 j r*D 1 r*D 2 r+F 1 j r*D 2 r*D 0 r+F 2 j r*D 0 r*D 1 r) := by
  dsimp only
  rw [show (2:ℕ)^(j+1)=2^j+2^j by rw [pow_succ];omega, sum_range_add]
  simp only [Nat.add_comm (2^j),mul_add, mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  have s := fun k => split k r (mem_range.mp hr)
  rw [s 0,s 1,s 2]
  ring

theorem telescope (M E : ℕ→ℤ) (h : ℕ) (step : ∀ j, 4*M (j+1)-M j=E j) :
    (4:ℤ)^(2*h)*M (2*h) = 4^h*M h + ∑ j ∈ range h, (4:ℤ)^(h+j)*E (h+j) := by
  have add (k : ℕ) : (4:ℤ)^(h+k)*M (h+k) =
      4^h*M h+∑ j ∈ range k, (4:ℤ)^(h+j)*E (h+j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ←add_assoc (4^h*M h), ←ih, ←step, Nat.add_succ, pow_succ]
      ring
  simpa only [two_mul] using add h

theorem finest (A : ℕ→Finset ℕ) (d : ℕ) (bd : ∀ k, A k⊆range (2^d)) :
    let F (k r : ℕ) : ℤ := ((A k).filter (fun n => n%(2^d)=r)).card
    (∑ r ∈ range (2^d), F 0 r*F 1 r*F 2 r) = ((A 0∩A 1∩A 2).card : ℤ) := by
  intro F
  have one (k r : ℕ) : F k r = if r∈A k then 1 else 0 := by
    have e : (A k).filter (fun n => n%(2^d)=r) = (A k).filter (fun n => n=r) := by
      ext n
      simp only [mem_filter]
      constructor <;> rintro ⟨a,b⟩ <;> refine ⟨a,?_⟩
      · rwa [←Nat.mod_eq_of_lt (mem_range.mp (bd _ a))]
      · rwa [Nat.mod_eq_of_lt (mem_range.mp (bd _ a))]
    dsimp only [F]
    rw [e]
    by_cases a : r∈A k <;> simp [a, filter_eq']
  have term (r : ℕ) : F 0 r*F 1 r*F 2 r=if r∈A 0∩A 1∩A 2 then 1 else 0 := by
    rw [one,one,one]
    simp only [mem_inter]
    split_ifs <;> simp_all
  simp_rw [term]
  have sub : A 0∩A 1∩A 2⊆range (2^d) := inter_subset_right.trans (bd _)
  rw [sum_boole,filter_mem_eq_inter,Finset.inter_eq_right.mpr sub]

theorem count_classes (T : Finset ℕ) (q : ℕ) (p : 0<q) :
    T.card=∑ r ∈ range q, (T.filter (fun n => n%q=r)).card :=
  card_eq_sum_card_fiberwise (fun n _ => mem_range.mpr (Nat.mod_lt n p))

/-- A linear-sized intersection forces cubically many triples at the square-root modulus. -/
theorem coarse_lower (A : ℕ→Finset ℕ) (q c : ℕ) (qp : 0<q)
    (dense : 2*q^2<c*(A 0∩A 1∩A 2).card) :
    q^4 < c^3*∑ r ∈ range q, ((A 0).filter (fun n => n%q=r)).card *
       ((A 1).filter (fun n => n%q=r)).card * ((A 2).filter (fun n => n%q=r)).card := by
  let T := A 0∩A 1∩A 2
  let f (k r : ℕ) := ((A k).filter (fun n => n%q=r)).card
  let t (r : ℕ) := (T.filter (fun n => n%q=r)).card
  have le (k r : ℕ) (hk : k≤2) : t r≤f k r := by
    apply card_le_card
    apply filter_subset_filter
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl
    · exact inter_subset_left.trans inter_subset_left
    · exact inter_subset_left.trans inter_subset_right
    · exact inter_subset_right
  have each (r : ℕ) : q^2*(c*t r) ≤ q^3+c^3*(f 0 r*f 1 r*f 2 r) := by
    by_cases sm : c*t r≤q
    · calc
        _ ≤ q^2*q := Nat.mul_le_mul_left _ sm
        _ ≤ _ := by rw [show q^2*q=q^3 by ring]; omega
    · have p := Nat.mul_le_mul (Nat.pow_le_pow_left (show q≤c*t r by omega) 2) (le_refl (c*t r))
      have ts := Nat.mul_le_mul (Nat.mul_le_mul (le 0 r (by decide)) (le 1 r (by decide)))
        (le 2 r (by decide))
      calc
        _ ≤ (c*t r)^2*(c*t r) := p
        _ = c^3*(t r*t r*t r) := by ring
        _ ≤ c^3*(f 0 r*f 1 r*f 2 r) := Nat.mul_le_mul_left _ ts
        _ ≤ _ := by omega
  have bounds := sum_le_sum (s:=range q) (fun r _ => each r)
  simp only [←mul_sum, sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at bounds
  have total := count_classes T q qp
  change T.card=∑ r ∈ range q, t r at total
  rw [←total] at bounds
  change 2*q^2<c*T.card at dense
  change q^4<c^3*∑ r ∈ range q, f 0 r*f 1 r*f 2 r
  have pos := Nat.mul_lt_mul_of_pos_left dense (Nat.pow_pos qp (n:=2))
  nlinarith only [bounds,pos]

theorem coarse_upper (A : ℕ→Finset ℕ) (q : ℕ) (qp : 0<q) (bd : ∀ k, A k⊆range (q*q)) :
    (∑ r ∈ range q, ((A 0).filter (fun n => n%q=r)).card *
       ((A 1).filter (fun n => n%q=r)).card * ((A 2).filter (fun n => n%q=r)).card) ≤ q^4 := by
  have count (k r : ℕ) : ((A k).filter (fun n => n%q=r)).card ≤ q := by
    conv_rhs => rw [←card_range q]
    apply card_le_card_of_injOn (fun n => n/q)
    · intro n hn
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul qp).mpr (mem_range.mp (bd _ (mem_filter.mp hn).1)))
    · intro n hn m hm same
      have en := (mem_filter.mp hn).2
      have em := (mem_filter.mp hm).2
      change n/q=m/q at same
      have a := Nat.mod_add_div n q
      have b := Nat.mod_add_div m q
      rw [en,same] at a
      rw [em] at b
      omega
  calc
    _ ≤ ∑ _r ∈ range q, (q*q*q) := sum_le_sum (fun r _ =>
      Nat.mul_le_mul (Nat.mul_le_mul (count 0 r) (count 1 r)) (count 2 r))
    _ = q^4 := by simp; ring

end BinaryRefinement

namespace BinaryRefinement
open Finset
open scoped Classical

set_option maxHeartbeats 900000 in
theorem criterion (B : ℕ→ℕ→Finset ℕ) (bd : ∀ h k, B h k⊆range (2^(2*h))) :
  let F (h k j r : ℕ) : ℤ := ((B h k).filter (fun n => n%2^j=r)).card
  let M (h j : ℕ) := ∑ r ∈ range (2^j), F h 0 j r*F h 1 j r*F h 2 j r
  let R (c h : ℕ) := ((2:ℤ)^(2*h))^2 < c*M h h
  let D (h k j r : ℕ) := F h k (j+1) r-F h k (j+1) (r+2^j)
  let E (h : ℕ) := ∑ l ∈ range h, let j := h+l
    (4:ℤ)^j * ∑ r ∈ range (2^j), (F h 0 j r*D h 1 j r*D h 2 j r +
      F h 1 j r*D h 2 j r*D h 0 j r + F h 2 j r*D h 0 j r*D h 1 j r)
  (∃ c : ℕ, 0<c ∧ ∀ L : ℕ, ∃ h≥L, 2*(2^(2*h)) < c*(B h 0∩B h 1∩B h 2).card) ↔
  (∃ c : ℕ, 0<c ∧ ∀ L : ℕ, ∃ h≥L, R c h) ∧
  (∃ d : ℕ, 0<d ∧ ∀ c≥d, ∀ L : ℕ, (∃ j≥L, R c j) →
    ∃ h≥L, R c h ∧ -((d:ℤ)-1)*4^h*M h h ≤ d*E h) := by
  intro F M R D E
  let T (h : ℕ) := B h 0∩B h 1∩B h 2
  have top (h : ℕ) : M h (2*h)=(T h).card := finest (B h) (2*h) (bd h)
  have coarse (h c : ℕ) (hd : 2*2^(2*h) < c*(T h).card) : R (c^3) h := by
    have power : (2:ℕ)^(2*h)=(2^h)^2 := by rw [mul_comm 2 h,pow_mul]
    rw [power] at hd
    have lb := coarse_lower (B h) (2^h) c (Nat.two_pow_pos _) hd
    have lb' : ((2:ℤ)^h)^4 < (c:ℤ)^3*M h h := by
      dsimp only [M,F]
      exact_mod_cast lb
    dsimp only [R]
    push_cast
    convert lb' using 1 <;> ring
  have upper (h : ℕ) : M h h≤((2:ℤ)^(2*h))^2 := by
    have power : (2:ℕ)^(2*h)=2^h*2^h := by rw [two_mul,pow_add]
    have g := coarse_upper (B h) (2^h) (Nat.two_pow_pos _) (fun k => power ▸ bd h k)
    have gi : M h h≤((2:ℤ)^h)^4 := by
      dsimp only [M,F]
      exact_mod_cast g
    convert gi using 1 <;> ring
  have mass (h : ℕ) : 4^(2*h)*((T h).card:ℤ)=4^h*M h h+E h := by
    rw [←top]
    let delta (j : ℕ) := ∑ r ∈ range (2^j), (F h 0 j r*D h 1 j r*D h 2 j r +
      F h 1 j r*D h 2 j r*D h 0 j r + F h 2 j r*D h 0 j r*D h 1 j r)
    apply telescope (M h) delta h
    intro j
    apply increment (F h) j
    intro k r hr
    dsimp only [F]
    exact_mod_cast counts_add (B h k) hr
  have pw (h : ℕ) : (4:ℤ)^h=(2:ℤ)^(2*h) := by rw [pow_mul]; norm_num
  constructor
  · rintro ⟨c,cp,freq⟩
    have cp3 : 0<c^3 := Nat.pow_pos cp
    refine ⟨⟨c^3,cp3,?_⟩,⟨max (c^3) c,by omega,?_⟩⟩
    · intro L
      obtain ⟨h,hl,hd⟩ := freq L
      exact ⟨h,hl,coarse h c hd⟩
    · intro e he L _
      obtain ⟨h,hl,hc⟩ := freq L
      have R3 := coarse h c hc
      have mm : 0≤M h h := sum_nonneg (fun r _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      have dd : c^3≤e := (Nat.le_max_left _ _).trans he
      have gain : ((c^3:ℕ):ℤ)*M h h≤(e:ℤ)*M h h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast dd) mm
      refine ⟨h,hl,R3.trans_le gain,?_⟩
      let d := max (c^3) c
      have hd : 2*((2:ℤ)^(2*h))<(d:ℤ)*((T h).card:ℤ) := by
        have ha := hc.trans_le (Nat.mul_le_mul_right _ (Nat.le_max_right (c^3) c))
        exact_mod_cast ha
      have m := mass h
      have u := upper h
      have a : (4:ℤ)^(2*h)=(4^h)^2 := by rw [mul_comm 2 h,pow_mul]
      rw [a,pw] at m
      have q : 0<(2:ℤ)^(2*h) := by positivity
      have sc := mul_lt_mul_of_pos_left hd (sq_pos_of_pos q)
      have su := mul_le_mul_of_nonneg_left u q.le
      have m' := congrArg (fun z : ℤ => (d:ℤ)*z) m
      change -((d:ℤ)-1)*4^h*M h h ≤ (d:ℤ)*E h
      rw [pw]
      nlinarith only [m',sc,su, sq_pos_of_pos q, mul_pos (sq_pos_of_pos q) q]
  · rintro ⟨⟨c,cp,freq⟩,⟨d,dp,cancel⟩⟩
    let e := max c d
    have ep : 0<e := lt_of_lt_of_le cp (Nat.le_max_left _ _)
    refine ⟨2*(e*d),by positivity,?_⟩
    intro L
    obtain ⟨j,jl,rj⟩ := freq L
    have mm : 0≤M j j := sum_nonneg (fun r _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have cmp : (c:ℤ)*M j j≤(e:ℤ)*M j j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_max_left c d)) mm
    obtain ⟨h,hl,rh,eh⟩ := cancel e (le_max_right _ _) L ⟨j,jl,rj.trans_le cmp⟩
    refine ⟨h,hl,?_⟩
    change 2*(2^(2*h))<2*(e*d)*(T h).card
    have m := mass h
    have a : (4:ℤ)^(2*h)=(4^h)^2 := by rw [mul_comm 2 h,pow_mul]
    rw [a,pw] at m
    rw [pw] at eh
    change ((2:ℤ)^(2*h))^2 < (e:ℤ)*M h h at rh
    have q : 0<(2:ℤ)^(2*h) := by positivity
    have scaled := mul_lt_mul_of_pos_left rh q
    have mult := mul_le_mul_of_nonneg_left eh (show 0≤(e:ℤ) by positivity)
    have m' := congrArg (fun z : ℤ => (e:ℤ)*(d:ℤ)*z) m
    have win : ((2:ℤ)^(2*h))^2*((2:ℤ)^(2*h)) <
        ((2:ℤ)^(2*h))^2*((e:ℤ)*(d:ℤ)*((T h).card:ℤ)) := by nlinarith only [scaled,mult,m']
    have result := (mul_lt_mul_iff_right₀ (sq_pos_of_pos q)).mp win
    rw [mul_assoc 2 (e*d)]
    exact_mod_cast (mul_lt_mul_of_pos_left result (by norm_num : (0:ℤ)<2))

end BinaryRefinement

namespace FactorBlocks
open Finset
open scoped Classical

private theorem split_interior {N x K : ℕ} (kp : 0<K) (xp : 0<x) (xn : x≤N)
    (full : ∀p:ℕ,p.Prime → p∣x → p^2 ≤ 2*x)
    (avoid : x ∉ ((Ioc 0 (K*((2*N).sqrt+1))) ×ˢ (Ioc 0 (K*((2*N).sqrt+1)))).image
      (fun z : ℕ×ℕ => z.1*z.2)) :
    let Y := (2*N).sqrt+1
    ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
      K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧
      K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a := by
  intro Y
  let Z := (2*x).sqrt
  have zp : 0<Z := Nat.sqrt_pos.mpr (by omega)
  have sq : x<(Z+1)^2 := (show x≤2*x by omega).trans_lt (Nat.lt_succ_sqrt' (2*x))
  obtain ⟨a,b,c,ap,bp,cp,az,bz,cz,eq⟩ := ThreeFactors.pack Z x zp xp sq
    (fun p hp hd => Nat.le_sqrt'.mpr (full p hp hd))
  have zy : Z≤Y := (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 xn)).trans (Nat.le_succ _)
  have xy : x≤Y^2 := (show x≤2*N by omega).trans (Nat.lt_succ_sqrt' (2*N)).le
  have bounds := ThreeFactors.interior (by dsimp [Y]; omega : 0<Y) kp ap bp cp
    (az.trans zy) (bz.trans zy) (cz.trans zy) eq xy avoid
  exact ⟨a,b,c,eq,Nat.le_sqrt'.mp az,Nat.le_sqrt'.mp bz,Nat.le_sqrt'.mp cz,bounds⟩

theorem forward (original : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1) (K : ℕ) (hK : 0<K) :
    let B (h k : ℕ) := (range (2^(2*h))).filter (fun n => 18≤n ∧ ∀ i<6,
        let x := n-(6*k+i)
        let Y := Nat.sqrt (2*2^(2*h))+1
        ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
          K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
    ∃c:ℕ,0<c ∧ ∀L:ℕ,∃h≥L,2*(2^(2*h))<c*(B h 0 ∩ B h 1 ∩ B h 2).card := by
  classical
  intro B
  let T (y:ℕ) := ((Ioc 0 y) ×ˢ (Ioc 0 y)).image (fun z:ℕ×ℕ => z.1*z.2)
  obtain ⟨c,cp,freq⟩ := DyadicPrefixes.dyadic_avoiding T MultiplicationTable.sparse original
  refine ⟨c,cp,?_⟩
  intro L
  obtain ⟨h,hl,dense⟩ := freq K hK L
  let N : ℕ := 2^(2*h)
  let S := (range N).filter (fun n => 18≤n ∧
    (∀i<18,∀p:ℕ,p.Prime → p∣n-i → p^2≤2*(n-i)) ∧
    ∀i<18,n-i∉T (K*((2*N).sqrt+1)))
  change 2*N<c*S.card at dense
  refine ⟨h,hl,dense.trans_le (Nat.mul_le_mul_left c (card_le_card ?_))⟩
  intro n hn
  obtain ⟨nr,lo,full,avoid⟩ := mem_filter.mp hn
  have each (k:ℕ) (kh:k≤2) : n∈B h k := by
    apply mem_filter.mpr
    refine ⟨nr,lo,?_⟩
    intro i ih
    have j18 : 6*k+i<18 := by omega
    exact split_interior hK (by omega : 0<n-(6*k+i))
      ((Nat.sub_le _ _).trans (mem_range.mp nr).le) (full _ j18) (avoid _ j18)
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨each 0 (by decide),each 1 (by decide)⟩,each 2 (by decide)⟩

theorem reverse (K : ℕ) (hK : 0<K) :
    (let B (h k : ℕ) := (range (2^(2*h))).filter (fun n => 18≤n ∧ ∀ i<6,
        let x := n-(6*k+i)
        let Y := Nat.sqrt (2*2^(2*h))+1
        ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
          K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
    ∃c:ℕ,0<c ∧ ∀L:ℕ,∃h≥L,2*(2^(2*h))<c*(B h 0 ∩ B h 1 ∩ B h 2).card) → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro src
  let B (h k : ℕ) := (range (2^(2*h))).filter (fun n => 18≤n ∧ ∀ i<6,
      let x := n-(6*k+i)
      let Y := Nat.sqrt (2*2^(2*h))+1
      ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
        K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
  change ∃c:ℕ,0<c ∧ ∀L:ℕ,∃h≥L,2*(2^(2*h))<c*(B h 0 ∩ B h 1 ∩ B h 2).card at src

  obtain ⟨c,cp,freq⟩:=src
  refine ⟨c,cp,?_⟩
  intro L
  obtain ⟨h,hl,dense⟩:=freq L
  let N : ℕ := 2^(2*h)
  have hn : h≤N := (Nat.le_of_lt (Nat.lt_two_pow_self (n:=h))).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  refine ⟨N,hl.trans hn,dense.trans_le (Nat.mul_le_mul_left c (card_le_card ?_))⟩
  intro n hyp
  obtain ⟨left,n2⟩ := mem_inter.mp hyp
  obtain ⟨n0,n1⟩ := mem_inter.mp left
  have nr := (mem_filter.mp n0).1
  have lo := (mem_filter.mp n0).2.1
  refine mem_filter.mpr ⟨nr,lo,?_⟩
  intro i hi p pp _ _ pd
  have block : n∈B h (i/6) := by
    rcases (show i/6=0 ∨ i/6=1 ∨ i/6=2 by omega) with z|z|z
    · rw[z];exact n0
    · rw[z];exact n1
    · rw[z];exact n2
  have row := (mem_filter.mp block).2.2 (i%6) (Nat.mod_lt _ (by decide : 0<6))
  dsimp only at row
  rw [Nat.div_add_mod] at row
  obtain ⟨a,b,d,eq,az,bz,dz,ak,bk,dk,_⟩ := row
  have cap := ThreeFactors.unpack (by omega :0<a) (by omega :0<b) (by omega :0<d)
    (Nat.le_sqrt'.mpr az) (Nat.le_sqrt'.mpr bz) (Nat.le_sqrt'.mpr dz) eq p pp pd
  exact (Nat.le_sqrt'.mp cap).trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))

end FactorBlocks

open Finset
open scoped Classical

/-- Count triples of independently selected six-shift endpoints sharing their low h bits. -/
def H1 : Prop :=
  ∀ K : ℕ, 0<K →
  let B (h k : ℕ) := (range (2^(2*h))).filter (fun n => 18≤n ∧ ∀ i<6,
    let x := n-(6*k+i)
    let Y := Nat.sqrt (2*2^(2*h))+1
    ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
      K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
  let F (h k j r : ℕ) : ℤ := ((B h k).filter (fun n => n%2^j=r)).card
  let M (h j : ℕ) := ∑ r ∈ range (2^j), F h 0 j r*F h 1 j r*F h 2 j r
  let R (c h : ℕ) := ((2:ℤ)^(2*h))^2 < c*M h h
  ∃ c : ℕ, 0<c ∧ ∀ L : ℕ, ∃ h≥L, R c h

/-- A one-sided sum of the pairwise differences between the two lifts of each low-bit class. -/
def H2 : Prop :=
  ∀ K : ℕ, 0<K →
  let B (h k : ℕ) := (range (2^(2*h))).filter (fun n => 18≤n ∧ ∀ i<6,
    let x := n-(6*k+i)
    let Y := Nat.sqrt (2*2^(2*h))+1
    ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
      K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
  let F (h k j r : ℕ) : ℤ := ((B h k).filter (fun n => n%2^j=r)).card
  let M (h j : ℕ) := ∑ r ∈ range (2^j), F h 0 j r*F h 1 j r*F h 2 j r
  let R (c h : ℕ) := ((2:ℤ)^(2*h))^2 < c*M h h
  let D (h k j r : ℕ) := F h k (j+1) r-F h k (j+1) (r+2^j)
  let E (h : ℕ) := ∑ l ∈ range h, let j := h+l
    (4:ℤ)^j * ∑ r ∈ range (2^j), (F h 0 j r*D h 1 j r*D h 2 j r +
      F h 1 j r*D h 2 j r*D h 0 j r + F h 2 j r*D h 0 j r*D h 1 j r)
  ∃ d : ℕ, 0<d ∧ ∀ c≥d, ∀ L : ℕ, (∃ j≥L, R c j) →
    ∃ h≥L, R c h ∧ -((d:ℤ)-1)*4^h*M h h ≤ d*E h

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1 := by
  intro horizontal vertical
  let K : ℕ := 1
  let B (h k : ℕ) := (range (2^(2*h))).filter (fun n => 18≤n ∧ ∀ i<6,
      let x := n-(6*k+i)
      let Y := Nat.sqrt (2*2^(2*h))+1
      ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
        K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
  have bd (h k : ℕ) : B h k ⊆ range (2^(2*h)) := filter_subset _ _
  exact FactorBlocks.reverse K (by decide) ((BinaryRefinement.criterion B bd).mpr
    ⟨horizontal K (by decide), vertical K (by decide)⟩)

/-- The same witnesses work at every fixed factor margin; upper density suffices. -/
theorem necessary (original : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1) : H1 ∧ H2 := by
  constructor <;> intro K kp
  all_goals
    let B (h k : ℕ) := (range (2^(2*h))).filter (fun n => 18≤n ∧ ∀ i<6,
        let x := n-(6*k+i)
        let Y := Nat.sqrt (2*2^(2*h))+1
        ∃ a b c : ℕ, a*b*c=x ∧ a^2≤2*x ∧ b^2≤2*x ∧ c^2≤2*x ∧
          K^2<a ∧ K^2<b ∧ K^2<c ∧ K*a<Y ∧ K*b<Y ∧ K*c<Y ∧ K*Y<a*b ∧ K*Y<b*c ∧ K*Y<c*a)
    have bd (h k : ℕ) : B h k ⊆ range (2^(2*h)) := filter_subset _ _
    have side := (BinaryRefinement.criterion B bd).mp (FactorBlocks.forward original K kp)
    first | exact side.1 | exact side.2


end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R1
