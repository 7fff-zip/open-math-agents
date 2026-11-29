import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib
/-! Odd valuations at the repeated primes congruent to two modulo three define a finite
incidence matrix. Saturation at 3 by 5 and at 5 by 19 isolates the small odd targets.
All remaining column sums are even, while the binary row has odd mass wholly above
every threshold up to its order bound. A threshold crossing either reaches a
nonseed source congruent to 7 modulo 12, or one odd component supplies distinct
repeated primes on opposite sides. An empty interval among 45 disjoint multiplicative
intervals yields an exponential separation in the second case.

Credit: @perturbedmuffin. The signed-factorization and parity-counting argument
builds on PR #76159. The direct donor and seed-order arguments are from the parent
PR #43217 and desk notes #227638 and #237640. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1
open Finset


theorem mod_three {m : ℕ} (hn : m ≠ 0) (h3 : ¬ 3 ∣ m) (T : Finset ℕ)
    (rad : ∀ p, p.Prime → p ∣ m → (p ∈ T ↔ p%3=2)) :
    (m : ZMod 3) = (-1)^(∑ p ∈ T, m.factorization p) := by
  induction m using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p hp =>
    have H := rad p hp dvd_rfl
    have pn := Nat.mod_lt p (by decide : 0<3)
    have h0 : p%3 ≠ 0 := fun e => h3 (Nat.dvd_of_mod_eq_zero e)
    rw [hp.factorization]
    by_cases hm : p ∈ T
    · have hval := H.mp hm
      have cast := (ZMod.natCast_eq_natCast_iff p 2 3).mpr (show p ≡ 2 [MOD 3] from hval)
      simp [Finsupp.single_apply,hm,cast]
      decide
    · have hval : p%3=1 := by have := H.not.mp hm; omega
      have cast := (ZMod.natCast_eq_natCast_iff p 1 3).mpr (show p ≡ 1 [MOD 3] from hval)
      simp [Finsupp.single_apply,hm,cast]
  | mul x y ix iy =>
    have dx : x ∣ x*y := dvd_mul_right .. 
    have dy : y ∣ x*y := dvd_mul_left .. 
    rw [Nat.cast_mul,ix (left_ne_zero_of_mul hn) (fun d => h3 (d.trans dx))
      (fun p hp d => rad p hp (d.trans dx)),
      iy (right_ne_zero_of_mul hn) (fun d => h3 (d.trans dy)) (fun p hp d => rad p hp (d.trans dy)),
      Nat.factorization_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
    simp only [Finsupp.add_apply,sum_add_distrib,pow_add]

theorem odd_mass {m : ℕ} (hm : m%3=2) (T : Finset ℕ)
    (rad : ∀ p, p.Prime → p ∣ m → (p ∈ T ↔ p%3=2)) :
    Odd (∑ p ∈ T, m.factorization p) := by
  have h3 : ¬3 ∣ m := fun d => by have := Nat.mod_eq_zero_of_dvd d; omega
  have h := mod_three (by omega : m ≠ 0) h3 T rad
  by_contra hh
  rw [(Nat.not_odd_iff_even.mp hh).neg_one_pow] at h
  have hc := (ZMod.natCast_eq_natCast_iff m 1 3).mp (by simpa using h)
  change m%3=1 at hc
  omega

/-- Every cut receiving odd binary mass has an odd-mass nonbinary source. -/
theorem odd_cut {I : Finset ℕ} {b : ℕ} (ib : b∈I) (V : Finset ℕ) (M : ℕ → ℕ → ℕ)
    (target : ∀ p ∈ V, Even (∑ q ∈ I, M q p)) (start : Odd (∑ p ∈ V, M b p)) :
    ∃ q ∈ I.erase b, Odd (∑ p ∈ V, M q p) := by
  by_contra! h
  have tail := Finset.even_sum (s:=I.erase b) (f:=fun q => ∑ p ∈ V, M q p)
    (fun q hq => Nat.not_odd_iff_even.mp (h q hq))
  have full := Finset.even_sum (f:=fun p => ∑ q ∈ I, M q p) target
  rw [sum_comm,←add_sum_erase _ _ ib] at full
  exact (Nat.not_even_iff_odd.mpr start) ((Nat.even_add.mp full).mpr tail)

/-- A cut with odd row mass either has odd total row mass or meets an odd entry outside the cut. -/
theorem cut_or_cross {U V : Finset ℕ} (sub : V ⊆ U) (f : ℕ → ℕ)
    (inside : Odd (∑ p ∈ V, f p)) :
    Odd (∑ p ∈ U, f p) ∨ (Even (∑ p ∈ U, f p) ∧ ∃ r ∈ U \ V, Odd (f r)) := by
  by_cases full : Odd (∑ p ∈ U, f p)
  · exact Or.inl full
  refine Or.inr ⟨Nat.not_odd_iff_even.mp full,?_⟩
  by_contra! ext
  have even := Finset.even_sum (f:=f) (fun r hr => Nat.not_odd_iff_even.mp (ext r hr))
  apply full
  rw [←sum_sdiff sub]
  exact Even.add_odd even inside

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2 
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.FermatFour
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.DonorBalance
theorem column {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r≠2) :
    ∑ p∈n.primeFactors, (p^n.factorization p+1).factorization r = n.factorization r := by
  have h := congrArg (fun a : ℕ => a.factorization r) (prod_eq_two_mul hn)
  change (∏ p∈n.primeFactors, (1+p^n.factorization p)).factorization r = (2*n).factorization r at h
  rw [Nat.factorization_prod_apply (fun _ _ => by omega), Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.prime_two.factorization, Finsupp.single_eq_of_ne hr,zero_add] at h
  simpa only [Nat.add_comm 1] using h

theorem terminal_residue {q e : ℕ} (qo : Odd q) (q3 : q%3=1 ∨ q%3=2)
    (one : q^e%3=1) (row : Even ((q^e+1).factorization 2)) :
    Odd e ∧ q%12=7 ∧ 4 ∣ q^e+1 := by
  have even := (qo.pow (n:=e)).add_one
  have lo := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) (even_iff_two_dvd.mp even)
  change 0 < (q^e+1).factorization 2 at lo
  have sq := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (q^e))).mpr
    (show 2≤(q^e+1).factorization 2 by have := Nat.even_iff.mp row; omega)
  change 4 ∣ q^e+1 at sq
  have eq := Nat.mod_eq_zero_of_dvd sq
  have qm : q%4=1 ∨ q%4=3 := by have := Nat.odd_iff.mp qo; omega
  have q4 : q%4=3 := qm.resolve_left (fun u => by have h : q^e%4=1 := by rw [Nat.pow_mod,u]; simp
                                                  omega)
  have ee : Odd e := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    have H : q^e%4=1 := by
      rw [hk,←two_mul,pow_mul,Nat.pow_mod (q^2),show q^2%4=1 by rw [Nat.pow_mod,q4]]
      simp
    omega
  have ne : q%3≠2 := by
    intro two
    have h : (q : ZMod 3)=-1 := by rw [←ZMod.natCast_mod q 3,two]; decide
    have heq : (q:ZMod 3)^e=1 := by
      have natcast := (ZMod.natCast_eq_natCast_iff (q^e) 1 3).mpr one
      simpa using natcast
    rw [h,ee.neg_one_pow] at heq
    exact (by decide : (-1:ZMod 3)≠1) heq
  exact ⟨ee,by have := q3.resolve_right ne; omega,sq⟩

theorem threshold {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (zlo : 2100≤z) (least : ∀ p∈S, z≤p)
    (d5 : 5∣n) (d19 : 19∣n) (ha16 : 16∣padicValNat 2 n) (ha : 0<padicValNat 2 n)
    (cutoff : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (ev : ∀ p∈S, p%3=2 → Even (n.factorization p))
    (X : ℕ) (hX : X ≤ 2^(padicValNat 2 (padicValNat 2 n)+1)) :
    let M (q : ℕ) := q^n.factorization q+1
    let U := S.filter (fun r => r%3=2)
    ∃ q∈n.primeFactors, 2100≤q ∧ ∃ r∈U, X≤r ∧ Odd ((M q).factorization r) ∧
      ((Odd (n.factorization q) ∧ q%12=7 ∧ Even ((M q).factorization 2) ∧
        ¬ q ∣ 2^padicValNat 2 n+1 ∧ 4*r ≤ M q) ∨
       (Odd ((M q).factorization 2) ∧ ∃ s∈U, s<X ∧ Odd ((M q).factorization s) ∧ 2*s*r ≤ M q)) := by
  classical
  let M (q : ℕ) := q^n.factorization q+1
  let U := S.filter (fun r => r%3=2)
  let V := U.filter (fun r => X≤r)
  have nosq {p} (pr : Nat.Prime p) (ne : p≠2) (sm : p<2100) : ¬p^2∣n :=
    fun d => (not_le_of_gt sm) (zlo.trans (least p ((spec p).mpr ⟨pr,ne,d⟩)))
  have simple {p} (pr : Nat.Prime p) (pn : p∣n) (ne : p≠2) (sm : p<2100) : n.factorization p=1 := by
    have h := pr.factorization_pos_of_dvd hn.2.ne' pn
    have no := (pr.pow_dvd_iff_le_factorization hn.2.ne').not.mp (nosq pr ne sm)
    omega
  have mem {p} (pp : Nat.Prime p) (pn : p∣n) := Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩
  have e5 := simple (by decide : Nat.Prime 5) d5 (by decide) (by decide)
  have e19 := simple (by decide : Nat.Prime 19) d19 (by decide) (by decide)
  have hit3 : 3∣M 5 := by simp [M,e5]
  have hit5 : 5∣M 19 := by norm_num [M,e19]
  have uniq3 {q} (qm : q∈n.primeFactors) (hit : 3∣M q) : q=5 :=
    unique_source hn (by decide) (nosq (by decide) (by decide) (by decide)) qm (mem (by decide) d5) hit hit3
  have uniq5 {q} (qm : q∈n.primeFactors) (hit : 5∣M q) : q=19 :=
    unique_source hn (by decide) (nosq (by decide) (by decide) (by decide)) qm (mem (by decide) d19) hit hit5
  have limit {r} (rm : r∈U) : 2100≤r := zlo.trans (least r (mem_filter.mp rm).1)
  have recvg {q p} (qm : q∈n.primeFactors) (qne : q≠19) (hp : p.Prime) (oddp : p≠2)
      (pd : p∣M q) (p3 : p%3=2) : p∈U := by
    have pn := factor_hits hn qm hp oddp pd
    have p5 : p≠5 := fun h => qne (uniq5 qm (h ▸ pd))
    have sq := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.FermatFour.repeats
      hn (by decide : Odd (3:ℕ)) (nosq (by decide) (by decide) (by decide)) (mem (by decide) d5) hit3 hp pn p5
      (show 3∣p+1 by omega)
    exact mem_filter.mpr ⟨(spec p).mpr ⟨hp,oddp,sq⟩,p3⟩
  have dm : 2∈n.primeFactors := mem Nat.prime_two (dvd_of_one_le_padicValNat ha)
  have er := Nat.factorization_def n Nat.prime_two
  have bs : M 2=2^padicValNat 2 n+1 := by simp [M,er]
  have seedOdd : Odd (M 2) := by rw [bs]; exact ((by decide : Even (2:ℕ)).pow_of_ne_zero ha.ne').add_one
  have b3 : M 2%3=2 := by
    obtain ⟨k,hk⟩ := (by decide : 2∣16).trans ha16
    rw [bs,hk,pow_mul]
    have b : (2^2)^k%3=1 := by rw [Nat.pow_mod]; norm_num
    omega
  have high {p} (hp : Nat.Prime p) (hd : p∣M 2) : X≤p := by
    have p2 : p≠2 := fun h => seedOdd.not_two_dvd_nat (h ▸ hd)
    have d := order_dvd hp (lt_of_le_of_ne hp.two_le (Ne.symm p2)) (k:=padicValNat 2 (padicValNat 2 n))
      pow_padicValNat_dvd (bs ▸ hd)
    exact hX.trans ((Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) d).trans (Nat.sub_le ..))
  have start := odd_mass b3 V (fun p hp hd => by
    constructor
    · exact fun m => (mem_filter.mp (mem_filter.mp m).1).2
    · exact fun p3 => mem_filter.mpr ⟨recvg dm (by decide) hp (fun e => seedOdd.not_two_dvd_nat (e ▸ hd)) hd p3,high hp hd⟩)
  have balanced (p) (ip : p∈V) : Even (∑ q∈n.primeFactors, (M q).factorization p) := by
    have up := (mem_filter.mp ip).1
    rw [show (∑ q∈n.primeFactors, (M q).factorization p)=n.factorization p from column hn (by have := limit up; omega)]
    exact ev p (mem_filter.mp up).1 (mem_filter.mp up).2
  obtain ⟨q,hq,inside⟩ := odd_cut dm V _ balanced start
  obtain ⟨q2,qm⟩ := mem_erase.mp hq
  have qp := Nat.prime_of_mem_primeFactors qm
  have qn := Nat.dvd_of_mem_primeFactors qm
  have some_r : ∃ r∈V, Odd ((M q).factorization r) := by
    by_contra! h
    exact (Nat.not_even_iff_odd.mpr inside) (Finset.even_sum _ (fun r hr => Nat.not_odd_iff_even.mp (h r hr)))
  obtain ⟨r,rv,ro⟩ := some_r
  obtain ⟨ru,xr⟩ := mem_filter.mp rv
  have rp := ((spec r).mp (mem_filter.mp ru).1).1
  have rd := Nat.dvd_of_factorization_pos ro.pos.ne'
  have big : 2100≤q := by
    by_contra! small
    have c := cutoff q qp qn small
    have eq := simple qp qn q2 small
    have le := Nat.le_of_dvd (by dsimp [M]; positivity : 0<M q) rd
    dsimp [M] at le
    rw [eq,pow_one] at le
    have := limit ru
    omega
  refine ⟨q,qm,big,r,ru,xr,ro,?_⟩
  have q3ne : ¬3∣q := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d; omega
  have qres : q%3=1 ∨ q%3=2 := by omega
  have nz : ¬3∣q^n.factorization q := fun d => q3ne (Nat.prime_three.dvd_of_dvd_pow d)
  have q3 : q^n.factorization q%3=1 := by
    have h0 : ¬3∣M q := fun d => by have := uniq3 qm d; omega
    dsimp [M] at h0
    omega
  have all := odd_mass (show M q%3=2 by dsimp [M]; omega) (insert 2 U) (fun p hp pd => by
    constructor
    · intro pp
      rcases mem_insert.mp pp with rfl|iu
      · decide
      · exact (mem_filter.mp iu).2
    · intro p3
      by_cases p2 : p=2
      · simp [p2]
      · exact mem_insert_of_mem (recvg qm (by omega) hp p2 pd p3))
  have h2u : 2∉U := fun m => by have := limit m; omega
  rw [sum_insert h2u,Nat.odd_add'] at all
  rcases cut_or_cross (filter_subset _ _ : V ⊆ U) (fun s => (M q).factorization s) inside with heavy|⟨light,s,sm,so⟩
  · left
    have two := all.mp heavy
    obtain ⟨oe,mod12,four⟩ := terminal_residue (qp.odd_of_ne_two q2) qres q3 two
    have nonseed : ¬ q ∣ M 2 := by
      intro seed
      have d := order_dvd qp (lt_of_le_of_ne qp.two_le (Ne.symm q2)) (k:=2) ((by decide : 2^2∣16).trans ha16) (bs ▸ seed)
      omega
    have cop : Nat.Coprime 4 r := by
      have h := Nat.prime_two.coprime_iff_not_dvd.mpr (rp.odd_of_ne_two (by have := limit ru; omega)).not_two_dvd_nat
      exact h.pow_left 2
    exact ⟨oe,mod12,two,bs ▸ nonseed,Nat.le_of_dvd (by dsimp [M]; positivity) (cop.mul_dvd_of_dvd_of_dvd four rd)⟩
  · right
    refine ⟨Nat.not_even_iff_odd.mp (fun e => (Nat.not_odd_iff_even.mpr light) (all.mpr e)),?_⟩
    obtain ⟨su,sv⟩ := mem_sdiff.mp sm
    have sx : s<X := by by_contra! h; exact sv (mem_filter.mpr ⟨su,h⟩)
    have sp := ((spec s).mp (mem_filter.mp su).1).1
    have sd := Nat.dvd_of_factorization_pos so.pos.ne'
    have sr := (Nat.coprime_primes sp rp).mpr (show s≠r by omega)
    have s2 := Nat.prime_two.coprime_iff_not_dvd.mpr (sp.odd_of_ne_two (by have := limit su; omega)).not_two_dvd_nat
    have r2 := Nat.prime_two.coprime_iff_not_dvd.mpr (rp.odd_of_ne_two (by have := limit ru; omega)).not_two_dvd_nat
    have two : 2∣M q := even_iff_two_dvd.mp (((qp.odd_of_ne_two q2).pow (n:=n.factorization q)).add_one)
    have all := (s2.mul_right r2).mul_dvd_of_dvd_of_dvd two (sr.mul_dvd_of_dvd_of_dvd sd rd)
    have cap := Nat.le_of_dvd (by dsimp [M]; positivity : 0<M q) all
    refine ⟨s,su,sx,so,?_⟩
    simpa only [Nat.mul_assoc] using cap
/-- At most 44 repeated primes cannot meet all 45 disjoint intervals. -/
theorem find_gap (S : Finset ℕ) (card : S.card≤44) (K b : ℕ) (base : 1≤b) :
    ∃ j < 45, ∀ s∈S, s < K*b^j ∨ K*b^(j+1) ≤ s := by
  classical
  by_contra! no
  choose f mem lo hi using no
  let g (i : ℕ) := if h : i<45 then f i h else 0
  have inS : ∀ i∈range 45, g i∈S := fun i hi => by simpa [g,mem_range.mp hi] using mem i (mem_range.mp hi)
  have strict (i j : ℕ) (ij : i<j) (hj : j<45) : g i < g j := by
    have uu := hi i (ij.trans hj)
    have ll := lo j hj
    have comp := Nat.mul_le_mul_left K (Nat.pow_le_pow_right base (show i+1≤j by omega))
    simpa [g,ij.trans hj,hj] using uu.trans_le (comp.trans ll)
  have h := Finset.card_le_card_of_injOn g inS (by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim ((strict i j lt (mem_range.mp hj)).ne eq)
    · exact same
    · exact False.elim ((strict j i gt (mem_range.mp hi)).ne eq.symm))
  simp only [card_range] at h
  omega

theorem annulus {S : Finset ℕ} (card : S.card≤44) (t : ℕ) :
    let K := 2^(t/2)
    let b := 2^(t/90)
    ∃ X ≤ 2^(t+1), K≤X ∧ ∀ s∈S, s<X → b*s<X := by
  let K := 2^(t/2)
  let b := 2^(t/90)
  have bpos : 0<b := pow_pos (by decide) _
  obtain ⟨j,hj,empty⟩ := find_gap S card K b bpos
  refine ⟨K*b^(j+1),?_,?_,?_⟩
  · dsimp [K,b]
    rw [←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have h := Nat.mul_le_mul_left (t/90) (show j+1≤45 by omega)
    omega
  · have h := Nat.mul_le_mul_left K (show 1≤b^(j+1) from pow_pos bpos _)
    simpa using h
  · intro s hs below
    have less := (empty s hs).resolve_right (Nat.not_le.mpr below)
    calc b*s < b*(K*b^j) := Nat.mul_lt_mul_of_pos_left less bpos
         _ = K*b^(j+1) := by rw [pow_succ]; ring

/-- A nonbinary component of odd exponent supplies a repeated prime at or above the half-depth scale. -/
def H1 : Prop :=
  ∀ z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 44 → z ∈ S → (∀ w ∈ S, z ≤ w) →
    2100 ≤ z → z < 1100108 →
    2603643534573568 < padicValNat 2 (padicValNat 2 n) →
    (∀ q ∈ S, q < 1100108 → ¬ q ∣ 2 ^ padicValNat 2 n + 1) →
    5001 / 5000 < (∏ z ∈ (S.filter fun q => ¬ q ∣ 2 ^ padicValNat 2 n + 1), (1 + 5 / (z : ℚ))) →
    let t := padicValNat 2 (padicValNat 2 n)
    let M (q : ℕ) := q^n.factorization q+1
    let U := S.filter (fun r => r%3=2)
    let terminal (q r : ℕ) := q∈n.primeFactors ∧ 2100≤q ∧ r∈U ∧ Odd ((M q).factorization r) ∧
      Odd (n.factorization q) ∧ q%12=7 ∧ Even ((M q).factorization 2) ∧ ¬ q ∣ 2^padicValNat 2 n+1 ∧ 4*r≤M q
    (∃ q r, terminal q r ∧ 2^(t/2)≤r) →
    padicValNat 2 (padicValNat 2 n) ≤ B

/-- With every such endpoint below the half-depth scale, a different source supplies two
distinct repeated primes whose ratio grows exponentially with the binary depth. -/
def H2 : Prop :=
  ∀ z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 44 → z ∈ S → (∀ w ∈ S, z ≤ w) →
    2100 ≤ z → z < 1100108 →
    2603643534573568 < padicValNat 2 (padicValNat 2 n) →
    (∀ q ∈ S, q < 1100108 → ¬ q ∣ 2 ^ padicValNat 2 n + 1) →
    5001 / 5000 < (∏ z ∈ (S.filter fun q => ¬ q ∣ 2 ^ padicValNat 2 n + 1), (1 + 5 / (z : ℚ))) →
    let t := padicValNat 2 (padicValNat 2 n)
    let M (q : ℕ) := q^n.factorization q+1
    let U := S.filter (fun r => r%3=2)
    let terminal (q r : ℕ) := q∈n.primeFactors ∧ 2100≤q ∧ r∈U ∧ Odd ((M q).factorization r) ∧
      Odd (n.factorization q) ∧ q%12=7 ∧ Even ((M q).factorization 2) ∧ ¬ q ∣ 2^padicValNat 2 n+1 ∧ 4*r≤M q
    ¬ (∃ q r, terminal q r ∧ 2^(t/2)≤r) →
    (∃ u v, terminal u v ∧ v<2^(t/2) ∧ ∃ q∈n.primeFactors, 2100≤q ∧ q≠u ∧
      Odd ((M q).factorization 2) ∧ ∃ r∈U, ∃ s∈U, 2^(t/2)≤r ∧ 2^(t/90)*s<r ∧
        Odd ((M q).factorization r) ∧ Odd ((M q).factorization s) ∧ 2*s*r≤M q) →
    padicValNat 2 (padicValNat 2 n) ≤ B

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro first second z
  obtain ⟨A,f⟩ := first z
  obtain ⟨B,g⟩ := second z
  refine ⟨max A B,?_⟩
  intro n hn nsq S spec low prod four d3 d5 d7 d19 nb sixteen skip d31 cutoff d223 d607 a48 mass count zs least zlo zhi deep excluded nonseeds
  let t := padicValNat 2 (padicValNat 2 n)
  let M (q : ℕ) := q^n.factorization q+1
  let U := S.filter (fun r => r%3=2)
  let terminal (q r : ℕ) := q∈n.primeFactors ∧ 2100≤q ∧ r∈U ∧ Odd ((M q).factorization r) ∧
      Odd (n.factorization q) ∧ q%12=7 ∧ Even ((M q).factorization 2) ∧ ¬ q ∣ 2^padicValNat 2 n+1 ∧ 4*r≤M q
  by_cases big : ∃ q r, terminal q r ∧ 2^(t/2)≤r
  · exact (f n hn nsq S spec low prod four d3 d5 d7 d19 nb sixteen skip d31 cutoff d223 d607 a48 mass count zs least zlo zhi deep excluded nonseeds big).trans (le_max_left ..)
  have ev := (nb S (Subset.rfl) (fun p ip => ⟨((spec p).mp ip).1,low p ip⟩) prod).2
  have atCut := threshold hn spec zlo least d5 d19 sixteen (Nat.zero_lt_of_lt a48) cutoff ev
  obtain ⟨X,cap,K,empty⟩ := annulus count t
  obtain ⟨q,hq,qbig,r,hr,xr,ro,hrow⟩ := atCut X cap
  obtain ⟨u,hu,ubig,v,hv,_,vo,lowrow⟩ := atCut 0 (Nat.zero_le _)
  have term : terminal u v := by
    rcases lowrow with h|⟨_,s,_,impossible,_⟩
    · exact ⟨hu,ubig,hv,vo,h⟩
    · omega
  have vl : v<2^(t/2) := by by_contra! h; exact big ⟨u,v,term,h⟩
  rcases hrow with eh|⟨two,s,hs,sx,so,weight⟩
  · exact False.elim (big ⟨q,r,⟨hq,qbig,hr,ro,eh⟩,K.trans xr⟩)
  · have diff : q≠u := by
      intro e
      subst q
      exact (Nat.not_even_iff_odd.mpr two) term.2.2.2.2.2.2.1
    have ratio := (empty s (Finset.mem_filter.mp hs).1 sx).trans_le xr
    exact (g n hn nsq S spec low prod four d3 d5 d7 d19 nb sixteen skip d31 cutoff d223 d607 a48 mass count zs least zlo zhi deep excluded nonseeds big ⟨u,v,term,vl,q,hq,qbig,diff,two,r,hr,s,hs,K.trans xr,ratio,ro,so,weight⟩).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1
