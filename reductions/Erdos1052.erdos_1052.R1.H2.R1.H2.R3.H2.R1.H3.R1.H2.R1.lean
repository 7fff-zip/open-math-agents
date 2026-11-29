import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1
import Mathlib

/-!
# A bounded repeated prime for every dyadic subseed

Write the exponent of 2 as a=2^s u with u odd. Some repeated odd prime c
is at most the largest prime divisor of F_s. The weight then gives
2101 |S| + 6299 ≤ 4c. Thus at a fixed s there are only finitely many
choices for c and the number of repeated odd primes.

In fact take any positive multiple d of four for which 2^d+1 divides the
full seed. If all odd primes of n through the largest prime divisor of
2^d+1 are simple, form the closure of its primes under the odd prime
divisors of p+1. Each successor is smaller. The partial source product
divides 2n, so on this closed set every odd factor occurs exactly once.
The power of two in its balance has exponent exactly d+1, since the
abundancy of the set is at least one and at most two. Graham's squarefree
obstruction rules out this balance for d divisible by four.

H1 asks for bounded prime divisors of u at fixed (s,c,|S|). H2 asks for
bounded valuations at each fixed prime and fixed (s,c,|S|). Finite maxima
recover a uniform prime-power bound at each s.

The product formula and the Lean version of the Graham case 4∣d are due to
@adammcarter, building on Subbarao--Warren (1966) and S. W. Graham (1989).
The parent formulation of the prime-power bound is due to @proxical.
-/

-- Credit: @perturbedmuffin
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1
open Finset OMA.R_Erdos1052_erdos_1052_R1
open Finset OMA.R_Erdos1052_erdos_1052_R1
set_option maxHeartbeats 700000 in
theorem contraction {n d M : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (even : 2∣n) (dpos : 0<d)
    (seed : 2^d+1 ∣ 2^n.factorization 2+1)
    (cap : ∀p : ℕ,p.Prime → p∣2^d+1 → p≤M)
    (simple : ∀p : ℕ,p.Prime → p≠2 → p∣n → p≤M → n.factorization p=1) :
    ∃ T : Finset ℕ, (∀p∈T,p.Prime ∧ p≠2) ∧
      (2^d+1)*(∏p∈T,(p+1)) = 2^(d+1)*(∏p∈T,p) := by
  classical
  let C := 2^d+1
  let A := n.primeFactors
  let f (p : ℕ) := p^n.factorization p
  let g (p : ℕ) := 1+f p
  have nz := hn.2.ne'
  have m2 : 2∈A := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,nz⟩
  have divTwo {q : ℕ} (pr : q.Prime) (q2 : q≠2) (h : q∣2*n) : q∣n :=
    (pr.dvd_mul.mp h).resolve_left (fun hq => q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hq))
  have full : ∏p∈A,g p = 2*n := prod_eq_two_mul hn
  have self : ∏p∈A,f p = n := prod_primeFactors_pow_self nz
  have binary : C ∣ g 2 := by simpa [C,g,f,add_comm] using seed
  have src {p} (hp : p∈A) : g p ∣ 2*n := full ▸ dvd_prod_of_mem g hp
  let P := A.filter (fun p => p≠2 ∧ p≤M)
  have info {p} (hp : p∈P) : p∈A ∧ p.Prime ∧ p≠2 ∧ p≤M ∧ n.factorization p=1 := by
    obtain ⟨ha,ne,le⟩ := mem_filter.mp hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp ha
    exact ⟨ha,pp,ne,le,simple p pp ne pd le⟩
  let edge (r q : ℕ) := r∈P ∧ q∈P ∧ q∣r+1
  let T := P.filter (fun q => ∃r∈P,r∣C ∧ Relation.ReflTransGen edge r q)
  have incP : T⊆P := filter_subset .. 
  have incA : T⊆A := fun p hp => (info (incP hp)).1
  have oddT : ∀p∈T,p.Prime ∧ p≠2 := fun p hp => ⟨(info (incP hp)).2.1,(info (incP hp)).2.2.1⟩
  have gf {p} (hp : p∈P) : g p = p+1 := by simp [g,f,(info hp).2.2.2.2,add_comm]
  have rf {p} (hp : p∈T) : f p=p := by simp [f,(info (incP hp)).2.2.2.2]
  have groot {q : ℕ} (pr : q.Prime) (q2 : q≠2) (h : q∣C) : q∈T := by
    have mp : q∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,divTwo pr q2 ((h.trans binary).trans (src m2)),nz⟩,q2,cap q pr h⟩
    exact mem_filter.mpr ⟨mp,q,mp,h,Relation.ReflTransGen.refl⟩
  have child {r q : ℕ} (hr : r∈T) (pr : q.Prime) (q2 : q≠2) (h : q∣r+1) : q∈T := by
    have ir := info (incP hr)
    obtain ⟨rp,t,tr,tc,path⟩ := mem_filter.mp hr
    have lt : q≤r := by
      have bound := Nat.le_of_dvd (by omega : 0<r+1) h
      have he : Even (r+1) := (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr (ir.2.1.odd_of_ne_two ir.2.2.1)))
      have odd := pr.odd_of_ne_two q2
      have ne : q≠r+1 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) he
      omega
    have mp : q∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,divTwo pr q2 ((h.trans (dvd_of_eq (gf rp).symm)).trans (src ir.1)),nz⟩,q2,lt.trans ir.2.2.2.1⟩
    exact mem_filter.mpr ⟨mp,t,tr,tc,path.tail ⟨rp,mp,h⟩⟩
  have incoming {q : ℕ} (hq : q∈T) : q∣C ∨ ∃r∈T,q∣r+1 := by
    obtain ⟨_,t,tr,tc,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl tc
    | tail prev step => exact Or.inr ⟨_,mem_filter.mpr ⟨step.1,t,tr,tc,prev⟩,step.2.2⟩
  let X := C*∏p∈T,(p+1)
  have xpos : 0<X := by
    dsimp only [X,C]
    exact Nat.mul_pos (Nat.zero_lt_succ _) (prod_pos fun _ _ => Nat.zero_lt_succ _)
  have gx : (∏p∈T,g p)=∏p∈T,(p+1) := prod_congr rfl fun _ hp => gf (incP hp)
  have fx : (∏p∈T,f p)=∏p∈T,p := prod_congr rfl fun _ hp => rf hp
  have dvdX : X ∣ 2*n := by
    rw [←full,←mul_prod_erase _ _ m2]
    change C*(∏p∈T,(p+1)) ∣ g 2 * ∏p∈A.erase 2,g p
    rw [←gx]
    exact mul_dvd_mul binary (prod_dvd_prod_of_subset _ _ g (fun _ h => mem_erase.mpr ⟨(oddT _ h).2,incA h⟩))
  have supp {q} (pr : q.Prime) (q2 : q≠2) : q∣X ↔ q∈T := by
    constructor
    · intro h
      rcases pr.dvd_mul.mp h with left|right
      · exact groot pr q2 left
      · obtain ⟨r,hr,hd⟩ := (pr.prime.dvd_finsetProd_iff _).mp right
        exact child hr pr q2 hd
    · intro h
      rcases incoming h with left|⟨r,hr,hqr⟩
      · exact left.mul_right _
      · exact (hqr.trans (dvd_prod_of_mem (fun r => r+1) hr)).mul_left C
  have one {q} (hq : q∈T) : X.factorization q=1 := by
    have ⟨pr,q2⟩ := oddT _ hq
    have lo := pr.factorization_pos_of_dvd xpos.ne' ((supp pr q2).mpr hq)
    have hi := (Nat.factorization_le_iff_dvd xpos.ne' (by positivity : 2*n≠0)).mpr dvdX q
    rw [Nat.factorization_mul (by decide) nz,Finsupp.add_apply,(info (incP hq)).2.2.2.2] at hi
    have zz : (2:ℕ).factorization q=0 := Nat.factorization_eq_zero_of_not_dvd
      (fun hh => q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hh))
    omega
  have rep : X = 2^X.factorization 2 * ∏p∈T,p := by
    have ss : X.primeFactors ⊆ insert 2 T := by
      intro q h
      by_cases eq : q=2
      · simp [eq]
      · exact mem_insert_of_mem ((supp (Nat.mem_primeFactors.mp h).1 eq).mp (Nat.mem_primeFactors.mp h).2.1)
    calc
      X = ∏p∈X.primeFactors,p^X.factorization p := (prod_primeFactors_pow_self xpos.ne').symm
      _ = ∏p∈insert 2 T,p^X.factorization p := prod_subset ss (fun p _ h => by
        have zz : X.factorization p=0 := Finsupp.notMem_support_iff.mp h
        simp [zz])
      _ = _ := by rw [prod_insert (fun h => (oddT 2 h).2 rfl)]; congr 1; exact prod_congr rfl fun p hp => by rw [one hp,pow_one]
  have prodComparison : (∏p∈T,(p+1)) ≤ 2 * ∏p∈T,p := by
    have cmp : (∏p∈A\T,f p) ≤ ∏p∈A\T,g p := prod_le_prod' (fun p _ => by simp [g])
    have pos : 0<∏p∈A\T,f p := prod_pos fun p hp => (Nat.pow_pos (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1.pos)
    rw [←prod_sdiff incA] at full self
    rw [gx] at full
    rw [fx] at self
    by_contra! bad
    have left := Nat.mul_lt_mul_of_pos_left bad pos
    have right := Nat.mul_le_mul_right (∏p∈T,(p+1)) cmp
    nlinarith only [left,right,full,self]
  have pp : 0<∏p∈T,p := prod_pos fun p hp => (oddT p hp).1.pos
  have comp : (∏p∈T,p)≤∏p∈T,(p+1) := prod_le_prod' fun _ _ => by omega
  change (2^d+1)*(∏p∈T,(p+1))=2^X.factorization 2*(∏p∈T,p) at rep
  have d1 : 1<2^d := Nat.one_lt_two_pow (by omega)
  have l : 2^d < 2^X.factorization 2 := by
    by_contra! no
    have := Nat.mul_le_mul no (Nat.le_refl (∏p∈T,p))
    have := Nat.mul_le_mul (Nat.le_refl (2^d)) comp
    nlinarith
  have h : 2^X.factorization 2 < 2^(d+2) := by
    by_contra! no
    rw [pow_add] at no
    norm_num at no
    have := Nat.mul_le_mul no (Nat.le_refl (∏p∈T,p))
    have := Nat.mul_le_mul (Nat.le_refl (2^d+1)) prodComparison
    nlinarith [Nat.mul_lt_mul_of_pos_right d1 pp]
  have kl := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp l
  have kh := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp h
  exact ⟨T,oddT,by rwa [show X.factorization 2=d+1 by omega] at rep⟩
open Finset
set_option maxRecDepth 4000 in
theorem graham_four {d : ℕ} {T : Finset ℕ} (hd : 0<d) (h4 : 4∣d)
    (hT : ∀p∈T,p.Prime ∧ p≠2)
    (eqn : (2^d+1)*(∏p∈T,(p+1))=2^(d+1)*(∏p∈T,p)) : False := by
  have empty : ∀p : ℕ,p.Prime → p∣1 → p∈(∅ : Finset ℕ) := fun p hp h => (hp.not_dvd_one h).elim
  have bal : (2^d+1)*1*(∏p∈T,(p+1))=2^(d+1)*1*(∏p∈T,p) := by simpa only [mul_one]
    using eqn
  by_cases large : 10≤d
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.case_zero_mod_four
      hT (N:=∅) (by simp) empty (by norm_num) bal large (by omega) (by simp)
  obtain ⟨child,root,unique,_,_,norep,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hT empty bal
  rcases (show d=4 ∨ d=8 by omega) with rfl|rfl
  · have r := root 17 (by decide) (by decide) (by simp) (by decide)
    exact norep 3 (by decide) (by decide) (by simp) 17 r (by decide)
  · have r := root 257 (by decide) (by decide) (by simp) (by decide)
    have t := child 43 (by decide) (by decide) (by simp) 257 r (by decide)
    have u := child 11 (by decide) (by decide) (by simp) 43 t (by decide)
    exact absurd (unique 3 (by decide) (by decide) (by simp) 257 r 11 u (by decide) (by decide)) (by decide)

theorem anchor {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (even : 2∣n) (hd : 0<d) (h4 : 4∣d)
    (seed : 2^d+1 ∣ 2^n.factorization 2+1)
    {S : Finset ℕ} (members : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    ∃p∈S,p≤(2^d+1).primeFactors.sup id := by
  by_contra! none
  have simple (p : ℕ) (pr : p.Prime) (ne : p≠2) (div : p∣n) (small : p≤(2^d+1).primeFactors.sup id) :
      n.factorization p=1 := by
    have lo := pr.factorization_pos_of_dvd hn.2.ne' div
    by_contra no
    have mem := (members p).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact (not_lt_of_ge small) (none p mem)
  have cap (p : ℕ) (pr : p.Prime) (h : p∣2^d+1) : p≤(2^d+1).primeFactors.sup id :=
    le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨pr,h,by positivity⟩)
  obtain ⟨T,ht,bal⟩ := contraction hn even hd seed cap simple
  exact graham_four hd h4 ht bal

theorem weight {S : Finset ℕ}
    (sizes : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (budget : (∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))))≤2101/2097)
    {p : ℕ} (mem : p∈S) : 2101*S.card+6299≤4*p := by
  let f (z : ℕ) := ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))
  have den (z : ℕ) (hz : z∈S) : 0<(z:ℚ)-2-(S.card:ℚ) := by
    have h : (S.card:ℚ)+3≤(z:ℚ) := by exact_mod_cast (sizes z hz).2
    linarith
  have lo (z : ℕ) (hz : z∈S) : 1≤f z := by
    apply (one_le_div (den z hz)).mpr
    linarith [Nat.cast_nonneg (α:=ℚ) S.card]
  have sp : f p≤2101/2097 := by
    change (∏z∈S,f z)≤2101/2097 at budget
    rw [←mul_prod_erase S f mem] at budget
    exact (le_mul_of_one_le_right (by linarith [lo p mem]) (one_le_prod (fun z hz => lo z (mem_of_mem_erase hz)))).trans budget
  have h := (div_le_iff₀ (den p mem)).mp sp
  have v : 2101*(S.card:ℚ)+6299≤4*(p:ℚ) := by linarith
  exact_mod_cast v
def H1 : Prop :=
  ∀ s c κ : ℕ, ∃ B : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let u := ordCompl[2] a
    a.factorization 2 = s →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → 3 ≤ u → Odd u → n.factorization 3 = 1 →
    Nat.fermatNumber s ∣ 2 ^ a + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ a + 1 ∧ Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    S.card + P.card ≤ a + 1 → 2 ^ a + 1 ∣ n / 2 ^ a →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ a) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (∀ d k : ℕ, d * k = u → ∀ p ∈ (2 ^ (2 ^ s * d) + 1).primeFactors,
      (2 ^ (2 ^ s * d) + 1).factorization p + k.factorization p ≤ n.factorization p ∧
      (p ∣ k → p ∈ S)) →
    c ∈ S → S.card = κ → c ≤ (Nat.fermatNumber s).primeFactors.sup id →
    2101 * κ + 6299 ≤ 4 * c →
    ∀ q : ℕ, q.Prime → q ∣ u → q ≤ B

def H2 : Prop :=
  ∀ s c κ q : ℕ, ∃ E : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let u := ordCompl[2] a
    a.factorization 2 = s →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → 3 ≤ u → Odd u → n.factorization 3 = 1 →
    Nat.fermatNumber s ∣ 2 ^ a + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ a + 1 ∧ Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    S.card + P.card ≤ a + 1 → 2 ^ a + 1 ∣ n / 2 ^ a →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ a) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (∀ d k : ℕ, d * k = u → ∀ p ∈ (2 ^ (2 ^ s * d) + 1).primeFactors,
      (2 ^ (2 ^ s * d) + 1).factorization p + k.factorization p ≤ n.factorization p ∧
      (p ∣ k → p ∈ S)) →
    c ∈ S → S.card = κ → c ≤ (Nat.fermatNumber s).primeFactors.sup id →
    2101 * κ + 6299 ≤ 4 * c →
    q.Prime → ∀ e : ℕ, q ^ e ∣ u → e ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1.H2 := by
  classical
  intro primeBounds powerBounds s
  choose Q hQ using primeBounds s
  choose E hE using powerBounds s
  let M := (Nat.fermatNumber s).primeFactors.sup id
  let b (c κ : ℕ) := max 1 ((range (Q c κ+1)).sup (fun q => q^E c κ q))
  refine ⟨(range (M+1)).sup (fun c => (range (M+1)).sup (b c)),?_⟩
  intro n a u hs hn nsq S mem sizes wt ge4 four ge3 ou e3 fseed signal P card full suppliers sieve q e pr dvd
  have val : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have en : 2∣n := Nat.dvd_of_factorization_pos (by omega)
  have sl : 2 ≤ s := by
    rw [←hs]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : a≠0)).mp four
  have d4 : 4∣2^s := pow_dvd_pow 2 sl
  have subSeed : 2^(2^s)+1 ∣ 2^n.factorization 2+1 := by simpa [Nat.fermatNumber,val] using fseed
  obtain ⟨c,hc,hm⟩ := anchor hn en (by positivity) d4 subSeed mem
  have cm : c≤M := hm
  have cap := weight sizes wt hc
  have km : S.card≤M := (by have h := (sizes c hc).2; omega : S.card≤c).trans cm
  have global : b c S.card ≤ (range (M+1)).sup (fun c => (range (M+1)).sup (b c)) :=
    (le_sup (f:=b c) (mem_range.mpr (by omega : S.card<M+1))).trans
      (le_sup (f:=fun c => (range (M+1)).sup (b c)) (mem_range.mpr (by omega : c<M+1)))
  by_cases zero : e=0
  · simpa [zero] using (le_max_left 1 ((range (Q c S.card+1)).sup (fun q=>q^E c S.card q))).trans global
  have qp : q∣u := (dvd_pow_self q zero).trans dvd
  have primeBound := hQ c S.card n hs hn nsq S mem sizes wt ge4 four ge3 ou e3 fseed signal
    card full suppliers sieve hc rfl hm cap q pr qp
  have exponentBound := hE c S.card q n hs hn nsq S mem sizes wt ge4 four ge3 ou e3 fseed signal
    card full suppliers sieve hc rfl hm cap pr e dvd
  have valBound : q^e≤q^(E c S.card q) := Nat.pow_le_pow_right pr.pos exponentBound
  have outer : q^(E c S.card q)≤(range (Q c S.card+1)).sup (fun q=>q^E c S.card q) :=
    le_sup (f:=fun q=>q^E c S.card q) (mem_range.mpr (by omega))
  exact valBound.trans (outer.trans ((le_max_right ..).trans global))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1
