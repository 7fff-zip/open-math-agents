import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1
import Mathlib

/-! In the exponent-thirteen balance with 11 and 23 removed, let `a=2^k*m`, with `m` odd.
If `m>1`, the exponent `k` is a power of two and `2^k+1` is a Fermat prime beyond 65537.
For every proper divisor `d` of `m`, the Mersenne number with index `2^k*d+1`
has to occur in the residual prime support.

For an even block of length `b`, a zero-charge quotient needs the Mersenne leaf
of index `b+1`. Without it the remaining odd leaf indices start at least two
powers above `b`, and their product is too small. If both blocks have positive
charge, the only charge pair is (2,7). The initial block has a seed prime that
is 2 modulo 3 and 1 modulo 4. This rules out all the allowed second payers
of a charge-two component containing 11. The other block has the known
nine-eighths obstruction.

The two numerical Mersenne composite certificates use the divisors 535006138814359
and 513668017883326358119 (FactorDB, 2^65537-1).

The forest decomposition and charge-two classification come from #46557 and
#51201. The exponent-thirteen charge table also appears in #62421. -/

namespace OMA.ThirteenComposite

namespace BinarySourceComponent

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- After grouping, only two and three can occur outside the simple component. -/
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

namespace ForestMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

/-- When b is even, the forbidden Mersenne exponent b+1 leaves an even larger gap. -/
theorem even_leaf_bound {b : ℕ} (even : Even b) (hb3 : 3≤b)
    (L : Finset ℕ) (skip : mersenne (b+1)∉L) (leaves : ∀q∈L,q.Prime ∧ 2^b<q ∧ ∃e,q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤ (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  have high (q : ℕ) (hq : q∈L) : 2^(b+1)<q := by
    obtain ⟨prime,gt,e,eq⟩ := leaves q hq
    have eb : b<e := by
      by_contra! h
      have small := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have ne : e≠b+1 := by
      intro he
      subst e
      apply skip
      have h : q=mersenne (b+1) := by have := succ_mersenne (b+1); omega
      exact h ▸ hq
    have sm := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (b+1)+1≤e)
    rw [pow_succ] at sm
    have lg := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤b+1)
    norm_num at lg
    omega
  have ob : Odd (b+1) := by
    obtain ⟨k,hk⟩ := even
    exact ⟨k,by omega⟩
  have h := leaf_bound ob (by omega : 3≤b+1) L
    (fun q hq => ⟨(leaves q hq).1,high q hq,(leaves q hq).2.2⟩)
  apply h.trans
  rw [pow_succ]
  have B : (8:ℚ) ≤ 2^b := by
    calc (8:ℚ) = 2^3 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hb3
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
theorem no_zero_component {b u : ℕ} (ev : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (skip : mersenne (b+1)∉L) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := even_leaf_bound ev hb3 L skip (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hA : A ≤ 4*B/(4*B-3) := graham.trans ht
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
theorem no_zero_forest {b u : ℕ} (ev : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (skip : mersenne (b+1)∉Q) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component ev hb3 hu L (fun h => skip ((Finset.mem_filter.mp h).1)) _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end ForestMersenneTail

open scoped BigOperators

namespace FourGeometricBlocks

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A block of zero charge would have the reciprocal of its correction as its
abundance. The Mersenne-tail bound excludes precisely that value. -/
theorem positive_charge {v t d : ℕ} {A F : ℚ} (hA : 1 ≤ A) (hAs : A < 2)
    (hF : 1/2 < F) (hFs : F ≤ 1)
    (value : A*F*(2:ℚ)^d=3^v*2^t) (obstruction : A ≠ 1/F) : 1 ≤ v := by
  by_contra! hzero
  have hv : v=0 := by omega
  rw [hv,pow_zero,one_mul] at value
  have hFp : 0 < F := by linarith
  have hupper : A*F < 2 := by
    have h := mul_le_mul_of_nonneg_left hFs (show 0 ≤ A by linarith)
    linarith
  have hlower : 1/2 < A*F := hF.trans_le (le_mul_of_one_le_left hFp.le hA)
  have he : d=t := by
    rcases lt_trichotomy d t with h | e | h
    · have hpow : (2:ℚ)^(d+1) ≤ 2^t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ←value] at hpow
      have hlt := mul_lt_mul_of_pos_right hupper (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow]
    · exact e
    · have hpow : (2:ℚ)^(t+1) ≤ 2^d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hpow
      have hlt := mul_lt_mul_of_pos_right hlower (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow,value]
  rw [he] at value
  apply obstruction
  apply (eq_div_iff hFp.ne').mpr
  apply mul_right_cancel₀ (show (2:ℚ)^t ≠ 0 by positivity)
  simpa using value

end FourGeometricBlocks

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cap_mono :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    ∀ {q r : ℕ} (_hq : 2≤q) (_hqr : q≤r),
    cap r ≤ cap q := by
  intro cap q r hq hqr
  have a : (2:ℚ)≤q := by exact_mod_cast hq
  have b : (q:ℚ)≤r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<r-1) (by linarith : (0:ℚ)<q-1)).2
  nlinarith

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma eleven_default :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let elevenCustom : Finset ℕ := {3,31,5,7,13,17,19,23,37,47,67,73,103,127,137}
    ∀ {q : ℕ} (_hq : q∉elevenCustom),
    elevenWeight q=cap q := by
  intro cap elevenWeight elevenCustom q hq
  simp only [elevenCustom,mem_insert,mem_singleton,not_or] at hq
  rcases hq with ⟨h3,h31,h5,h7,h13,h17,h19,h23,h37,h47,h67,h73,h103,h127,h137⟩
  simp only [elevenWeight,if_neg h3,if_neg h31,if_neg h5,if_neg h7,if_neg h13,if_neg h17,if_neg h19,if_neg h23,if_neg h37,if_neg h47,if_neg h67,if_neg h73,if_neg h103,if_neg h127,if_neg h137]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem eleven_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let _elevenCustom : Finset ℕ := {3,31,5,7,13,17,19,23,37,47,67,73,103,127,137}
    ∀ {p : ℕ} (_hp : p.Prime) (_h3 : p≠3) (_h31 : p≠31),
    1+1/(p:ℚ) ≤ elevenWeight p ∧ elevenWeight p ≤ cap p := by
  intro cap elevenWeight elevenCustom p hp h3 h31
  by_cases h : p∈elevenCustom
  · simp only [elevenCustom,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [elevenWeight,cap] at *
  · have eq : elevenWeight p=cap p := eleven_default h
    rw [eq]
    exact ⟨one_add_le_B hp.two_le,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem eleven_steps :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let elevenActive : Finset ℕ := {5,7,13,17,19,23,37,47,67,73,103,127,137}
    ∀ (q : ℕ) (_hq : q∈elevenActive),
    (∀ k : Fin 16, (q*k.val-1).Prime →
      (1+1/(q:ℚ))*elevenWeight (q*k.val-1) ≤ elevenWeight q) ∧
    2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1) ≤ elevenWeight q := by
  intro cap elevenWeight elevenActive q hq
  simp only [elevenActive,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem eleven_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let _elevenCustom : Finset ℕ := {3,31,5,7,13,17,19,23,37,47,67,73,103,127,137}
    let _elevenActive : Finset ℕ := {5,7,13,17,19,23,37,47,67,73,103,127,137}
    ∀ {p q : ℕ} (_hp : p.Prime) (_hp3 : p≠3) (_hp31 : p≠31) (_hq3 : q≠3) (_hq31 : q≠31) (_hd : q∣p+1) (_hne : elevenWeight q≠cap q),
    (1+1/(q:ℚ))*elevenWeight p ≤ elevenWeight q := by
  intro cap elevenWeight elevenCustom elevenActive p q hp hp3 hp31 hq3 hq31 hd hne
  have hc : q∈elevenCustom := by by_contra h; exact hne (eleven_default h)
  have ha : q∈elevenActive := by
    simp only [elevenCustom,elevenActive,mem_insert,mem_singleton] at hc ⊢
    tauto
  obtain ⟨hfinite,hzone,htail⟩ := eleven_steps q ha
  obtain ⟨k,hk⟩ := hd
  have h : p=q*k-1 := by omega
  by_cases low : k<16
  · have hh := hfinite ⟨k,low⟩
    change (q*k-1).Prime → (1+1/(q:ℚ))*elevenWeight (q*k-1) ≤ elevenWeight q at hh
    rw [←h] at hh
    exact hh hp
  · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
    rw [Nat.mul_comm q 16] at le
    have bound := (eleven_bounds hp hp3 hp31).2.trans
      (cap_mono hzone (by omega : 16*q-1≤p))
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans htail

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma large_le_eleven :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    ∀ (p : ℕ),
    largeWeight p ≤ elevenWeight p := by
  intro cap elevenWeight largeWeight p
  by_cases x : p=11
  · subst p; decide +kernel
  by_cases y : p=43
  · subst p; decide +kernel
  simp [largeWeight,x,y]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma large_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    ∀ {p : ℕ} (_pr : p.Prime) (_h3 : p≠3) (_h31 : p≠31),
    1+1/(p:ℚ)≤largeWeight p ∧ largeWeight p≤cap p := by
  intro cap elevenWeight largeWeight p pr h3 h31
  have upper := (large_le_eleven p).trans (eleven_bounds pr h3 h31).2
  refine ⟨?_,upper⟩
  by_cases x : p=11
  · subst p; decide +kernel
  by_cases y : p=43
  · subst p; decide +kernel
  simpa [largeWeight,x,y] using (eleven_bounds pr h3 h31).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma large_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    ∀ {p q : ℕ} (_pr : p.Prime) (_hp3 : p≠3) (_hp31 : p≠31) (_hq3 : q≠3) (_hq31 : q≠31) (_hd : q∣p+1) (_diff : largeWeight q≠cap q),
    (1+1/(q:ℚ))*largeWeight p ≤ largeWeight q := by
  intro cap elevenWeight largeWeight p q pr hp3 hp31 hq3 hq31 hd diff
  by_cases special : q=11 ∨ q=43
  · have chk : (∀ k : Fin 8, (q*k.val-1).Prime →
        (1+1/(q:ℚ))*largeWeight (q*k.val-1)≤largeWeight q) ∧
        2≤8*q-1 ∧ (1+1/(q:ℚ))*cap (8*q-1)≤largeWeight q := by
      rcases special with rfl|rfl <;> decide +kernel
    obtain ⟨k,hk⟩ := hd
    have eq : p=q*k-1 := by omega
    by_cases low : k<8
    · have finite := chk.1 ⟨k,low⟩
      change (q*k-1).Prime → (1+1/(q:ℚ))*largeWeight (q*k-1)≤largeWeight q at finite
      rw [←eq] at finite
      exact finite pr
    · have le := Nat.mul_le_mul_left q (by omega : 8≤k)
      rw [Nat.mul_comm q 8] at le
      have val := (large_bounds pr hp3 hp31).2.trans (cap_mono chk.2.1 (by omega : 8*q-1≤p))
      exact (mul_le_mul_of_nonneg_left val (by positivity)).trans chk.2.2
  · rw [not_or] at special
    have same : largeWeight q=elevenWeight q := by simp [largeWeight,special.1,special.2]
    rw [same] at diff ⊢
    exact (mul_le_mul_of_nonneg_left (large_le_eleven p) (by positivity)).trans
      (eleven_step pr hp3 hp31 hq3 hq31 hd diff)

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham terminal-path bound on any closed component with unique
incoming ordinary factors. A terminal prime has no ordinary odd children. -/
theorem component_frontier {T : Finset ℕ} (β : ℕ → ℚ)
    (hT : ∀p∈T, p.Prime ∧ p≠2)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hb : ∀p∈T, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/(p-1:ℚ))
    (step : ∀p∈T, ∀q∈T, q∣p+1 → β q≠((q:ℚ)+1)/(q-1:ℚ) →
      (1+1/(q:ℚ))*β p≤β q) :
    ∃L : Finset ℕ, L⊆T ∧
      (∀p∈L, ∀q, q.Prime → q≠2 → q∣p+1 → q=3) ∧
      (∏p∈T,(((p:ℚ)+1)/p))≤∏q∈L,β q := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({3}:Finset ℕ)
  let L := T.filter (fun p => g p∉T)
  have subL : L⊆T := filter_subset _ _
  have gmem {p : ℕ} (hp : p∈T) (ng : g p≠1) : g p∈T := by
    obtain ⟨pr,n2,n3⟩ := (hg p).2.2.1 ng
    exact closed p hp (g p) pr n2 (by simpa using n3) (hg p).1
  have edges (p : ℕ) (hp : p∈T) (hm : g p∈T) : 2*(g p)≤p+1 :=
    two_mul_le (hT _ hm).1 (hT _ hm).2 (hT p hp).1 (hT p hp).2 (hg p).1
  refine ⟨L,subL,?_,?_⟩
  · intro p hp q pr n2 hd
    have ng := (mem_filter.mp hp).2
    have eq : g p=1 := by by_contra hn; exact ng (gmem (subL hp) hn)
    exact mem_singleton.mp ((hg p).2.1 eq q pr n2 hd)
  · have path : (∏p∈T,(1+1/(p:ℚ)))≤∏q∈L,β q := by
      apply path_bound g β T.card T rfl (fun p hp => (hT p hp).1.pos)
      · intro p hp gh
        have lo := (hT _ gh).1.two_le
        have lim := edges p hp gh
        omega
      · intro p hp r hr gh eq
        exact unique (g p) gh p hp r hr (hg p).1 (eq ▸ (hg r).1)
      · intro p hp
        exact (hb p hp).1
      · intro p hp gh
        by_cases eq : β (g p)=(((g p:ℕ):ℚ)+1)/((g p:ℕ)-1:ℚ)
        · rw [eq]
          exact (mul_le_mul_of_nonneg_left (hb p hp).2 (by positivity)).trans
            (B_step (hT _ gh).1.two_le (edges p hp gh))
        · exact step p hp (g p) gh (hg p).1 eq
    have ratios : (∏p∈T,(((p:ℚ)+1)/p))=∏p∈T,(1+1/(p:ℚ)) :=
      prod_congr rfl fun p hp => by
        have pn : (p:ℚ)≠0 := by exact_mod_cast (hT p hp).1.ne_zero
        rw [add_div,div_self pn]
    exact ratios.trans_le path

end E1052FiveLeaves
namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem low_le_large :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let lowWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 180/163 else 28/25) else
      if q=43 then 77/75 else if q=109 then 165/163 else
      if q=383 then 256/255 else largeWeight q
    ∀ (no43 : Bool) (q : ℕ),
    lowWeight no43 q≤largeWeight q := by
  intro cap elevenWeight largeWeight lowWeight no43 q
  by_cases e : q=11
  · subst q; cases no43 <;> decide +kernel
  by_cases f : q=43
  · subst q; cases no43 <;> decide +kernel
  by_cases h : q=109
  · subst q; cases no43 <;> decide +kernel
  by_cases m : q=383
  · subst q; cases no43 <;> decide +kernel
  simp [lowWeight,e,f,h,m]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem low_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let lowWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 180/163 else 28/25) else
      if q=43 then 77/75 else if q=109 then 165/163 else
      if q=383 then 256/255 else largeWeight q
    ∀ (mode : Bool) {p : ℕ} (_pr : p.Prime) (_n3 : p≠3) (_n31 : p≠31),
    1+1/(p:ℚ)≤lowWeight mode p ∧ lowWeight mode p≤cap p := by
  intro cap elevenWeight largeWeight lowWeight mode p pr n3 n31
  refine ⟨?_,(low_le_large mode p).trans (large_bounds pr n3 n31).2⟩
  by_cases e : p=11
  · subst p; cases mode <;> decide +kernel
  by_cases f : p=43
  · subst p; cases mode <;> decide +kernel
  by_cases h : p=109
  · subst p; cases mode <;> decide +kernel
  by_cases m : p=383
  · subst p; cases mode <;> decide +kernel
  have raw : 1+1/(p:ℚ)≤largeWeight p := (large_bounds pr n3 n31).1
  simpa [lowWeight,e,f,h,m] using raw

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem low_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let lowWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 180/163 else 28/25) else
      if q=43 then 77/75 else if q=109 then 165/163 else
      if q=383 then 256/255 else largeWeight q
    ∀ (mode : Bool) {p q : ℕ} (_pr : p.Prime) (_n3 : p≠3) (_n31 : p≠31) (_n257 : p≠257) (_n131 : p≠131) (_n43 : mode=true → p≠43) (_q3 : q≠3) (_q31 : q≠31) (_dvd : q∣p+1) (_diff : lowWeight mode q≠cap q),
    (1+1/(q:ℚ))*lowWeight mode p≤lowWeight mode q := by
  intro cap elevenWeight largeWeight lowWeight mode p q pr n3 n31 n257 n131 n43 q3 q31 dvd diff
  by_cases special : q=11 ∨ q=43 ∨ q=109 ∨ q=383
  · have chk : (∀k : Fin 16, (q*k.val-1).Prime → q*k.val-1≠257 → q*k.val-1≠131 →
        (mode=true → q*k.val-1≠43) →
        (1+1/(q:ℚ))*lowWeight mode (q*k.val-1)≤lowWeight mode q) ∧
        2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1)≤lowWeight mode q := by
      rcases special with rfl|rfl|rfl|rfl <;> cases mode <;> decide +kernel
    obtain ⟨k,hk⟩ := dvd
    have eq : p=q*k-1 := by omega
    by_cases low : k<16
    · have test := chk.1 ⟨k,low⟩
      change (q*k-1).Prime → q*k-1≠257 → q*k-1≠131 → (mode=true → q*k-1≠43) →
        (1+1/(q:ℚ))*lowWeight mode (q*k-1)≤lowWeight mode q at test
      rw [←eq] at test
      exact test pr n257 n131 n43
    · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
      rw [Nat.mul_comm q 16] at le
      have bound := (low_bounds mode pr n3 n31).2.trans (cap_mono chk.2.1 (by omega))
      exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans chk.2.2
  · simp only [not_or] at special
    have same : lowWeight mode q=largeWeight q := by
      simp [lowWeight,special.1,special.2.1,special.2.2.1,special.2.2.2]
    rw [same] at diff ⊢
    exact (mul_le_mul_of_nonneg_left (low_le_large mode p) (by positivity)).trans
      (large_step pr n3 n31 q3 q31 dvd diff)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem two_payer_mode :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let _lowWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 180/163 else 28/25) else
      if q=43 then 77/75 else if q=109 then 165/163 else
      if q=383 then 256/255 else largeWeight q
    ∀ (mode : Bool) {T : Finset ℕ} {z : ℕ} (_hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31) (_closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) (_unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r) (_hz : z∈T ∨ z=509) (_big : 508≤z ∨ z=383) (_h11 : 11∈T) (_no7 : 7∉T) (_off43 : mode=true → 43∉T) (_off127 : mode=false → 127∉T) (_onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z),
    (∏p∈T,(((p:ℚ)+1)/p))<9/8-1/32768 := by
  intro cap elevenWeight largeWeight lowWeight mode T z hT closed unique hz big h11 no7 off43 off127 onlyPay
  classical
  have no257 : 257∉T := by
    intro h
    have bad := onlyPay 257 h (by decide)
    omega
  have no131 : 131∉T := by
    intro h
    have bad := onlyPay 131 h (by decide)
    omega
  have hb {p : ℕ} (hp : p∈T) := low_bounds mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
  obtain ⟨L,subL,leaf,path⟩ := component_frontier (lowWeight mode)
    (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩) closed unique (fun _ h => hb h)
    (fun p hp q hq hd diff => low_step mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
      (fun eq => no257 (eq ▸ hp)) (fun eq => no131 (eq ▸ hp)) (fun m eq => off43 m (eq ▸ hp))
      (hT q hq).2.2.1 (hT q hq).2.2.2 hd diff)
  let U := L.erase z
  let M := U.erase 11
  have subU : U⊆T := (erase_subset _ _).trans subL
  have subM : M⊆T := (erase_subset _ _).trans subU
  have mform {q : ℕ} (hq : q∈M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c pr n2 hd
    have hU := mem_of_mem_erase hq
    have hL := mem_of_mem_erase hU
    have eq := leaf q hL c pr n2 hd
    rcases onlyPay q (subM hq) (eq ▸ hd) with e|e
    · exact (mem_erase.mp hq).1 e
    · exact (mem_erase.mp hU).1 e
  let β (p : ℕ) := if p=7 ∨ (p=127 ∧ mode=false) then (1:ℚ) else lowWeight mode p
  have same {q : ℕ} (hq : q∈M) : β q=lowWeight mode q := by
    apply if_neg
    rintro (eq|⟨eq,m⟩)
    · exact no7 (eq ▸ subM hq)
    · exact off127 m (eq ▸ subM hq)
  have mer := mersenne_bound β M (fun q h => (hT q (subM h)).1) (fun _ h => mform h)
    (fun q h => by rw [same h]; exact ⟨lt_of_lt_of_le (by positivity) (hb (subM h)).1,(hb (subM h)).2⟩)
    (by cases mode <;> decide +kernel)
  have special : β 3*β 7*β 31*β 127=(if mode then (96/95:ℚ) else 1) := by
    cases mode <;> decide +kernel
  have eqprod := prod_congr (s₁:=M) (s₂:=M) rfl fun _ h => same h
  rw [eqprod,special] at mer
  have bound_erase {V : Finset ℕ} (s : V⊆T) {w : ℕ} (hw : w∈T) :
      (∏q∈V,lowWeight mode q)≤lowWeight mode w*(∏q∈V.erase w,lowWeight mode q) := by
    by_cases hv : w∈V
    · exact le_of_eq (mul_prod_erase V (lowWeight mode) hv).symm
    · rw [erase_eq_of_notMem hv]
      have atw : 1≤lowWeight mode w := by
        have h : (0:ℚ)≤1/(w:ℚ) := by positivity
        linarith [(hb hw).1]
      have pos : 0≤∏q∈V,lowWeight mode q := prod_nonneg fun q h =>
        (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (s h)).1
      simpa using mul_le_mul_of_nonneg_right atw pos
  have zp : z.Prime ∧ z≠3 ∧ z≠31 := by
    rcases hz with hm|rfl
    · exact ⟨(hT z hm).1,(hT z hm).2.2.1,(hT z hm).2.2.2⟩
    · decide
  have zz : lowWeight mode z≤cap 508 := by
    rcases big with hi|rfl
    · exact (low_bounds mode zp.1 zp.2.1 zp.2.2).2.trans (cap_mono (by decide) hi)
    · cases mode <;> decide +kernel
  have initial : (∏q∈L,lowWeight mode q)≤lowWeight mode z*(∏q∈U,lowWeight mode q) := by
    by_cases me : z∈T
    · exact bound_erase subL me
    have missing : z∉L := fun he => me (subL he)
    dsimp [U]
    rw [erase_eq_of_notMem missing]
    have one : 1≤lowWeight mode z :=
      (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(z:ℚ))).trans
        (low_bounds mode zp.1 zp.2.1 zp.2.2).1
    exact le_mul_of_one_le_left (prod_nonneg fun q h =>
      (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (subL h)).1) one
  have eleven : lowWeight mode 11=(if mode then (180/163:ℚ) else 28/25) := by cases mode <;> decide +kernel
  have pU : 0≤∏q∈U,lowWeight mode q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (subU h)).1
  have start := ((path.trans initial).trans (mul_le_mul_of_nonneg_right zz pU))
  have second := (bound_erase subU h11).trans (mul_le_mul_of_nonneg_left mer
    ((by positivity : (0:ℚ)≤1+1/(11:ℚ)).trans (hb h11).1))
  rw [eleven] at second
  have final := start.trans (mul_le_mul_of_nonneg_left second (by norm_num [cap]))
  have numeric : cap 508*((if mode then (180/163:ℚ) else 28/25)*
      ((if mode then (96/95:ℚ) else 1)*(2048/2047)))<9/8-1/32768 := by
    cases mode <;> norm_num [cap]
  exact final.trans_lt numeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A component in the narrow window around nine eighths cannot have just
eleven and a large source prime as its 3-paying primes. -/
theorem no_large_with_eleven_at_nine_eighths {T : Finset ℕ} {z : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hz : z∈T ∨ z=509) (big : 508≤z ∨ z=383) (h11 : 11∈T)
    (onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z)
    (low : (9/8-1/32768:ℚ)≤∏p∈T,(((p:ℚ)+1)/p))
    (high : (∏p∈T,(((p:ℚ)+1)/p))≤9/8+1/32768) : False := by
  classical
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have one {p : ℕ} (hp : p∈T) : 1≤f p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (hT p hp).1.pos
    dsimp [f]
    exact (le_div_iff₀ pos).mpr (by linarith)
  have subset_value {V : Finset ℕ} (v : V⊆T) : (∏p∈V,f p)≤∏p∈T,f p :=
    prod_le_prod_of_subset_of_one_le v (fun _ h => zero_le_one.trans (one (v h))) (fun _ h _ => one h)
  have no7 : 7∉T := by
    intro h7
    have one7 : ({7}:Finset ℕ)⊆T := by simpa using h7
    have bad := (subset_value one7).trans high
    norm_num [f] at bad
  by_cases n43 : 43∈T
  · have no127 : 127∉T := by
      intro h127
      have three : ({11,43,127}:Finset ℕ)⊆T := by
        simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨h11,n43,h127⟩
      have bad := (subset_value three).trans high
      norm_num [f,Finset.prod_insert] at bad
    exact (not_lt_of_ge low) (two_payer_mode false hT closed unique hz big h11 no7 (by simp) (fun _ => no127) onlyPay)
  · exact (not_lt_of_ge low) (two_payer_mode true hT closed unique hz big h11 no7 (fun _ => n43) (by simp) onlyPay)

end E1052FiveLeaves
namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem term_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let terminalWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 10/9 else 64/57) else
      if q=43 then 176/171 else if q=257 then 172/171 else largeWeight q
    ∀ (mode : Bool) {p : ℕ} (_pr : p.Prime) (_n3 : p≠3) (_n31 : p≠31),
    1+1/(p:ℚ)≤terminalWeight mode p ∧ terminalWeight mode p≤largeWeight p := by
  intro cap elevenWeight largeWeight terminalWeight mode p pr n3 n31
  by_cases x : p=11
  · subst p; cases mode <;> decide +kernel
  by_cases y : p=43
  · subst p; cases mode <;> decide +kernel
  by_cases w : p=257
  · subst p; cases mode <;> decide +kernel
  simp only [terminalWeight,if_neg x,if_neg y,if_neg w]
  exact ⟨(large_bounds pr n3 n31).1,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem term_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let terminalWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 10/9 else 64/57) else
      if q=43 then 176/171 else if q=257 then 172/171 else largeWeight q
    ∀ (mode : Bool) {p q : ℕ} (_pr : p.Prime) (_n3 : p≠3) (_n31 : p≠31) (_n43 : mode=true → p≠43) (_q3 : q≠3) (_q31 : q≠31) (_dvd : q∣p+1) (_diff : terminalWeight mode q≠cap q),
    (1+1/(q:ℚ))*terminalWeight mode p≤terminalWeight mode q := by
  intro cap elevenWeight largeWeight terminalWeight mode p q pr n3 n31 n43 q3 q31 dvd diff
  by_cases special : q=11 ∨ q=43 ∨ q=257
  · have chk : (∀k : Fin 16, (q*k.val-1).Prime → (mode=true → q*k.val-1≠43) →
        (1+1/(q:ℚ))*terminalWeight mode (q*k.val-1)≤terminalWeight mode q) ∧
        2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1)≤terminalWeight mode q := by
      rcases special with rfl|rfl|rfl <;> cases mode <;> decide +kernel
    obtain ⟨k,hk⟩ := dvd
    have eq : p=q*k-1 := by omega
    by_cases low : k<16
    · have test := chk.1 ⟨k,low⟩
      change (q*k-1).Prime → (mode=true → q*k-1≠43) →
        (1+1/(q:ℚ))*terminalWeight mode (q*k-1)≤terminalWeight mode q at test
      rw [←eq] at test
      exact test pr n43
    · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
      rw [Nat.mul_comm q 16] at le
      have capP := (term_bounds mode pr n3 n31).2.trans (large_bounds pr n3 n31).2
      have bound := capP.trans (cap_mono chk.2.1 (by omega))
      exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans chk.2.2
  · simp only [not_or] at special
    have same : terminalWeight mode q=largeWeight q := by
      simp [terminalWeight,special.1,special.2.1,special.2.2]
    rw [same] at diff ⊢
    exact (mul_le_mul_of_nonneg_left (term_bounds mode pr n3 n31).2 (by positivity)).trans
      (large_step pr n3 n31 q3 q31 dvd diff)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem no_other_terminal :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let _terminalWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 10/9 else 64/57) else
      if q=43 then 176/171 else if q=257 then 172/171 else largeWeight q
    ∀ (mode : Bool) {T : Finset ℕ} {z : ℕ} (_hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31) (_closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) (_unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r) (_h11 : 11∈T) (_no7 : 7∉T) (_off43 : mode=true → 43∉T) (_off127 : mode=false → 127∉T) (_onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z) (_child : ∃c, c.Prime ∧ c≠2 ∧ c≠3 ∧ c∣z+1),
    (∏p∈T,(((p:ℚ)+1)/p))<9/8-1/32768 := by
  intro cap elevenWeight largeWeight terminalWeight mode T z hT closed unique h11 no7 off43 off127 onlyPay child
  classical
  obtain ⟨c,pr,n2,n3,cd⟩ := child
  have hb {p : ℕ} (hp : p∈T) :
      1+1/(p:ℚ)≤terminalWeight mode p ∧ terminalWeight mode p≤cap p := by
    obtain ⟨lo,hi⟩ := term_bounds mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
    exact ⟨lo,hi.trans (large_bounds (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2).2⟩
  obtain ⟨L,subL,leaf,path⟩ := component_frontier (terminalWeight mode)
    (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩) closed unique (fun _ h => hb h)
    (fun p hp q hq hd diff => term_step mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
      (fun m eq => off43 m (eq ▸ hp)) (hT q hq).2.2.1 (hT q hq).2.2.2 hd diff)
  let M := L.erase 11
  have subM : M⊆T := (erase_subset _ _).trans subL
  have mform {q : ℕ} (hq : q∈M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro r rp r2 rd
    have hL := mem_of_mem_erase hq
    have eq := leaf q hL r rp r2 rd
    rcases onlyPay q (subM hq) (eq ▸ rd) with e|e
    · exact (mem_erase.mp hq).1 e
    · exact n3 (leaf z (e ▸ hL) c pr n2 cd)
  let β (p : ℕ) := if p=7 ∨ (p=127 ∧ mode=false) then (1:ℚ) else terminalWeight mode p
  have same {q : ℕ} (hq : q∈M) : β q=terminalWeight mode q := by
    apply if_neg
    rintro (eq|⟨eq,m⟩)
    · exact no7 (eq ▸ subM hq)
    · exact off127 m (eq ▸ subM hq)
  have mer := mersenne_bound β M (fun q h => (hT q (subM h)).1) (fun _ h => mform h)
    (fun q h => by rw [same h]; exact ⟨lt_of_lt_of_le (by positivity) (hb (subM h)).1,(hb (subM h)).2⟩)
    (by cases mode <;> decide +kernel)
  have special : β 3*β 7*β 31*β 127=(if mode then (96/95:ℚ) else 1) := by
    cases mode <;> decide +kernel
  have equalprod := prod_congr (s₁:=M) (s₂:=M) rfl fun _ h => same h
  rw [equalprod,special] at mer
  have factor : (∏q∈L,terminalWeight mode q)≤terminalWeight mode 11*(∏q∈M,terminalWeight mode q) := by
    by_cases hv : 11∈L
    · exact le_of_eq (mul_prod_erase L (terminalWeight mode) hv).symm
    · have eq : M=L := erase_eq_of_notMem hv
      rw [eq]
      have atw : 1≤terminalWeight mode 11 := by cases mode <;> decide +kernel
      have nonneg : 0≤∏q∈L,terminalWeight mode q := prod_nonneg fun q h =>
        (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (subL h)).1
      simpa using mul_le_mul_of_nonneg_right atw nonneg
  have h11p : 0≤terminalWeight mode 11 := (by positivity : (0:ℚ)≤1+1/(11:ℚ)).trans (hb h11).1
  have final := (path.trans factor).trans (mul_le_mul_of_nonneg_left mer h11p)
  have numeric : terminalWeight mode 11*((if mode then (96/95:ℚ) else 1)*(2048/2047))<9/8-1/32768 := by
    cases mode <;> decide +kernel
  exact final.trans_lt numeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- If a near-nine-eighths component spends exactly one ternary unit at
eleven and exactly one at another prime, this other prime is 47 or 191. -/
theorem second_nine_eighths_payer {T : Finset ℕ} {z : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hz : z∈T) (hne : z≠11) (h11 : 11∈T) (vz : (z+1).factorization 3=1)
    (onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z)
    (low : (9/8-1/32768:ℚ)≤∏p∈T,(((p:ℚ)+1)/p))
    (high : (∏p∈T,(((p:ℚ)+1)/p))≤9/8+1/32768) : z=47 ∨ z=191 := by
  classical
  have noLarge := fun (large : 508≤z ∨ z=383) =>
    no_large_with_eleven_at_nine_eighths hT closed unique (Or.inl hz) large h11 onlyPay low high
  have small : z<508 := by by_contra! large; exact noLarge (Or.inl large)
  have n383 : z≠383 := fun eq => noLarge (Or.inr eq)
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have one {p : ℕ} (hp : p∈T) : 1≤f p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (hT p hp).1.pos
    dsimp [f]
    exact (le_div_iff₀ pos).mpr (by linarith)
  have subset_value {V : Finset ℕ} (v : V⊆T) : (∏p∈V,f p)≤∏p∈T,f p :=
    prod_le_prod_of_subset_of_one_le v (fun _ h => zero_le_one.trans (one (v h))) (fun _ h _ => one h)
  have not7 : 7∉T := by
    intro h7
    have s : ({7}:Finset ℕ)⊆T := by simpa using h7
    have h := (subset_value s).trans high
    norm_num [f] at h
  have n5 : z≠5 := by
    intro eq
    have s : ({5}:Finset ℕ)⊆T := by simpa [eq] using hz
    have h := (subset_value s).trans high
    norm_num [f] at h
  have n23 : z≠23 := by
    rintro rfl
    have s : ({11,23}:Finset ℕ)⊆T := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨h11,hz⟩
    have h := (subset_value s).trans high
    norm_num [f,Finset.prod_insert] at h
  have terminal : ∀r∈(z+1).primeFactors, r=2 ∨ r=3 := by
    intro r hr
    by_contra! bad
    have other : ∃c, c.Prime ∧ c≠2 ∧ c≠3 ∧ c∣z+1 :=
      ⟨r,Nat.prime_of_mem_primeFactors hr,bad.1,bad.2,Nat.dvd_of_mem_primeFactors hr⟩
    by_cases h43 : 43∈T
    · have not127 : 127∉T := by
        intro h127
        have s : ({11,43,127}:Finset ℕ)⊆T := by
          simp only [insert_subset_iff,singleton_subset_iff]
          exact ⟨h11,h43,h127⟩
        have h := (subset_value s).trans high
        norm_num [f,Finset.prod_insert] at h
      exact (not_lt_of_ge low) (no_other_terminal false hT closed unique h11 not7 (by simp) (fun _ => not127) onlyPay other)
    · exact (not_lt_of_ge low) (no_other_terminal true hT closed unique h11 not7 (fun _ => h43) (by simp) onlyPay other)
  have sn : z+1≠0 := by omega
  have div3 : 3∣z+1 := by
    simpa only [pow_one] using
      (Nat.prime_three.pow_dvd_iff_le_factorization sn).mpr (show 1≤(z+1).factorization 3 by omega)
  obtain ⟨k,hk⟩ := div3
  obtain ⟨e,he⟩ : ∃e,k=2^e := by
    apply two_pow_of_no_odd_prime
    intro r pr n2 rd
    have rs : r∣z+1 := rd.trans (Dvd.intro_left 3 hk.symm)
    have r3 := (terminal r (Nat.mem_primeFactors.mpr ⟨pr,rs,sn⟩)).resolve_left n2
    subst r
    have square : 3^2∣z+1 := by
      rw [hk]
      simpa only [pow_two] using mul_dvd_mul (dvd_refl 3) rd
    have two := (Nat.prime_three.pow_dvd_iff_le_factorization sn).mp square
    omega
  have form : z+1=3*2^e := hk.trans (by rw [he])
  have short : e<8 := by
    by_contra! big
    have lower := Nat.pow_le_pow_right (by decide : 0<2) big
    norm_num at lower
    omega
  have finite : ∀i:Fin 8, let p:=3*2^i.val-1
      p.Prime → p≠2 → p≠5 → p≠11 → p≠23 → p≠383 → p=47 ∨ p=191 := by decide +kernel
  have answer := finite ⟨e,short⟩
  change (3*2^e-1).Prime → 3*2^e-1≠2 → 3*2^e-1≠5 → 3*2^e-1≠11 → 3*2^e-1≠23 →
      3*2^e-1≠383 → 3*2^e-1=47 ∨ 3*2^e-1=191 at answer
  rw [show 3*2^e-1=z by omega] at answer
  exact answer (hT _ hz).1 (hT _ hz).2.1 n5 hne n23 n383

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- With exactly two valuation units in the component, its entire support
of 3-paying primes is eleven and one of the two specified terminal primes. -/
theorem classify_nine_eighths_component :
    let _cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    ∀ {T : Finset ℕ} (_hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31) (_closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) (_unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r) (_h11 : 11∈T) (_total : ∑p∈T,(p+1).factorization 3=2) (_low : (9/8-1/32768:ℚ)≤∏p∈T,(((p:ℚ)+1)/p)) (_high : (∏p∈T,(((p:ℚ)+1)/p))≤9/8+1/32768),
    ∃z∈T, (z=47 ∨ z=191) ∧ ∀p∈T, 3∣p+1 → p=11 ∨ p=z := by
  intro cap T hT closed unique h11 total low high
  classical
  let v (p : ℕ) := (p+1).factorization 3
  let V := T.erase 11
  have split := sum_erase_add T v h11
  have at11 : v 11=1 := by decide +kernel
  change ∑p∈T,v p=2 at total
  change (∑p∈V,v p)+v 11=∑p∈T,v p at split
  have sumV : ∑p∈V,v p=1 := by omega
  obtain ⟨z,hz,hn⟩ : ∃z∈V, v z≠0 := by
    by_contra! zero
    have eq := sum_eq_zero zero
    omega
  have cap := (single_le_sum (f:=v) (fun i _ => Nat.zero_le _) hz).trans_eq sumV
  have vz : v z=1 := by omega
  have splitZ := sum_erase_add V v hz
  have empty : ∑p∈V.erase z,v p=0 := by omega
  have hzt := mem_of_mem_erase hz
  have nz := (mem_erase.mp hz).1
  have support (p : ℕ) (hp : p∈T) (hd : 3∣p+1) : p=11 ∨ p=z := by
    by_contra! other
    have remain : p∈V.erase z := mem_erase.mpr ⟨other.2,mem_erase.mpr ⟨other.1,hp⟩⟩
    have zero := (single_le_sum (f:=v) (fun i _ => Nat.zero_le _) remain).trans_eq empty
    have pos : 0<v p := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    omega
  exact ⟨z,hzt,second_nine_eighths_payer hT closed unique hzt nz h11 vz support low high,support⟩

end E1052FiveLeaves


namespace E5RemainderLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Once the known nodes include every ternary donor, each remaining terminal
is Mersenne or has all of its odd successor factors in the known set. Two
different terminals use disjoint sets of these known nodes. -/
theorem remainder_bound :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    ∀ {Q K : Finset ℕ} (_sub : K⊆Q) (_valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (_paid : ∀ p∈Q,3∣p+1 → p∈K) (_closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) (_unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x),
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  intro abundance cap Q K sub valid paid closed unique
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,cap p := by
    apply path_bound g cap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    have either : q=3 ∨ q∈K := by simpa [N] using (hg p).2.1 he q pr q2 hd
    rcases either with rfl|hk
    · exact False.elim ((mem_sdiff.mp hpR).2 (paid p (rQ hpR) hd))
    · exact hk
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr))
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,cap p)*(∏p∈M,cap p)=∏p∈L,cap p := prod_filter_mul_prod_filter_not _ _ _
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)

end E5RemainderLeaves

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_mersenne :
    let smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}
    ∀ {p e : ℕ} (_h : p.Prime) (_eq : p+1=2^e) (_small : p<2^29-1),
    p∈smallMersenne := by
  intro smallMersenne p e h eq small
  have bound : e≤28 := by
    by_contra! large
    have w : (2:ℕ)^29≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  interval_cases e <;> first | decide +kernel | norm_num at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cap_anti :
    let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    ∀ {p q : ℕ} (_hp : 2≤p) (_h : p≤q),
    cap q≤cap p := by
  intro cap p q hp h
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem one_cap :
    let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    ∀ {p : ℕ} (_h : 2≤p),
    1≤cap p := by
  intro cap p h
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem base_product :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    ∀ {Q K : Finset ℕ} (_sub : K⊆Q) (_valid : ∀p∈Q,0<p) {p : ℕ} (_mem : p∈Q) (_outside : p∉K),
    abundance K*(((p:ℚ)+1)/p) ≤ abundance Q := by
  intro abundance Q K sub valid p mem outside
  have inclusion : insert p K⊆Q := insert_subset_iff.mpr ⟨mem,sub⟩
  have good (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    apply (one_le_div (show (0:ℚ)<q by exact_mod_cast valid q hq)).2
    linarith
  have h := prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) inclusion
    (fun _ hm => zero_le_one.trans (good _ (inclusion hm))) (fun _ hm _ => good _ hm)
  rw [prod_insert outside, mul_comm] at h
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem powers_form {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀ q, q.Prime → q≠2 → q∣p+1 → ¬q^2∣p+1) :
    let W := (p+1).primeFactors.erase 2
    p+1=2^(p+1).factorization 2*(∏ q∈W,q) := by
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with bad|good; exact False.elim (ne bad); omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have exp (q : ℕ) (hq : q∈(p+1).primeFactors.erase 2) : (p+1).factorization q=1 := by
    obtain ⟨h2, hf⟩ := mem_erase.mp hq
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have x := qp.factorization_pos_of_dvd pos d
    have y : ¬2≤(p+1).factorization q := fun high => simplicity q qp h2 d ((qp.pow_dvd_iff_le_factorization pos).2 high)
    omega
  have rem : (∏q∈(p+1).primeFactors.erase 2,q^(p+1).factorization q)=∏q∈(p+1).primeFactors.erase 2,q := by
    apply prod_congr rfl
    intro q hq
    rw [exp q hq,pow_one]
  have factor := mul_prod_erase (p+1).primeFactors (fun q:ℕ => q^(p+1).factorization q) htwo
  rw [all,rem] at factor
  exact factor.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Finite checks over subsets of the available parent labels and binary
exponents at most 31 certify a numerical bound for a fixed known set. -/
theorem finite_upper :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    let smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}
    let roots (K : Finset ℕ) : Finset ℕ := K.filter (fun q => ∀ p∈K,¬q∣p+1)
    ∀ {Q K D J : Finset ℕ} {hi : ℚ} (f : ℕ → ℕ) (_sub : K⊆Q) (_ban : Disjoint Q D) (_valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (_paid : ∀p∈Q,3∣p+1 → p∈K) (_closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) (_unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x) (_square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) (_high : abundance Q≤hi) (_Jpos : ∀p∈J,2≤p) (_sizes : ∀k∈roots K,2≤f k ∧ f k≤2^30) (_mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p)) (_cert : ∀W∈(roots K).powerset, ∀ wn : W.Nonempty, ∀e : Fin 32,
      let p := 2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨
        p%3≠1 ∨ ¬p.Prime),
    abundance Q ≤ abundance K*((∏q∈roots K,cap (f q))*((∏p∈J,cap p)*(536870912/536870908))) := by
  intro abundance cap smallMersenne roots Q K D J hi f sub ban valid paid closed unique square high Jpos sizes mers cert
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := remainder_bound sub valid paid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  have resp (p : ℕ) (hp : p∈H) :
      ∃q∈roots K,q∣p+1 ∧ f q≤p := by
    obtain ⟨q,hq,qd⟩ := (support p hp).1
    have r := subH hp
    have pq := (mem_sdiff.mp r).1
    have pk := (mem_sdiff.mp r).2
    have vu:=valid p pq
    let W := (p+1).primeFactors.erase 2
    have wmem : q∈W := mem_erase.mpr ⟨(valid q (sub hq)).2.1,
      Nat.mem_primeFactors.mpr ⟨(valid q (sub hq)).1,qd,by omega⟩⟩
    have wn : W.Nonempty := ⟨q,wmem⟩
    have subW : W⊆roots K := by
      intro x hx
      obtain ⟨hne,hf⟩:=mem_erase.mp hx
      have d:=Nat.dvd_of_mem_primeFactors hf
      have hk: x∈K := (support p hp).2 x (Nat.prime_of_mem_primeFactors hf) hne d
      exact mem_filter.mpr ⟨hk,unused p hp x hk d⟩
    have form := powers_form vu.1 vu.2.1 (fun u pu u2 ud => by
      by_cases h3:u=3
      · subst u; exact False.elim (pk (paid p pq ud))
      · exact square p pq u pu u2 h3 ud)
    change p+1=2^(p+1).factorization 2*(∏q∈W,q) at form
    have mk := W.min'_mem wn
    have fr := sizes _ (subW mk)
    refine ⟨_,subW mk,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mk),?_⟩
    by_contra! lt
    have prodPositive : 0<∏q∈W,q := prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos)
    have bpow := Nat.mul_le_mul_left (2^(p+1).factorization 2) (show 1≤∏q∈W,q by omega)
    simp only [Nat.mul_one] at bpow
    have ep : (p+1).factorization 2<32 := by
      by_contra! hh
      have z := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have res := cert W (mem_powerset.mpr subW) wn ⟨_,ep⟩
    change f (W.min' wn)≤2^(p+1).factorization 2*(∏q∈W,q)-1 ∨ _ at res
    have eq : 2^(p+1).factorization 2*(∏q∈W,q)-1=p := by omega
    simp only [eq] at res
    have rem := ok p r
    have nzero : p%3≠0 := by
      intro h
      exact vu.2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three vu.1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have no3 : ¬3∣p+1 := fun h => pk (paid p pq h)
    have residue : p%3=1 := by omega
    rcases res with v|v|v|v|v|v
    · omega
    · exact rem.1 v
    · exact rem.2.1 v
    · exact (not_lt_of_ge rem.2.2) v
    · exact v residue
    · exact v vu.1
  choose! g gr gd ge using resp
  have inj : Set.InjOn g ↑H := by
    intro x hx y hy eq
    exact uniq x hx y hy (g x) (mem_filter.mp (gr x hx)).1 (gd x hx) (eq ▸ gd y hy)
  have im : H.image g⊆roots K := by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
    exact gr p hp
  have hpBound : (∏p∈H,cap p)≤∏q∈roots K,cap (f q) := by
    calc _ ≤ ∏p∈H,cap (f (g p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p hp).two_le))
          (fun p hp => cap_anti (sizes _ (gr p hp)).1 (ge p hp))
      _ = ∏x∈H.image g,cap (f x) := (prod_image (f:=fun x : ℕ => cap (f x)) inj).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le im
         (fun _ hx => zero_le_one.trans (one_cap (sizes _ (im hx)).1)) (fun _ hx _ => one_cap (sizes _ hx).1)
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=cap) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,cap p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,cap p)*(∏p∈V,cap p)=∏p∈M,cap p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,cap p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤∏p∈roots K,cap (f p) := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (sizes p hp).1))
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace E5Payer47
open Finset E5RemainderLeaves
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node8 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,127} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47} : Finset ℕ)) (D:=({3,5,7,31,61,127} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 424 else if x=47 then 424 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node7 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,751,1033} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127} : Finset ℕ)) (D:=({3,5,7,31,61,751,1033} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 3723 else if x=47 then 3723 else if x=127 then 3723 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node6 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127,1033} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,751} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127,1033} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127,1033} : Finset ℕ)) (D:=({3,5,7,31,61,751} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=127 then 6209 else if x=1033 then 6209 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node5 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,751} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 1033∈Q
  · apply node6 v ?_ ban
    rw [show ({11,47,127,1033} : Finset ℕ)=insert 1033 ({11,47,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node7 v sub
    rw [show ({3,5,7,31,61,751,1033} : Finset ℕ)=insert 1033 ({3,5,7,31,61,751} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node4 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127,751} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,6007} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127,751} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127,751} : Finset ℕ)) (D:=({3,5,7,31,61,6007} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 21342 else if x=127 then 21342 else if x=751 then 21342 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node3 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127,751,6007} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127,751,6007} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127,751,6007} : Finset ℕ)) (D:=({3,5,7,31,61} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 52316 else if x=127 then 52316 else if x=6007 then 52316 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node2 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127,751} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 6007∈Q
  · apply node3 v ?_ ban
    rw [show ({11,47,127,751,6007} : Finset ℕ)=insert 6007 ({11,47,127,751} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node4 v sub
    rw [show ({3,5,7,31,61,6007} : Finset ℕ)=insert 6007 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node1 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 751∈Q
  · apply node2 v ?_ ban
    rw [show ({11,47,127,751} : Finset ℕ)=insert 751 ({11,47,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node5 v sub
    rw [show ({3,5,7,31,61,751} : Finset ℕ)=insert 751 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node0 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 127∈Q
  · apply node1 v ?_ ban
    rw [show ({11,47,127} : Finset ℕ)=insert 127 ({11,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node8 v sub
    rw [show ({3,5,7,31,61,127} : Finset ℕ)=insert 127 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_el : 11∈Q) (_z : 47∈Q) (_ban : Disjoint Q ({3,5,7,31,61}:Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v el z ban
  exact node0 v (by simp [insert_subset_iff,el,z]) ban

end E5Payer47

namespace E5Cubic191
open Finset E5RemainderLeaves
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node2 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=191) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,191} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,43,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,191} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,191} : Finset ℕ)) (D:=({3,5,7,31,43,61} : Finset ℕ)) (J:=({127,8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 420 else if x=191 then 420 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node1 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=191) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,43,191} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,43,191} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,43,191} : Finset ℕ)) (D:=({3,5,7,31,61} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=43 then 1742 else if x=191 then 1742 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node0 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=191) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,191} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 43∈Q
  · apply node1 v ?_ ban
    rw [show ({11,43,191} : Finset ℕ)=insert 43 ({11,191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node2 v sub
    rw [show ({3,5,7,31,43,61} : Finset ℕ)=insert 43 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=191) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_el : 11∈Q) (_z : 191∈Q) (_ban : Disjoint Q ({3,5,7,31,61}:Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v el z ban
  exact node0 v (by simp [insert_subset_iff,el,z]) ban

end E5Cubic191



namespace E5CubicObstruction

open Finset E5RemainderLeaves

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem small_primes_absent :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    ∀ {Q : Finset ℕ} (_ordinary : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (_eleven : 11∈Q) (_closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) (_hi : abundance Q≤9/8+1/(2:ℚ)^50),
    Disjoint Q ({3,5,7,31,61}:Finset ℕ) := by
  intro abundance Q ordinary eleven closed hi
  have at_least (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    have pos : 0<(q:ℚ) := by exact_mod_cast (ordinary q hq).1.pos
    apply (one_le_div pos).2
    linarith
  have too_large {p : ℕ} (hp : p∈Q)
      (large : 9/8+1/(2:ℚ)^50<abundance {11,p}) : False := by
    have sub : ({11,p}:Finset ℕ)⊆Q := by simp [insert_subset_iff,eleven,hp]
    have le : abundance {11,p}≤abundance Q :=
      prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) sub
        (fun _ hm => zero_le_one.trans (at_least _ (sub hm)))
        (fun _ hm _ => at_least _ hm)
    exact (not_lt_of_ge (le.trans hi)) large
  have excl : 31∉Q := fun h => too_large h (by decide +kernel)
  refine disjoint_left.mpr ?_
  intro p hp hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact (ordinary 3 hp).2.2 rfl
  · exact too_large hp (by decide +kernel)
  · exact too_large hp (by decide +kernel)
  · exact excl hp
  · exact excl (closed 61 hp 31 (by decide) (by decide) (by decide) (by decide))

end E5CubicObstruction

namespace E11NineEnd

open Finset E5RemainderLeaves

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_window :
    let NoLowWindow : Prop :=
      ∀T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ q≠3) → 11∈T →
        (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) →
        (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
        (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) →
        ((∑p∈T,(p+1).factorization 3)≤2) →
        ((∑p∈T,(p+1).factorization 3)=2 → (9/8:ℚ)≤∏q∈T,(1+1/(q:ℚ))) →
        ((9/8-1/32768:ℚ)≤∏q∈T,(1+1/(q:ℚ))) →
        ((∏q∈T,(1+1/(q:ℚ)))≤9/8+1/(2:ℚ)^50) → False
    let _abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    NoLowWindow := by
  intro NoLowWindow abundance T ordinary eleven closed unique square cost whenTwo low high
  have forma : (∏p∈T,(1+1/(p:ℚ)))=abundance T := by
    apply prod_congr rfl
    intro p hm
    have nz : (p:ℚ)≠0 := by exact_mod_cast (ordinary p hm).1.ne_zero
    field_simp
  rw [forma] at low high whenTwo
  have away := E5CubicObstruction.small_primes_absent ordinary eleven closed high
  have shape (p : ℕ) (hp : p∈T) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31 := by
    obtain ⟨pr,p2,p3⟩ := ordinary p hp
    refine ⟨pr,p2,p3,?_⟩
    rintro rfl
    exact disjoint_left.mp away hp (by decide)
  have weak : abundance T≤9/8+1/32768 := high.trans (by norm_num)
  by_cases two : (∑p∈T,(p+1).factorization 3)=2
  · obtain ⟨x,xm,which,support⟩ := E1052FiveLeaves.classify_nine_eighths_component
      shape closed unique eleven two low weak
    rcases which with rfl|rfl
    · exact E5Payer47.exclusion ⟨ordinary,support,closed,unique,square,whenTwo two,high⟩ eleven xm away
    · exact E5Cubic191.exclusion ⟨ordinary,support,closed,unique,square,whenTwo two,high⟩ eleven xm away
  · let v (p : ℕ) := (p+1).factorization 3
    have at11 : v 11=1 := by decide +kernel
    have s := sum_erase_add T v eleven
    change (∑p∈T,v p)≤2 at cost
    change ¬(∑p∈T,v p)=2 at two
    have empty : (∑p∈T.erase 11,v p)=0 := by omega
    have sole (p : ℕ) (hp : p∈T) (dd : 3∣p+1) : p=11 ∨ p=509 := by
      by_cases same : p=11
      · exact Or.inl same
      have pm := mem_erase.mpr ⟨same,hp⟩
      have le := single_le_sum (f:=v) (fun q _ => Nat.zero_le (v q)) pm
      have paid : 0<v p := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dd
      omega
    exact E1052FiveLeaves.no_large_with_eleven_at_nine_eighths shape closed unique (z:=509) (Or.inr rfl) (Or.inl (by decide))
      eleven sole low weak

end E11NineEnd

namespace E11ThreeTowerData


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_pos :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    0 < bump n := by
  intro bump n
  unfold bump
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_one :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    1 ≤ bump n := by
  intro bump n
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_spec :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  intro bump n
  unfold bump
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_anti :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ {a b : ℕ} (_h : a ≤ b),
    bump b ≤ bump a := by
  intro bump a b h
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corr_bounds :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u),
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  intro bump corr b u hb hu
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ (b u : ℕ),
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  intro bump corr b u
  simp [corr, bump, pow_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stage_data :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u) (_ob : Odd b),
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') := by
  intro bump corr b u hb hu ob
  exact ⟨(corr_bounds hb hu).2, b, u, ob, by omega, hu, reciprocal b u⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem step_scalar :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u c : ℕ} (_hu : 2 ≤ u) (_hc : 2^(b*u)+1 = (2^b+1)*c),
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  intro bump corr b u c hu hc
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    have spec (m : ℕ) : bump m*(2:ℚ)^m=(2:ℚ)^m+1 := bump_spec m
    simpa only [spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end E11ThreeTowerData


namespace E11TwoScalar
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_blocks (v t d : Fin 2→ℕ) (A F : Fin 2→ℚ)
    (pos : ∀i,1≤v i) (sumv : ∑i,v i=9) (degrees : (∑i,t i)+14=∑i,d i)
    (one : ∀i,1≤A i) (lower : ∀i,32/33≤F i)
    (value : ∀i,A i*F i*2^(d i)=(3:ℚ)^(v i)*2^(t i)) :
    ∀i, (v i=2 ∧ A i*F i=9/8) ∨ (v i=7 ∧ A i*F i=2187/2048) := by
  let k (x : ℕ) := if x=7 then 11 else 3*x/2
  have vs : v 0+v 1=9 := by simpa [Fin.sum_univ_two] using sumv
  have ds : (t 0+t 1)+14=d 0+d 1 := by simpa [Fin.sum_univ_two] using degrees
  have p0 := pos 0
  have p1 := pos 1
  have vs8 (i : Fin 2) : v i≤8 := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  have cap (i : Fin 2) : d i≤t i+k (v i) := by
    by_contra! huge
    have table : ∀x : Fin 9,1≤x.val →
        (3:ℚ)^x.val < (32/33)*(2:ℚ)^(k x.val+1) := by decide +kernel
    have small := table ⟨v i,by have := vs8 i; omega⟩ (pos i)
    have exp : (2:ℚ)^(t i+(k (v i)+1))≤2^(d i) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at exp
    have f := (lower i).trans (le_mul_of_one_le_left (by linarith [lower i] : 0≤F i) (one i))
    have comp := mul_le_mul_of_nonneg_right f (by positivity : (0:ℚ)≤2^(d i))
    rw [value i] at comp
    have a := mul_le_mul_of_nonneg_left exp (by norm_num : (0:ℚ)≤32/33)
    have b := mul_lt_mul_of_pos_right small (by positivity : (0:ℚ)<2^(t i))
    nlinarith only [a,b,comp]
  have c0 := cap 0
  have c1 := cap 1
  have ktbl : ∀x y : Fin 9,1≤x.val → 1≤y.val → x.val+y.val=9 →
      k x.val+k y.val≤14 ∧ (14≤k x.val+k y.val →
        (x.val=2 ∨ x.val=7) ∧ (y.val=2 ∨ y.val=7)) := by decide +kernel
  have tp := ktbl ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ p0 p1 vs
  change k (v 0)+k (v 1)≤14 ∧ _ at tp
  have enough : 14≤k (v 0)+k (v 1) := by omega
  have ks := tp.2 (show 14≤k (v 0)+k (v 1) from enough)
  change (v 0=2 ∨ v 0=7) ∧
      (v 1=2 ∨ v 1=7) at ks
  have eqs (i : Fin 2) : d i=t i+k (v i) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  intro i
  have e := value i
  rw [eqs,pow_add] at e
  have cancel : A i*F i*(2:ℚ)^(k (v i))=(3:ℚ)^(v i) := by
    apply mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
    nlinarith only [e]
  have options : v i=2 ∨ v i=7 := by
    fin_cases i
    · exact ks.1
    · exact ks.2
  rcases options with h|h
  · exact Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩
  · exact Or.inr ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem window {A F R : ℚ} (a : 0≤A) (b : A≤2) (_r : R≤2) (v : A*F=R)
    (f1 : F≤1+1/(2:ℚ)^51) (f2 : 1≤(1+1/(2:ℚ)^51)*F) :
    R-1/(2:ℚ)^50≤A ∧ A≤R+1/(2:ℚ)^50 := by
  have h1 := mul_le_mul_of_nonneg_left f1 a
  have h2 := mul_le_mul_of_nonneg_left f2 a
  norm_num at h1 h2 ⊢
  constructor <;> nlinarith only [v,h1,h2,b,_r]

end E11TwoScalar

namespace EvenTower
open Finset E11ThreeTowerData
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_stages (Q : Finset ℕ) {b r : ℕ} (ob : Even b) (skip : mersenne (b+1)∉Q) (orr : Odd r)
    (hb : 51≤b) (hr : 2≤r) :
    ∃ (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ),
      1*(∏i,C i)=2^(b*r)+1 ∧ (∑i,d i)=b*r ∧
      (C 0:ℚ)*1=F 0*(2:ℚ)^(d 0) ∧
      (∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) ∧
      (∀i,32/33≤F i) ∧
      (∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Even b ∧ mersenne (b+1)∉Q ∧ 3≤b ∧ 2≤u ∧
        1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) ∧
      (∀i,F i≤1+1/(2:ℚ)^51) ∧ (∀i,1≤(1+1/(2:ℚ)^51)*F i) ∧ 1<F 0 ∧ C 0=2^b+1 := by
  let bump (n : ℕ) : ℚ := 1+1/(2:ℚ)^n
  let corr (b u : ℕ) : ℚ := bump (b*u)/bump b
  let c0 := 2^b+1
  have h0 : 2^b+1=1*c0 := by simp [c0]
  obtain ⟨c1,h1⟩ := extract_step b orr
  have l1 := le_mul b hr
  let C : Fin 2 → ℕ := ![c0,c1]
  let d : Fin 2 → ℕ := ![b,b*r-b]
  let F : Fin 2 → ℚ := ![bump b,corr b r]
  have tel : 1*(c0*c1)=2^(b*r)+1 := by rw [←mul_assoc,←h0,←h1]
  have zeroScalar : (c0:ℚ)*1=bump b*(2:ℚ)^b := by
    have spec : bump b*(2:ℚ)^b=(2:ℚ)^b+1 := bump_spec b
    rw [spec,mul_comm]
    exact_mod_cast h0.symm
  have haveFirst : (32/33:ℚ)≤bump b := (by norm_num : (32/33:ℚ)≤1).trans (bump_one b)
  have nextUpper {d u : ℕ} (hd : 51≤d) (hu : 2≤u) : corr d u≤bump 51 :=
    (corr_bounds (by omega : 5≤d) hu).2.trans (bump_one 51)
  have nextLower {d u : ℕ} (hd : 51≤d) : 1≤bump 51*corr d u := by
    have pos : 0≤corr d u := by unfold corr; exact div_nonneg (bump_pos _).le (bump_pos _).le
    calc 1 ≤ bump (d*u) := bump_one _
         _ = bump d*corr d u := by
           have nz : bump d≠0 := (bump_pos d).ne'
           unfold corr
           field_simp [nz]
         _ ≤ bump 51*corr d u := mul_le_mul_of_nonneg_right (bump_anti hd) pos
  refine ⟨C,d,F,?_,?_,zeroScalar,?_,?_,?_,?_,?_,?_,rfl⟩
  · simpa [C,Fin.prod_univ_two,Nat.mul_assoc] using tel
  · simp [d,Fin.sum_univ_two]
    omega
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact step_scalar hr h1
  · intro i
    fin_cases i <;> first | exact haveFirst | exact (corr_bounds (by omega : 5≤b) hr).1
  · intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact ⟨(corr_bounds (b:=b) (by omega) hr).2,b,r,ob,skip,by omega,hr,reciprocal b r⟩
  · intro i
    change F i≤bump 51
    fin_cases i <;> first | exact bump_anti hb | exact nextUpper hb hr
  · intro i
    change 1≤bump 51*F i
    fin_cases i
    · exact one_le_mul_of_one_le_of_one_le (bump_one 51) (bump_one b)
    · exact nextLower hb
  · change 1 < 1+1/(2:ℚ)^b
    have pp : (0:ℚ)<1/(2:ℚ)^b := by positivity
    linarith


end EvenTower

namespace EvenForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent (component_set component_primes component_factorization)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem unique_root {I : Type*} [Fintype I] [DecidableEq I] {S q : ℕ}
    (C : I → ℕ) (hprod : 1*∏ i,C i =S) (hq : q.Prime) (_hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣ ∏ i,C i := (hq.dvd_mul.mp hS).resolve_left
    hq.not_dvd_one
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact ((mul_dvd_mul hj hi).trans hd).mul_left 1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem membership_partition {I : Type*} {Q : Finset ℕ} {S : ℕ} (T : I → Finset ℕ)
    (up : ∀ q∈Q, q∣S ∨ ∃ r∈Q, q∣r+1 ∧ q<r)
    (root : ∀ q∈Q, q∣S → ∃! i, q∈T i)
    (edge : ∀ i, ∀ q∈Q, ∀ r∈Q, q∣r+1 → (q∈T i ↔ r∈T i)) :
    ∀ q∈Q, ∃! i, q∈T i := by
  classical
  intro q hq
  by_contra bad
  let Z := Q.filter (fun x => ¬∃! i, x∈T i)
  have hZ : Z.Nonempty := ⟨q,mem_filter.mpr ⟨hq,bad⟩⟩
  let m := Z.max' hZ
  obtain ⟨hmQ,hm⟩ := mem_filter.mp (Z.max'_mem hZ)
  change ¬∃! i,m∈T i at hm
  rcases up m hmQ with hs | ⟨r,hr,hd,hmr⟩
  · exact hm (root m hmQ hs)
  have hgood : ∃! i,r∈T i := by
    by_contra hn
    have hrZ : r∈Z := mem_filter.mpr ⟨hr,hn⟩
    exact (not_le_of_gt hmr) (Z.le_max' r hrZ)
  obtain ⟨i,hi,uniq⟩ := hgood
  exact hm ⟨i,(edge i m hmQ r hr hd).mpr hi,
    fun j hj => uniq j ((edge j m hmQ r hr hd).mp hj)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem grouped {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*32768*(∏ q∈Q,(q+1))=2^(a+1)*19683*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : 1*∏ i,C i=2^a+1) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) := by
  classical
  let S := 2^a+1
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣19683 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=9) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,_,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    change C i∣2^a+1
    rw [←src]
    exact (dvd_prod_of_mem C (mem_univ i)).mul_left 1
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*19683*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^15 at hh
        exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow hh)))
    · obtain ⟨r,hr,hd⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have h2 := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ r hr).1 (hQ r hr).2.1 hd
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨r,hr,hd,by omega⟩
  have ru (q : ℕ) (hq : q∈Q) (hs : q∣S) : ∃! i, q∈T i := by
    obtain ⟨i,hi,hu⟩ := unique_root C src (hQ q hq).1 (hQ q hq).2.2 hs
      (sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2))
    exact ⟨i,(rootT i q hq hs).mpr hi,fun j hj => hu j ((rootT j q hq hs).mp hj)⟩
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),?_,?_,qU⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by dsimp [S]; positivity)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣(2^a+1)*32768*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨32768,by change (2^a+1)*32768*(∏ q∈Q,(q+1))=((2^a+1)*(∏ q∈Q,(q+1)))*32768; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end EvenForest

namespace EvenForest

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
    (sub : ∀ i,T i ⊆ Q) (part : ∀ q∈Q, ∃! i,q∈T i) (f : ℕ → ℕ) :
    (∏ i, ∏ q∈T i,f q) = ∏ q∈Q,f q := by
  classical
  let color (q : ℕ) := if h : q∈Q then (part q h).choose else (0:Fin 2)
  have hc (q : ℕ) (hq : q∈Q) : q∈T (color q) := by simpa [color,hq] using (part q hq).choose_spec.1
  have fiber (i : Fin 2) : T i=Q.filter (fun q => color q=i) := by
    ext q
    constructor
    · intro hq
      have hQ := sub i hq
      exact mem_filter.mpr ⟨hQ,(part q hQ).unique (hc q hQ) hq⟩
    · intro h
      obtain ⟨hQ,e⟩ := mem_filter.mp h
      exact e ▸ hc q hQ
  simp_rw [fiber]
  exact Finset.prod_fiberwise_of_maps_to (g:=color) (t:=univ) (fun q _ => mem_univ _) f

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem val_mul {x y : ℕ} (h : 0<x) (k : 0<y) (p : ℕ) :
    (x*y).factorization p=x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul h.ne' k.ne',Finsupp.add_apply]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 1*(∏i,X i)*32768=2^(a+1)*19683*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+14=a ∧ (∑i,(X i).factorization 3)=9 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (1:ℕ).factorization p+(∑i,(X i).factorization p)+(32768:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(19683:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (1*(∏i,X i)*32768).factorization p=(2^(a+1)*19683*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (1:ℕ).factorization 2=0 by decide +kernel, show (32768:ℕ).factorization 2=15 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (19683:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (1:ℕ).factorization 3=0 by decide +kernel, show (32768:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (19683:ℕ).factorization 3=9 by decide +kernel] at hthree
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance_lt_three_halves {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime)
    (E : (2^a+1)*32768*(∏ q∈Q,(q+1))=2^(a+1)*19683*(∏q∈Q,q)) :
    (∏q∈Q,(1+1/(q:ℚ)))<3/2 := by
  have hp : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).pos
  rw [abundance hQ]
  apply (div_lt_iff₀ (by exact_mod_cast hp)).mpr
  have bound : 2*(∏ q∈Q,(q+1)) < 3*(∏ q∈Q,q) := by
    by_contra! bad
    have sm : 2*(2^(a+1)*19683) < 3*((2^a+1)*32768) := by rw [pow_succ]; omega
    have lt := Nat.mul_lt_mul_of_pos_right sm hp
    have ge := Nat.mul_le_mul_left ((2^a+1)*32768) bad
    nlinarith only [lt,ge,E]
  have cast : (2:ℚ)*((∏q∈Q,(q+1) : ℕ):ℚ)<3*((∏q∈Q,q : ℕ):ℚ) := by exact_mod_cast bound
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem data {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3)

    (E : (2^a+1)*32768*(∏ q∈Q,(q+1))=2^(a+1)*19683*(∏ q∈Q,q))
    (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ)
    (src : 1*(∏i,C i)=2^a+1) (degree : (∑i,d i)=a)
    (head : (C 0:ℚ)*1=F 0*(2:ℚ)^(d 0))
    (subsequent : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) (upper : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Even b ∧ mersenne (b+1)∉Q ∧ 3≤b ∧ 2≤u ∧
      1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
 (above : 1<F 0) (small : F 0≤1+1/(2:ℚ)^51) :
    ∃ (T : Fin 2→Finset ℕ) (v : Fin 2→ℕ),
      (∀i,T i⊆Q) ∧ (∀q∈Q,∃!i,q∈T i) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      (∑i,v i)=9 ∧
      (∀i,(∑q∈T i,(q+1).factorization 3)+0≤v i) ∧
      (∀i,1≤(∏ p ∈ T i,(((p:ℚ)+1)/p)) ∧ (∏ p ∈ T i,(((p:ℚ)+1)/p))<2) ∧
      (∀i,let X:=(∏ p ∈ T i,(((p:ℚ)+1)/p))*F i
        (v i=2 ∧ X=9/8) ∨ (v i=7 ∧ X=2187/2048)) ∧
      (∀q : ℕ,q.Prime → q≠2 → q≠3 → q∣C 0 → q∈T 0) := by
  classical
  obtain ⟨T,sub,part,fac,closed,unique⟩ := grouped hQ E C src
  let X (i : Fin 2) := C i * ∏ q∈T i,(q+1)
  let t (i : Fin 2) := (X i).factorization 2
  let g (i : Fin 2) := (X i).factorization 3
  let v (i : Fin 2) := g i
  let A (i : Fin 2) : ℚ := ∏ q∈T i,(1+1/(q:ℚ))
  have cpos (i : Fin 2) : 0<C i := by
    have h : C i∣2^a+1 := by rw [←src]; exact (dvd_prod_of_mem C (mem_univ i)).mul_left 1
    exact Nat.pos_of_dvd_of_pos h (by positivity)
  have xpos (i : Fin 2) : 0<X i :=
    Nat.mul_pos (cpos i) (Finset.prod_pos fun q _ => by omega)
  have ef : 1*(∏i,X i)*32768=2^(a+1)*19683*(∏q∈Q,q) := by
    have hc : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,split_product sub part]
    calc _ = (1*∏i,C i)*32768*(∏q∈Q,(q+1)) := by rw [hc]; ring
         _ = _ := by rw [src,E]
  obtain ⟨sum2,sum3⟩ := budgets hQ X xpos ef
  have sumv : (∑i,v i)=9 := sum3
  have sumd : (∑i,t i)+14=∑i,d i := by rw [degree]; exact sum2
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 2) : 1≤A i := Finset.one_le_prod (fun q _ => one q)
  have hA3 (i : Fin 2) : A i<3/2 :=
    (Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ)) (sub i)
      (fun q _ => by positivity) (fun q _ _ => one q)).trans_lt
        (abundance_lt_three_halves (fun q hq => (hQ q hq).1) E)
  have hAl (i : Fin 2) : A i<2 := (hA3 i).trans (by norm_num)
  have raw (i : Fin 2) : A i*(C i:ℚ)=3^(g i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := Finset.prod_pos (fun q hq => (hQ q (sub i hq)).1.pos)
    have he : (C i:ℚ)*((∏q∈T i,(q+1) : ℕ):ℚ) =
        (2:ℚ)^(t i)*3^(g i)*((∏q∈T i,q : ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [abundance (fun q hq => (hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [he]
  have value (i : Fin 2) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    by_cases h : i=0
    · subst i
      rw [mul_one] at head
      rw [mul_assoc, ←head]
      exact raw 0
    · rw [mul_assoc,←subsequent i h]
      exact raw i
  have positive (i : Fin 2) : 1≤v i := by
    by_cases hi : i=0
    · subst i
      by_contra! hz
      have eq := value 0
      rw [show v 0=0 by omega,pow_zero,one_mul] at eq
      have gt : 1<A 0*F 0 := above.trans_le (le_mul_of_one_le_left (by linarith) (hA 0))
      have ub : A 0*F 0<2 := by
        have h := mul_le_mul_of_nonneg_left small (zero_le_one.trans (hA 0))
        have lim := hA3 0
        norm_num at h lim
        linarith
      by_cases hd : d 0 < t 0
      · have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : d 0+1≤t 0)
        rw [pow_succ,←eq] at h
        exact (not_le_of_gt (mul_lt_mul_of_pos_right ub (by positivity : (0:ℚ)<2^(d 0)))) (by simpa [mul_comm] using h)
      · have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : t 0≤d 0)
        have big := mul_lt_mul_of_pos_right gt (by positivity : (0:ℚ)<2^(d 0))
        linarith
    obtain ⟨hF,b,u,hbo,hskip,hb,hu,he⟩ := tail i hi
    by_contra! hn
    have hz : (X i).factorization 3=0 := by simpa [v,g,hi] using (show v i=0 by omega)
    have hclosed : ∀p∈T i,∀q,q.Prime → q≠2 → q∣p+1 → q∈T i := by
      intro p hp q pr h2 hdiv
      by_cases h3 : q=3
      · subst q
        have hd : 3∣X i :=
          (hdiv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)).mul_left (C i)
        have hbad := Nat.prime_three.factorization_pos_of_dvd (xpos i).ne' hd
        omega
      · exact closed i p hp q pr h2 h3 hdiv
    have obs : A i ≠ 1/F i := by
      rw [he]
      exact ForestMersenneTail.no_zero_forest hbo hb hu (T i) (fun h => hskip (sub i h))
        (fun q hq => ⟨(hQ q (sub i hq)).1,(hQ q (sub i hq)).2.1⟩) hclosed
        (fun q hq p hp r hr => unique q (sub i hq) p (sub i hp) r (sub i hr))
    exact (not_le_of_gt hn) (FourGeometricBlocks.positive_charge (hA i) (hAl i)
      (by linarith [upper i]) hF (value i) obs)
  have squares (i : Fin 2) (p : ℕ) (hp : p∈T i) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (q3 : q≠3)
      (_ : q∣p+1) : ¬q^2∣p+1 := by
    intro bad
    have off : q∉({3}:Finset ℕ) := by simpa using q3
    have bk : ∀r, r.Prime → r∣19683 → r∈({3}:Finset ℕ) :=
      prime_dvd_prime_pow (e:=9) Nat.prime_three
    have pair (r : ℕ) (hr : r∈Q) := And.intro (hQ r hr).1 (hQ r hr).2.1
    have dv := (show q*q∣p+1 by simpa [pow_two] using bad).trans
      (dvd_prod_of_mem (fun q : ℕ => q+1) (sub i hp))
    exact S_sq pair bk E pr q2 off (dv.mul_left _)
  have actual (i : Fin 2) : A i=(∏ p ∈ T i,(((p:ℚ)+1)/p)) := by
    apply Finset.prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (hQ q (sub i hq)).1.ne_zero
    field_simp
  have scalar := E11TwoScalar.two_blocks v t d A F positive sumv sumd hA upper value
  refine ⟨T,v,sub,part,closed,unique,squares,sumv,?_,?_,?_,?_⟩
  · intro i
    have pp : (∏q∈T i,(q+1))≠0 := (Finset.prod_pos (fun q _ => by omega)).ne'
    change (∑q∈T i,(q+1).factorization 3)+0≤(X i).factorization 3
    dsimp only [X]
    rw [Nat.factorization_mul (cpos i).ne' pp,Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q _ => by omega)]
    omega
  · intro i; rw [←actual]; exact ⟨hA i,hAl i⟩
  · intro i; rw [←actual]; exact scalar i
  · intro q pr h2 h3 dvd
    have hd : q ∣ X 0 := dvd.trans (dvd_mul_right _ _)
    have f := fac 0
    change X 0=2^(t 0)*3^(g 0)*(∏p∈T 0,p) at f
    rw [f] at hd
    rcases pr.dvd_mul.mp hd with h | h
    · rcases pr.dvd_mul.mp h with h | h
      · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)))
      · exact False.elim (h3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow h)))
    · obtain ⟨p,pm,pd⟩ := (pr.prime.dvd_finsetProd_iff _).mp h
      exact ((Nat.prime_dvd_prime_iff_eq pr (hQ p (sub 0 pm)).1).mp pd).symm ▸ pm

end EvenForest


namespace EvenPair
open Finset E5RemainderLeaves

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem impossible {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (eleven : 11∈Q) (no31 : 31∉Q)
    (E : (2^a+1)*32768*(∏q∈Q,(q+1))=2^(a+1)*19683*(∏q∈Q,q))
    (C d : Fin 2→ℕ) (F : Fin 2→ℚ) (source : 1*(∏i,C i)=2^a+1) (degrees : (∑i,d i)=a)
    (head : (C 0:ℚ)*1=F 0*(2:ℚ)^(d 0)) (next : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i))
    (lowerF : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃b u : ℕ,Even b ∧ mersenne (b+1)∉Q ∧ 3≤b ∧ 2≤u ∧
         1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (upperF : ∀i,F i≤1+1/(2:ℚ)^51) (recipF : ∀i,1≤(1+1/(2:ℚ)^51)*F i) (above : 1<F 0)
    (seed : ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q∣C 0 ∧ 3∣q+1 ∧ 4∣q-1) : False := by
  classical
  obtain ⟨T,v,sub,part,closed,unique,square,sumv,spend,arange,rates,root0⟩ :=
    EvenForest.data hQ E C d F source degrees head next lowerF tail above (upperF 0)
  let A (i : Fin 2) := ∏ p ∈ T i,(((p:ℚ)+1)/p)
  let W (i : Fin 2) := ∑q∈T i,(q+1).factorization 3
  obtain ⟨i,has,_⟩ := part 11 eleven
  have ord (q : ℕ) (hq : q∈T i) := hQ q (sub i hq)
  have uniq (q : ℕ) (hq : q∈T i) (p : ℕ) (hp : p∈T i) (r : ℕ) (hr : r∈T i) :=
    unique q (sub i hq) p (sub i hp) r (sub i hr)
  have form : (∏q∈T i,(1+1/(q:ℚ)))=A i := by
    apply prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (ord q hq).1.ne_zero
    field_simp
  rcases rates i with ⟨hc,val⟩ | ⟨_,val⟩
  · have win := E11TwoScalar.window (zero_le_one.trans (arange i).1) (arange i).2.le
      (by norm_num : (9/8:ℚ)≤2) val (upperF i) (recipF i)
    have sp := spend i
    have cost : W i≤2 := by change W i+0≤v i at sp; omega
    apply E11NineEnd.no_window (T i) ord has (closed i) uniq (square i) cost
    · intro w2
      have ni : i≠0 := by
        intro eq
        obtain ⟨q,qp,q2,q3,qc,qpay,mod4⟩ := seed
        have here : q∈T i := by rw [eq]; exact root0 q qp q2 q3 qc
        have shape (p : ℕ) (pm : p∈T i) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31 :=
          ⟨(ord p pm).1,(ord p pm).2.1,(ord p pm).2.2,by rintro rfl; exact no31 (sub i pm)⟩
        obtain ⟨z,_,hz,payers⟩ := E1052FiveLeaves.classify_nine_eighths_component shape (closed i) uniq has w2
          (by change 9/8-1/32768≤A i; linarith [win.1])
          (by change A i≤9/8+1/32768; linarith [win.2])
        rcases payers q here qpay with hq | hq <;> omega
      rw [form]
      have mon := mul_le_mul_of_nonneg_left (tail i ni).1 (zero_le_one.trans (arange i).1)
      change A i*F i=9/8 at val
      change A i*F i≤A i*1 at mon
      linarith
    · rw [form]; linarith [win.1]
    · exact form ▸ win.2
  · have win := E11TwoScalar.window (zero_le_one.trans (arange i).1) (arange i).2.le
      (by norm_num : (2187/2048:ℚ)≤2) val (upperF i) (recipF i)
    have inc : ({11}:Finset ℕ)⊆T i := by simpa using has
    have bound : (1+1/(11:ℚ))≤∏ q∈T i,(1+1/(q:ℚ)) := by
      simpa using (prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ)) inc
        (fun _ _ => by positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity)))
    rw [form] at bound
    linarith [win.2]


end EvenPair
namespace EvenPair
theorem one_ne_neg_one_zmod {z : ℕ} (hz : 2 < z) : (1 : ZMod z) ≠ -1 := by
  intro h3
  have h5 : ((2 : ℕ) : ZMod z) = 0 := by
    push_cast
    linear_combination h3
  have h6 := (ZMod.natCast_eq_zero_iff 2 z).mp h5
  exact absurd (Nat.le_of_dvd (by norm_num) h6) (by omega)

theorem two_pow_eq_neg_one {z a : ℕ} (hd : z ∣ 2 ^ a + 1) : (2 : ZMod z) ^ a = -1 := by
  have h1 : ((2 ^ a + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem two_pow_succ_dvd_sub_one {p a s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ a + 1)
    (hs : 2 ^ s ∣ a) : 2 ^ (s + 1) ∣ p - 1 := by
  obtain ⟨t, rfl⟩ := hs
  have := Fact.mk hp
  have hp2' : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hne := one_ne_neg_one_zmod hp2'
  have ha := two_pow_eq_neg_one hd
  have h1 : ((2 : ZMod p) ^ t) ^ (2 ^ s) = -1 := by
    rw [← pow_mul, mul_comm]
    exact ha
  have h2 : ((2 : ZMod p) ^ t) ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, h1]
    norm_num
  have hord : orderOf ((2 : ZMod p) ^ t) = 2 ^ (s + 1) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow
    · rw [h1]
      exact fun h => hne h.symm
    · exact h2
  have hy0 : (2 : ZMod p) ^ t ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at h1
    exact one_ne_zero (neg_eq_zero.mp h1.symm)
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hy0

theorem two_pow_mod_three_even {m : ℕ} (hm : m % 2 = 0) : (2 ^ m + 1) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  rw [pow_mul]
  have h4 : ∀ t : ℕ, (2 ^ 2) ^ t % 3 = 1 := fun t => by
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have := h4 k
  omega

theorem no_factorization {a b m : ℕ} {Q : Finset ℕ}
    (hq : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) (eleven : 11∈Q) (no31 : 31∉Q)
    (E : (2^a+1)*32768*(∏q∈Q,(q+1))=2^(a+1)*19683*(∏q∈Q,q))
    (eq : a=b*m) (ev : Even b) (hb : 51≤b) (om : Odd m) (hm : 2 ≤ m) : mersenne (b+1)∈Q := by
  by_contra skip
  obtain ⟨C,d,F,src,deg,head,nxt,lo,tail,hi,recip,above,init⟩ := EvenTower.two_stages Q ev skip om hb hm
  rw [eq] at E
  apply impossible hq eleven no31 E C d F src deg head nxt lo tail hi recip above
  have evmod : b%2=0 := Nat.even_iff.mp ev
  obtain ⟨q,qp,qd,qr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ (two_pow_mod_three_even evmod)
  have q2 : q≠2 := by
    intro h; subst q
    have h2 : 2∣2^b := dvd_pow_self _ (by omega)
    omega
  refine ⟨q,qp,q2,by omega,init ▸ qd,by omega,?_⟩
  exact two_pow_succ_dvd_sub_one (s:=1) qp q2 qd (by simpa using (even_iff_two_dvd.mp ev))
end EvenPair
namespace EvenPair
open Finset
theorem restore {a : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (eqn : (2^a+1)*2^20*(∏p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏p∈U,p)) :
    let Q := insert 11 (insert 23 U)
    (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) ∧ 11∈Q ∧ 31∉Q ∧
    (2^a+1)*32768*(∏q∈Q,(q+1))=2^(a+1)*19683*(∏q∈Q,q) := by
  intro Q
  have n11 : 11∉U := fun h => (pr 11 h).2.2.1 rfl
  have n23 : 23∉U := fun h => (pr 23 h).2.2.2.1 rfl
  have n31 : 31∉U := fun h => (pr 31 h).2.2.2.2.2.1 rfl
  have n11' : 11∉insert 23 U := by simp [n11]
  refine ⟨?_,by simp [Q],by simpa [Q] using n31,?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · decide
    rcases mem_insert.mp hq with rfl | hq
    · decide
    obtain ⟨pp,p2,_,_,_,_,ban⟩ := pr q hq
    refine ⟨pp,p2,?_⟩
    rintro rfl
    exact ban (by decide)
  · simp only [Q,prod_insert n11',prod_insert n23]
    norm_num at eqn ⊢
    nlinarith only [eqn]

theorem m257_composite : ¬ (mersenne 257).Prime := by
  unfold mersenne
  rw [show (257 : ℕ) = 256+1 by decide, pow_succ]
  exact Nat.not_prime_of_dvd_of_lt (m := 535006138814359) (by decide) (by decide) (by decide)

theorem m65537_composite : ¬ (mersenne 65537).Prime := by
  unfold mersenne
  rw [show (65537 : ℕ) = 256*256+1 by decide, pow_succ, pow_mul]
  exact Nat.not_prime_of_dvd_of_lt (m := 513668017883326358119) (by decide) (by decide) (by decide)

theorem split_even {a : ℕ} {U : Finset ℕ} (ha : 16≤a)
    (pr : ∀p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (eqn : (2^a+1)*2^20*(∏p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏p∈U,p))
    (div32 : 32∣a) (mod32 : a%64≠32) :
    (∃k : ℕ,a=2^k) ∨ (∃j m : ℕ, 5 ≤ j ∧ 1 < m ∧ Odd m ∧ a=2^(2^j)*m ∧ (2^(2^j)+1).Prime ∧
      ∀d : ℕ, d ∣ m → d < m → mersenne (2^(2^j)*d+1)∈U) := by
  obtain ⟨k,m,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
  by_cases small : m=1
  · exact Or.inl ⟨k,by simpa [small] using eq⟩
  have om := Nat.odd_iff.mp odd
  have kg : 6≤k := by
    by_contra! h
    interval_cases k <;> norm_num at eq <;> omega
  have b0 : 64≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) kg
  have eb : Even (2^k) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  obtain ⟨hq,h11,no31,E⟩ := restore pr eqn
  have force (d : ℕ) (div : d ∣ m) (lt : d < m) : mersenne (2^k*d+1)∈U := by
    obtain ⟨r,eqr⟩ := div
    obtain ⟨od,orr⟩ := Nat.odd_mul.mp (eqr ▸ odd)
    have dr := Nat.odd_iff.mp od
    have rr : 2 ≤ r := by
      by_contra! h
      interval_cases r <;> simp_all
    have le : 2^k≤2^k*d := (Nat.le_mul_of_pos_right _ (by omega : 0<d))
    have mem := no_factorization hq h11 no31 E (by rw [eq,eqr]; ring : a=(2^k*d)*r)
      (eb.mul_right d) (by omega) orr rr
    have high : 32≤2^(2^k*d+1) := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤2^k*d+1)
    have size := succ_mersenne (2^k*d+1)
    simp only [mem_insert] at mem
    rcases mem with h|h|h <;> first | exact h | omega
  have hi : 1 < m := by omega
  have first := force 1 (one_dvd m) hi
  rw [mul_one] at first
  have fp := Nat.Prime.of_mersenne (pr _ first).1
  obtain ⟨j,jk⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : k≠0) fp
  have j5 : 5 ≤ j := by
    by_contra! h
    have pm := (pr _ first).1
    interval_cases j <;> norm_num at jk
    · omega
    · omega
    · omega
    · subst k
      exact m257_composite pm
    · subst k
      exact m65537_composite pm
  subst k
  exact Or.inr ⟨j,m,j5,hi,odd,eq,fp,force⟩
end EvenPair
end OMA.ThirteenComposite
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p) →
    (∃! q : ℕ, q∈U ∧ 11∣q+1) →
    (∀ d ∈ ({7, 8, 211, 251, 421, 443, 461, 499, 509, 541, 557, 569, 577, 607, 641, 659, 661, 669, 713, 727, 807, 809, 821, 877} : Finset ℕ), a % (2*d) ≠ d) →
    32 ∣ a → (∃k : ℕ,a=2^k) → a ≤ M

def H2 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p) →
    (∃! q : ℕ, q∈U ∧ 11∣q+1) →
    (∀ d ∈ ({7, 8, 211, 251, 421, 443, 461, 499, 509, 541, 557, 569, 577, 607, 641, 659, 661, 669, 713, 727, 807, 809, 821, 877} : Finset ℕ), a % (2*d) ≠ d) →
    32 ∣ a → (∃j m : ℕ, 5 ≤ j ∧ 1 < m ∧ Odd m ∧ a=2^(2^j)*m ∧ (2^(2^j)+1).Prime ∧ ∀d : ℕ, d ∣ m → d < m → mersenne (2^(2^j)*d+1)∈U) → a ≤ M

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2 := by
  rintro ⟨A,pure⟩ ⟨B,fermat⟩
  refine ⟨max A B,?_⟩
  intro a U ha avoid pr seed eqn payer extra mult
  have hm : a%64≠32 := avoid 32 (by decide)
  rcases OMA.ThirteenComposite.EvenPair.split_even ha pr eqn mult hm with h | h
  · exact (pure a U ha avoid pr seed eqn payer extra mult h).trans (le_max_left _ _)
  · exact (fermat a U ha avoid pr seed eqn payer extra mult h).trans (le_max_right _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
