import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! At the fixed core 3¹¹, an odd binary exponent divisible by three
cannot meet this child's lower bound. Its two seed components use six
ternary units. The three finite checks have 1, 12, and 183 nodes.

The single-repeated-prime kernel is due to @npnelson. The six-prime
cancellation uses @studer, PR #35627. The component grouping uses
@VestigeClub, PRs #45898 and #46557. The two-root argument of @drdedge,
PR #42672, informed the component omitting five. The finite verifier
is due to @MatriX-, PR #42675, using the path bound of @adammcarter.
The divisibility-by-three case is H1 of PR #42531.
-/

namespace RickyDashErdos1052Three

-- SeedResidues

namespace H2SeedResidues

def sigma (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)

/-- The H2 parent reduction's sigma_power_two_times, specialized to our sigma notation. -/
theorem sigma_two_power {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    sigma (2 ^ a * c) = (2 ^ a + 1) * sigma c := by
  unfold sigma
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- The original H2 assumptions used by the sieve. -/
structure Balance (a c : ℕ) (S : Finset ℕ) : Prop where
  positive : 0 < a
  odd : Odd c
  prime : ∀ p ∈ S, p.Prime
  disjoint : ∀ p ∈ S, ¬ p ∣ 2 ^ a * c
  equation : sigma (2 ^ a * c) * (∏ p ∈ S, (1 + p)) =
    (2 * (2 ^ a * c)) * (∏ p ∈ S, p)

/-- Lifting the exponent at 3 for every odd a. -/
theorem odd_seed_valuation {a : ℕ} (ha : Odd a) :
    (2^a+1).factorization 3 = 1 + a.factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hv := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide) (by decide) (by decide) ha
  rw [Nat.factorization_def _ (by norm_num : Nat.Prime 3),
      Nat.factorization_def _ (by norm_num : Nat.Prime 3)]
  have hbase : padicValNat 3 3 = 1 := by
    rw [← Nat.factorization_def _ (by norm_num : Nat.Prime 3)]
    exact (show Nat.Prime 3 by norm_num).factorization_self
  simpa only [one_pow, show (2+1 : ℕ) = 3 by decide, hbase] using hv

end H2SeedResidues

-- OddAntichain

namespace PureThreeOddAntichain

open H2SeedResidues
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one two_dvd_of_isUnitaryPerfect)

/-- The exact finset in the merged single-repeated-prime kernel at z=3. -/
abbrev simple (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter fun r => ¬ r ∈ ({3} : Finset ℕ)

/-- No restriction on the binary exponent or cardinality of the simple-prime set is required. -/
theorem genuine_balance {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) :
    Balance (padicValNat 2 n) (3^(n.factorization 3)) (simple n) := by
  classical
  rw [←Nat.factorization_def n Nat.prime_two]
  have nz := hu.2.ne'
  have positive := Nat.prime_two.factorization_pos_of_dvd nz (two_dvd_of_isUnitaryPerfect hu)
  have d3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hr 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,nz⟩
  have epos := Nat.prime_three.factorization_pos_of_dvd nz d3
  have exp (p : ℕ) (mem : p ∈ n.primeFactors) (p2 : p ≠ 2) (p3 : p ≠ 3) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors mem
    have pos := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors mem)
    have small : ¬ 2 ≤ n.factorization p := fun big =>
      p3 ((hr p).mp ⟨pr,p2,(pr.pow_dvd_iff_le_factorization nz).mpr big⟩)
    omega
  obtain ⟨support,balance⟩ := kernel_balance_one hu h3 (by decide) exp
  have oddc : Odd (3^(n.factorization 3)) := (by decide : Odd (3:ℕ)).pow
  have sig : sigma (3^(n.factorization 3)) = 1+3^(n.factorization 3) := by
    unfold sigma
    rw [Nat.primeFactors_prime_pow epos.ne' Nat.prime_three,Finset.prod_singleton,
      Nat.factorization_pow_self Nat.prime_three]
  refine ⟨positive,oddc,fun p hp => (support p hp).1,?_,?_⟩
  · intro p hp d
    obtain ⟨pr,p2⟩ := support p hp
    have p3 : p ≠ 3 := fun eq => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr eq)
    rcases pr.dvd_mul.mp d with hit | hit
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow hit))
    · exact p3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow hit))
  · rw [sigma_two_power positive oddc,sig]
    simpa only [simple,Nat.add_comm 1,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      using balance

end PureThreeOddAntichain

-- MergedElevenStrip

namespace E1052Strip

open scoped BigOperators

/-- Prime divisors of the kernel and their successors force six fixed primes. -/
theorem forced_fixed {P : Finset ℕ}
    (step : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (seed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      c ∣ 1+3^11 → c ∈ P) :
    ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  have h67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := step 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := step 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := step 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  have h17 := step 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  simp [Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]

/-- Strip the arithmetic contribution of the six forced primes from the balance. -/
theorem strip_eleven {a : ℕ} {P : Finset ℕ}
    (hF : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P)
    (hbal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P,p)) :
    (2^a+1)*8192*(∏ p ∈ P \ {7,17,67,83,331,661}, (p+1)) =
      2^(a+1)*6561*(∏ p ∈ P \ {7,17,67,83,331,661},p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at hbal
  have hnum : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), (p+1)) = 180778493952 := by decide
  have hden : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), p) = 144786913369 := by decide
  rw [hnum,hden] at hbal
  nlinarith only [hbal]

end E1052Strip

-- VestigeKernel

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

-- PairGrouping

/- The component decomposition of @VestigeClub, PR #46557, specialized to a two-piece factorization. -/

namespace E11PairForest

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
    (C : I → ℕ) (hprod : 3*∏ i,C i =S) (hq : q.Prime) (hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣ ∏ i,C i := (hq.dvd_mul.mp hS).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact ((mul_dvd_mul hj hi).trans hd).mul_left 3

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
theorem grouped {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : 3*∏ i,C i=2^a+1) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) := by
  classical
  let S := 2^a+1
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣6561 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,_,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    change C i∣2^a+1
    rw [←src]
    exact (dvd_prod_of_mem C (mem_univ i)).mul_left 3
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*6561*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^13 at hh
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
    have hsub : X∣(2^a+1)*8192*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨8192,by change (2^a+1)*8192*(∏ q∈Q,(q+1))=((2^a+1)*(∏ q∈Q,(q+1)))*8192; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end E11PairForest

namespace E11PairForest

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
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
theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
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
theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 3*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+12=a ∧ (∑i,(X i).factorization 3)+1=8 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (3:ℕ).factorization p+(∑i,(X i).factorization p)+(8192:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(6561:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (3*(∏i,X i)*8192).factorization p=(2^(a+1)*6561*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (3:ℕ).factorization 2=0 by decide +kernel, show (8192:ℕ).factorization 2=13 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (6561:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (3:ℕ).factorization 3=1 by decide +kernel, show (8192:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (6561:ℕ).factorization 3=8 by decide +kernel] at hthree
  omega

end E11PairForest

-- PublicWindow

/- MatriX- (PR #42675) proved this generic finite-search checker over the Graham path bound formalized by adammcarter. Only the previously published general declarations are used here. -/
namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩
private theorem list_prod_pos (l : List Nat) (hp : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    exact Nat.mul_pos (hp c (by simp)).pos (ih (fun d hd => hp d (by simp [hd])))
private theorem list_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc := hp c (by simp)
    have hcs : ∀ d ∈ cs, d.Prime := fun d hd => hp d (by simp [hd])
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (list_prod_pos cs hcs).ne',
      Finsupp.add_apply, ih hnd hcs, hc.factorization, Finsupp.single_apply]
    by_cases he : q=c
    · subst q
      simp [hnot]
    · simp [he,Ne.symm he]
private theorem form_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k*3^j*l.prod).factorization q =
      (if q=2 then k else 0)+(if q=3 then j else 0)+(if q∈l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (3:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (list_prod_pos l hp).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    list_factorization l hn hp]
  simp only [Finsupp.single_apply]
  by_cases hq2 : q=2 <;> by_cases hq3 : q=3 <;> simp_all [eq_comm]
theorem divisor_form {n K b : Nat} {slots : List Nat}
    (hn : n ≠ 0) (heven : 2 ∣ n) (hnd : slots.Nodup)
    (hp : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (hdvd : n ∣ 2^K*3^b*slots.prod) :
    ∃ k j : Nat, 1 ≤ k ∧ k ≤ K ∧ j ≤ b ∧
      n = 2^k*3^j*(slots.filter (fun c => decide (c ∣ n))).prod := by
  classical
  let k := n.factorization 2
  let j := n.factorization 3
  let C := slots.filter (fun c => decide (c ∣ n))
  have hpr : ∀ c ∈ slots, c.Prime := fun c hc => (hp c hc).1
  have hCpr : ∀ c ∈ C, c.Prime := fun c hc => hpr c (List.mem_filter.mp hc).1
  have hCnd : C.Nodup := List.Nodup.filter _ hnd
  have hM : 2^K*3^b*slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos slots hpr).ne'
  have hD := (Nat.factorization_prime_le_iff_dvd hn hM).mpr hdvd
  have hbound (q : Nat) (hq : q.Prime) :
      n.factorization q ≤ (if q=2 then K else 0)+(if q=3 then b else 0)+
        (if q∈slots then 1 else 0) := by
    have h := hD q hq
    rwa [form_factorization slots hnd hpr] at h
  have h2 : 2 ∉ slots := fun hc => by have := (hp 2 hc).2; omega
  have h3 : 3 ∉ slots := fun hc => by have := (hp 3 hc).2; omega
  have hC2 : 2 ∉ C := fun hc => h2 (List.mem_filter.mp hc).1
  have hC3 : 3 ∉ C := fun hc => h3 (List.mem_filter.mp hc).1
  have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven
  have hkK : k ≤ K := by simpa [k,h2] using hbound 2 Nat.prime_two
  have hjb : j ≤ b := by simpa [j,h3] using hbound 3 Nat.prime_three
  refine ⟨k,j,hk,hkK,hjb,?_⟩
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (by positivity) (list_prod_pos C hCpr).ne')
  intro q
  rw [form_factorization C hCnd hCpr]
  by_cases hq2 : q=2
  · subst q
    simp [k,hC2]
  · by_cases hq3 : q=3
    · subst q
      simp [j,hC3]
    · simp only [if_neg hq2,if_neg hq3,zero_add]
      by_cases hq : q.Prime
      · have hb := hbound q hq
        simp only [if_neg hq2,if_neg hq3,zero_add] at hb
        by_cases hqn : q ∣ n
        · have hl := (hq.dvd_iff_one_le_factorization hn).mp hqn
          have hmem : q ∈ slots := by
            by_contra hnot
            rw [if_neg hnot] at hb
            omega
          have hmC : q ∈ C := List.mem_filter.mpr ⟨hmem,decide_eq_true_eq.mpr hqn⟩
          rw [if_pos hmC]
          rw [if_pos hmem] at hb
          omega
        · have hnot : q ∉ C := fun hm => hqn (decide_eq_true_eq.mp (List.mem_filter.mp hm).2)
          rw [if_neg hnot,Nat.factorization_eq_zero_of_not_dvd hqn]
      · have hnot : q ∉ C := fun hc => hq (hCpr q hc)
        rw [if_neg hnot,Nat.factorization_eq_zero_of_not_prime _ hq]
theorem candidate_of_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (heven : 2 ∣ p+1) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*3^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  obtain ⟨k,j,hk,hkK,hj,hf⟩ := divisor_form (by omega : p+1 ≠ 0) heven hnd hs hdvd
  exact candidate_of_form (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hk hkK hj hlo hhi hf
theorem candidate_of_prime_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*3^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact candidate_of_dvd hnd hs (Nat.dvd_of_mod_eq_zero (by omega)) hlo hhi hdvd
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)
def autoReject (fuel p : Nat) : Bool :=
  trialReject p || fermatBases.any (fermatReject fuel p)
theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha
theorem autoReject_sound {fuel p : Nat} (h : autoReject fuel p = true) : ¬ p.Prime := by
  unfold autoReject at h
  rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp h with h | h
  · exact trialReject_sound h
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
    exact fermatReject_sound ha
structure Witness where
  p : Nat
  fermat : Bool
  a : Nat
  deriving DecidableEq, Repr
def witnessOK (fuel p : Nat) (w : Witness) : Bool :=
  (p == w.p) && (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a)
theorem witnessOK_sound {fuel p : Nat} {w : Witness} (h : witnessOK fuel p w = true) :
    ¬ p.Prime := by
  unfold witnessOK at h
  have hr := ((Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h).2
  change (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a) = true at hr
  split at hr
  · exact fermatReject_sound hr
  · exact divisorReject_sound hr
def lookupReject (fuel : Nat) (lookup : Nat → Option Witness) (p : Nat) : Bool :=
  match lookup p with
  | none => false
  | some w => witnessOK fuel p w
theorem lookupReject_sound {fuel p : Nat} {lookup : Nat → Option Witness}
    (h : lookupReject fuel lookup p = true) : ¬ p.Prime := by
  unfold lookupReject at h
  cases he : lookup p with
  | none => simp [he] at h
  | some w =>
    rw [he] at h
    exact witnessOK_sound h
def cover (ps : List Nat) (skip reject : Nat → Bool) (edges : List Nat) : Bool :=
  ps.all fun p => edges.contains p || skip p || reject p
theorem cover_sound {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps)
    (hskip : skip p = false) (hreject : reject p = false) : p ∈ edges := by
  unfold cover at hcheck
  have h := (List.all_eq_true.mp hcheck) p hp
  simpa [hskip,hreject] using h
theorem cover_prime {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps) (hpr : p.Prime)
    (hskip : skip p = false) (hr : ∀ q, reject q = true → ¬ q.Prime) :
    p ∈ edges := by
  cases hb : reject p with
  | false => exact cover_sound hcheck hp hskip hb
  | true => exact False.elim (hr p hb hpr)
end Core243Event
namespace Core243Large
structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩
structure Cfg where
  lower : Frac
  upper : Frac
  K : Nat
  fixed : List Nat
  lowerDen : 0 < lower.d
  upperDen : 0 < upper.d
def ltL (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.lower.d < cfg.lower.n*a.d)
def ltU (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.upper.d < cfg.upper.n*a.d)
structure St where
  last : Nat
  slots : List Nat
  b : Nat
  w : Frac
  deriving DecidableEq, Repr
structure Edge where
  p : Nat
  k : Nat
  j : Nat
  consumed : List Nat
  deriving DecidableEq, Repr
def init (cfg : Cfg) : St :=
  ⟨3,[],3,cfg.fixed.foldl (fun acc p => acc.mul (aWeight p)) ⟨1,1⟩⟩
def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩
def cap (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c => acc.mul (bWeight (max (x+1) (2*c-1))))
    ((s.w.mul (mt x)).mul ((bWeight (x+1)).pow s.b))
def next (s : St) (e : Edge) : St :=
  let slots := s.slots.filter (fun c => !(e.consumed.contains c))
  ⟨e.p, slots ++ [e.p], s.b-e.j, s.w.mul (aWeight e.p)⟩
def cand (cfg : Cfg) (s : St) (lo hi : Nat) : List Nat :=
  Core243Event.candidates cfg.K s.b lo hi s.slots
def skip (cfg : Cfg) (s : St) (p : Nat) : Bool :=
  cfg.fixed.contains p || !(ltU cfg (s.w.mul (aWeight p)))
def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p+1 = 2^e.k * 3^e.j * e.consumed.prod)
def checkPrune (cfg : Cfg) (s : St) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n) &&
  ltL cfg s.w && ltL cfg (cap s s.last)
def checkBranch (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi) &&
  Core243Event.cover (cand cfg s lo hi) (skip cfg s)
    (Core243Event.autoReject cfg.K) (es.map Edge.p) && es.all (shape s)
structure Rules (cfg : Cfg) (V : St → Prop) : Prop where
  prune : ∀ s, checkPrune cfg s = true → ¬ V s
  branch : ∀ s lo hi es, checkBranch cfg s lo hi es = true →
    (∀ e ∈ es, ¬ V (next s e)) → ¬ V s
structure Valid (cfg : Cfg) (s : St) (T : Finset Nat) : Prop where
  last_ge : 3 ≤ s.last
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 5 ≤ q ∧ q ≤ s.last
  future_prime : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ s.last < p
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 →
    c ∈ s.slots.toFinset ∪ T
  unique_supply : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
    c ∣ p+1 → c ∣ p'+1 → p = p'
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
    ¬ c*c ∣ p+1
  excluded : ∀ p ∈ T, p ∉ cfg.fixed
  budget : ¬ 3^(s.b+1) ∣ ∏ p ∈ T, (p+1)
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : cfg.lower.val ≤ s.w.val * ∏ p ∈ T, (1+1/(p:ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1+1/(p:ℚ)) < cfg.upper.val
def Viable (cfg : Cfg) (s : St) : Prop := ∃ T : Finset Nat, Valid cfg s T
variable {cfg : Cfg}
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
theorem budget_kernel3 {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 3 ^ (e + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False := by
  have h1 : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    have := mul_dvd_mul_left (2 ^ m + 1) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
    exact this.trans ⟨1 + 3 ^ e, by ring⟩
  have h2 := h.trans h1
  rw [E, pow_succ] at h2
  have e1 : 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p = 3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h2
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)
private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem aw_anti {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    AW q ≤ AW p := by
  unfold AW
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' : (0 : ℚ) < q := by linarith
  exact add_le_add_right (one_div_le_one_div_of_le hp' hpq') _
private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]
private theorem val_pow (a : Frac) (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp [Frac.pow, Frac.val, div_pow]
private theorem val_a {p : Nat} (hp : 0 < p) : (aWeight p).val = AW p := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight, Frac.val, AW, Nat.cast_add, Nat.cast_one]
  field_simp
private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]
private theorem val_pos {a : Frac} (hn : 0 < a.n) (hd : 0 < a.d) :
    0 < a.val := by
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
private theorem ltL_iff {a : Frac} (hd : 0 < a.d) :
    ltL cfg a = true ↔ a.val < cfg.lower.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hL : (0:ℚ) < cfg.lower.d := by exact_mod_cast cfg.lowerDen
  rw [ltL,decide_eq_true_eq]
  change (a.n*cfg.lower.d < cfg.lower.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.lower.n:ℚ)/cfg.lower.d
  rw [div_lt_div_iff₀ hd' hL]
  constructor <;> intro h <;> exact_mod_cast h
private theorem ltU_iff {a : Frac} (hd : 0 < a.d) :
    ltU cfg a = true ↔ a.val < cfg.upper.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hU : (0:ℚ) < cfg.upper.d := by exact_mod_cast cfg.upperDen
  rw [ltU,decide_eq_true_eq]
  change (a.n*cfg.upper.d < cfg.upper.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.upper.n:ℚ)/cfg.upper.d
  rw [div_lt_div_iff₀ hd' hU]
  constructor <;> intro h <;> exact_mod_cast h
private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]
private theorem fold_den (l : List Nat) (f : Nat → Frac) (a : Frac)
    (ha : 0 < a.d) (hf : ∀ p ∈ l, 0 < (f p).d) :
    0 < (l.foldl (fun acc p => acc.mul (f p)) a).d := by
  induction l generalizing a with
  | nil => exact ha
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.mul_pos ha (hf p (by simp))
    · intro q hq
      exact hf q (by simp [hq])
private theorem mt_den (x : Nat) : 0 < (mt x).d := by
  unfold mt
  apply fold_den
  · decide
  · intro p hp
    have hp2 := mValues_ge p hp
    split
    · change 0 < p-1
      omega
    · decide
private theorem cap_den {s : St} {x : Nat} (hx : 3 ≤ x) (hd : 0 < s.w.d) :
    0 < (cap s x).d := by
  unfold cap
  apply fold_den
  · change 0 < (s.w.d * (mt x).d) * (x+1-1)^s.b
    exact Nat.mul_pos (Nat.mul_pos hd (mt_den x)) (pow_pos (by omega) _)
  · intro p hp
    change 0 < max (x+1) (2*p-1)-1
    have := le_max_left (x+1) (2*p-1)
    omega
private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num <;> ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))
private theorem cap_val {s : St} {x : Nat} (hx : 3 ≤ x) (hn : s.slots.Nodup) :
    (cap s x).val = s.w.val * (mt x).val * BW (x+1)^s.b *
      ∏ c ∈ s.slots.toFinset, BW (max (x+1) (2*c-1)) := by
  unfold cap
  rw [fold_val, val_mul, val_mul, val_pow, val_b (by omega)]
  rw [List.prod_toFinset _ hn]
  have hmap : s.slots.map (fun p => (bWeight (max (x+1) (2*p-1))).val) =
      s.slots.map (fun p => BW (max (x+1) (2*p-1))) := by
    apply List.map_congr_left
    intro p hp
    exact val_b (by have := le_max_left (x+1) (2*p-1); omega)
  rw [hmap]
private theorem weight_prod_ge (T : Finset Nat) : 1 ≤ ∏ p ∈ T, AW p := by
  exact Finset.one_le_prod (fun p hp => aw_ge p)
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 3 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_three.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
private theorem budget_card {s : St} {T R : Finset Nat} (h : Valid cfg s T)
    (hR : R ⊆ T) (h3 : ∀ p ∈ R, 3 ∣ p+1) : R.card ≤ s.b := by
  calc
    R.card = ∑ p ∈ R, (1 : Nat) := by simp
    _ ≤ ∑ p ∈ R, (p+1).factorization 3 :=
      Finset.sum_le_sum (fun p hp => one_le_fact3 (by omega) (h3 p hp))
    _ ≤ ∑ p ∈ T, (p+1).factorization 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Nat.zero_le _)
    _ ≤ s.b := budget_sum h
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega
theorem sharp_sound {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {x : Nat} (hx : s.last ≤ x) (hTx : ∀ p ∈ T, x < p) :
    s.w.val * (∏ p ∈ T, AW p) ≤ (cap s x).val := by
  classical
  have hx3 : 3 ≤ x := h.last_ge.trans hx
  let O := s.slots.toFinset
  have hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p ∧ p ≤ x := by
    intro p hp
    have h' := h.slots_prime p (List.mem_toFinset.mp hp)
    exact ⟨h'.1,h'.2.1,h'.2.2.trans hx⟩
  have hdis : Disjoint O T := Finset.disjoint_left.mpr (fun p hp hpt =>
    (not_lt_of_ge (hO p hp).2.2) (hTx p hpt))
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2.1
    · exact (h.future_prime p hp).2.1
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact h.children p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
      rw [if_pos ho]
      have hb := bw_ge (p := max (x+1) (2*p-1)) (by have := le_max_left (x+1) (2*p-1); omega)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (h.future_prime p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact h.unique_supply p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (h.future_prime p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (max (x+1) (2*g p-1)) from if_pos hco]
        have hmax : max (x+1) (2*g p-1) ≤ p := max_le (by have := hTx p ht; omega) (by omega)
        exact mul_le_mul_of_nonneg_left (B_anti (by have := le_max_left (x+1) (2*g p-1); omega) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (max (x+1) (2*p-1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (max (x+1) (2*p-1))) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR
  have hb3 : (∏ p ∈ R3, BW p) ≤ BW (x+1)^s.b := by
    apply prod_le_pow_of_card (bw_ge (by omega))
    · intro p hp
      have hpx := hTx p (hR3 hp)
      exact ⟨(bw_pos (by omega)).le, B_anti (by omega) (by omega)⟩
    · exact budget_card h hR3 (fun p hp => (Finset.mem_filter.mp hp).2)
  have hbM : (∏ p ∈ RM, BW p) ≤ (mt x).val := by
    have hmer : ∀ p ∈ RM, ∃ k, p+1 = 2^k := by
      intro p hp
      have hr := (Finset.mem_filter.mp hp).1
      have hg1 := (Finset.mem_filter.mp hr).2
      have h3 := (Finset.mem_filter.mp hp).2
      have hno : ∀ c : Nat, c.Prime → c ≠ 2 → ¬ c ∣ p+1 := by
        intro c hc hc2 hd
        have h' := (hg p).2.1 hg1 c hc hc2 hd
        have : c = 3 := by simpa using h'
        exact h3 (this ▸ hd)
      exact two_pow_of_no_odd_prime hno
    exact mersenne_large x RM (fun p hp => (h.future_prime p (hRM hp)).1)
      hmer (fun p hp => hTx p (hRM hp))
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := hTx p (hRM hp); omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ BW (x+1)^s.b * (mt x).val := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg (pow_nonneg (bw_pos (by omega)).le _)
  have hslotnonneg : 0 ≤ ∏ p ∈ O, BW (max (x+1) (2*p-1)) :=
    Finset.prod_nonneg (fun p _ => (bw_pos (by have := le_max_left (x+1) (2*p-1); omega)).le)
  have hfinal := mul_le_mul_of_nonneg_left (hTbound.trans
    (mul_le_mul_of_nonneg_left hRcap hslotnonneg)) (val_pos h.weight_pos.1 h.weight_pos.2).le
  rw [cap_val hx3 h.slots_nodup]
  calc
    _ ≤ s.w.val * ((∏ p ∈ O, BW (max (x + 1) (2 * p - 1))) * (BW (x + 1) ^ s.b * (mt x).val)) := hfinal
    _ = _ := by ring
private theorem prime_list_pos (l : List Nat) (hl : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    exact Nat.mul_pos (hl c (by simp)).pos (ih (fun q hq => hl q (by simp [hq])))
private theorem prime_list_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    have htl : ∀ a ∈ l, a.Prime := fun a ha => hl a (by simp [ha])
    have hnd := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (prime_list_pos l htl).ne',
      Finsupp.add_apply, ih hnd.2 htl, hc.factorization, Finsupp.single_apply]
    by_cases hqc : q = c
    · subst q
      simp [hnd.1]
    · simp [hqc, Ne.symm hqc]
private theorem form_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k * 3^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 3 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (3:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 3 <;> simp_all [eq_comm]
private theorem least_children {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hd : c ∣ p+1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)
private theorem least_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 3^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 3^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 3 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 3
    · subst q
      have hbound : (p+1).factorization 3 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (3:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := least_children h hp hmin hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
private theorem edge_shape {s : St} {e : Edge} (hs : shape s e = true) :
    1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup ∧
    (∀ c ∈ e.consumed, c ∈ s.slots) ∧
    e.p+1 = 2^e.k * 3^e.j * e.consumed.prod := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at hs
  rcases hs with ⟨hk,hj,hn,hsub,he⟩
  exact ⟨hk,hj,hn,fun c hc => by simpa using hsub c hc,he⟩
private theorem next_slots_mem {s : St} {e : Edge} {c : Nat} :
    c ∈ (next s e).slots ↔
      (c ∈ s.slots ∧ c ∉ e.consumed) ∨ c = e.p := by
  simp [next,List.mem_filter]
private theorem advance {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {e : Edge} (hp : e.p ∈ T) (hmin : ∀ r ∈ T, e.p ≤ r)
    (hs : shape s e = true) : Valid cfg (next s e) (T.erase e.p) := by
  classical
  obtain ⟨hk,hj,hn,hsub,he⟩ := edge_shape hs
  have hpp := h.future_prime e.p hp
  have hcons : ∀ c ∈ e.consumed, c.Prime ∧ 5 ≤ c ∧ c ≤ s.last :=
    fun c hc => h.slots_prime c (hsub c hc)
  have hjexact : (e.p+1).factorization 3 = e.j := by
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    have h3 : 3 ∉ e.consumed := fun hc => by have := (hcons 3 hc).2.1; omega
    simp [h3]
  have hdcons : ∀ c ∈ e.consumed, c ∣ e.p+1 := by
    intro c hc
    have hc' := hcons c hc
    have hc2 : c ≠ 2 := by omega
    have hc3 : c ≠ 3 := by omega
    apply (hc'.1.dvd_iff_one_le_factorization (by omega)).mpr
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    simp [hc2,hc3,hc]
  have hnewnodup : (next s e).slots.Nodup := by
    let l := s.slots.filter (fun c => !(e.consumed.contains c))
    have hl : l.Nodup := List.Nodup.filter _ h.slots_nodup
    have hnp : e.p ∉ l := by
      intro hm
      have ho : e.p ∈ s.slots := (List.mem_filter.mp hm).1
      have hle := (h.slots_prime e.p ho).2.2
      omega
    change (l ++ [e.p]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl,by simp,?_⟩
    intro a ha b hb hab
    have hb' : b = e.p := by simpa using hb
    exact hnp ((hab.trans hb') ▸ ha)
  have hnextprime : ∀ r ∈ T.erase e.p, r.Prime ∧ 5 ≤ r ∧ e.p < r := by
    intro r hr
    obtain ⟨hne,hrT⟩ := Finset.mem_erase.mp hr
    have hr' := h.future_prime r hrT
    exact ⟨hr'.1,hr'.2.1,lt_of_le_of_ne (hmin r hrT) (Ne.symm hne)⟩
  have hweight : (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) =
      s.w.val * ∏ r ∈ T, AW r := by
    change (s.w.mul (aWeight e.p)).val * _ = _
    rw [val_mul, val_a (by omega), mul_assoc, ← Finset.mul_prod_erase T AW hp]
  refine ⟨?_,hnewnodup,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3 ≤ e.p
    omega
  · intro c hc
    rcases next_slots_mem.mp hc with ⟨ho,_⟩ | rfl
    · obtain ⟨hpr,h5,hle⟩ := h.slots_prime c ho
      exact ⟨hpr,h5,by change c ≤ e.p; omega⟩
    · exact ⟨hpp.1,hpp.2.1,le_rfl⟩
  · exact hnextprime
  · intro r hr c hc hc2 hc3 hd
    have hrT := Finset.mem_of_mem_erase hr
    have hrne := Finset.ne_of_mem_erase hr
    rcases Finset.mem_union.mp (h.children r hrT c hc hc2 hc3 hd) with ho | ht
    · apply Finset.mem_union.mpr
      left
      apply List.mem_toFinset.mpr
      apply next_slots_mem.mpr
      left
      refine ⟨List.mem_toFinset.mp ho,?_⟩
      intro hccons
      exact hrne (h.unique_supply r hrT e.p hp c hc hc2 hc3 hd (hdcons c hccons))
    · by_cases hcp : c = e.p
      · subst c
        apply Finset.mem_union.mpr
        left
        apply List.mem_toFinset.mpr
        apply next_slots_mem.mpr
        right
        exact rfl
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hcp,ht⟩))
  · intro r hr r' hr' c hc hc2 hc3 hd hd'
    exact h.unique_supply r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') c hc hc2 hc3 hd hd'
  · intro r hr c hc hc2 hc3
    exact h.square_free_supply r (Finset.mem_of_mem_erase hr) c hc hc2 hc3
  · intro r hr
    exact h.excluded r (Finset.mem_of_mem_erase hr)
  · intro hbad
    have h0 : (∏ r ∈ T.erase e.p, (r+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
    change 3^(s.b-e.j+1) ∣ ∏ r ∈ T.erase e.p, (r+1) at hbad
    have hf := (Nat.prime_three.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r+1).factorization 3) hp, hjexact] at hall
    omega
  · change 0 < s.w.n*(e.p+1) ∧ 0 < s.w.d*e.p
    exact ⟨Nat.mul_pos h.weight_pos.1 (by omega),Nat.mul_pos h.weight_pos.2 (by omega)⟩
  · change cfg.lower.val ≤ (next s e).w.val * ∏ r ∈ T.erase e.p, AW r
    rw [hweight]
    exact h.weight_lo
  · change (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) < cfg.upper.val
    rw [hweight]
    exact h.weight_hi
theorem rulesViable (cfg : Cfg) : Rules cfg (Viable cfg) := by
  classical
  constructor
  · intro s hck hv
    obtain ⟨T,h⟩ := hv
    simp only [checkPrune, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    have hlt := (ltL_iff (cfg := cfg) (cap_den h.last_ge h.weight_pos.2)).mp hck.2.2.2.2
    have hcap := sharp_sound h (le_refl _) (fun p hp => (h.future_prime p hp).2.2)
    exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt
  · intro s lo hi es hck hclosed hv
    obtain ⟨T,h⟩ := hv
    simp only [checkBranch, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    rcases hck with ⟨hx,hd,hn,hlo,hhi,hhiK,hw,hloCheck,hhiCheck,hcand,hshape⟩
    have hwlt := (ltL_iff (cfg := cfg) h.weight_pos.2).mp hw
    have hT : T.Nonempty := by
      by_contra hne
      have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hWL := h.weight_lo
      rw [hzero, Finset.prod_empty, mul_one] at hWL
      exact (not_lt_of_ge hWL) hwlt
    let p := T.min' hT
    have hp : p ∈ T := Finset.min'_mem T hT
    have hmin : ∀ r ∈ T, p ≤ r := fun r hr => Finset.min'_le T r hr
    obtain ⟨hppPrime,hpp5,hppLast⟩ := h.future_prime p hp
    have hwpos := val_pos h.weight_pos.1 h.weight_pos.2
    have hweight : s.w.val * AW p ≤ s.w.val * ∏ r ∈ T, AW r := by
      rw [← Finset.mul_prod_erase T AW hp]
      apply mul_le_mul_of_nonneg_left _ hwpos.le
      have hh := weight_prod_ge (T.erase p)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hh)]
    have hltU : s.w.val * AW p < cfg.upper.val := hweight.trans_lt h.weight_hi
    have hplo : lo < p := by
      rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
      · have he' : lo = s.last := by simpa using he
        omega
      · have hnlt : ltU cfg (s.w.mul (aWeight lo)) ≠ true := by
          intro hh
          simp [hh] at he
        have hlo0 : 0 < lo := by omega
        have hloDen : 0 < (s.w.mul (aWeight lo)).d :=
          Nat.mul_pos h.weight_pos.2 hlo0
        have hge : cfg.upper.val ≤ s.w.val * AW lo := by
          by_contra! hlt
          apply hnlt
          apply (ltU_iff (cfg := cfg) hloDen).mpr
          rw [val_mul,val_a hlo0]
          exact hlt
        by_contra! hple
        have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
        exact (not_lt_of_ge (hge.trans hl)) hltU
    have hphi : p ≤ hi := by
      by_contra! hlt
      have hcap := sharp_sound h hhi (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
      have hlt' := (ltL_iff (cfg := cfg) (cap_den (by omega : 3 ≤ hi) h.weight_pos.2)).mp hhiCheck
      exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt'
    have hdiv := least_dvd h hp hmin (by omega : p+1 ≤ 2^cfg.K)
    have hraw : p ∈ cand cfg s lo hi :=
      Core243Event.candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩)
        hppPrime hpp5 hplo hphi hdiv
    have hdpos : 0 < (s.w.mul (aWeight p)).d :=
      Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
    have hpass : ltU cfg (s.w.mul (aWeight p)) = true := by
      apply (ltU_iff (cfg := cfg) hdpos).mpr
      rw [val_mul,val_a (by omega)]
      exact hltU
    have hskip : skip cfg s p = false := by
      simp [skip,h.excluded p hp,hpass]
    have hpcand : p ∈ es.map Edge.p :=
      Core243Event.cover_prime hcand hraw hppPrime hskip
        (fun q hq => Core243Event.autoReject_sound hq)
    obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
    have hp' : e.p ∈ T := by rw [hep]; exact hp
    have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
    exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
end Core243Large
namespace Core243Preorder
open Core243Large
def Closed (V : St → Prop) (ss : List St) : Prop :=
  ∀ s ∈ ss, ¬ V s
theorem closed_nil (V : St → Prop) : Closed V [] := by
  intro s hs
  simp at hs
theorem closed_cons {V : St → Prop} {s : St} {ss : List St}
    (h : ¬ V s) (hs : Closed V ss) : Closed V (s::ss) := by
  intro q hq
  rcases List.mem_cons.mp hq with he | he
  · subst q
    exact h
  · exact hs q he
inductive Step where
  | ref
  | node (lo hi : Nat) (es : List Edge)
def check (cfg : Cfg) : List Step → List St → List St → Bool
  | [], refs, goals => decide (refs=[] ∧ goals=[])
  | _::_, _, [] => false
  | .ref::_, [], _::_ => false
  | .ref::rest, r::rs, s::ss =>
    if s=r then check cfg rest rs ss else false
  | .node lo hi es::rest, refs, s::ss =>
    checkBranch cfg s lo hi es &&
      check cfg rest refs (es.map (next s) ++ ss)
theorem check_sound {cfg : Cfg} {V : St → Prop} (r : Rules cfg V)
    (steps : List Step) (refs goals : List St)
    (h : check cfg steps refs goals = true)
    (hr : Closed V refs) : Closed V goals := by
  induction steps generalizing refs goals with
  | nil =>
    have he : refs=[] ∧ goals=[] := decide_eq_true_eq.mp h
    rw [he.2]
    exact closed_nil _
  | cons step rest ih =>
    cases goals with
    | nil => simp [check] at h
    | cons s ss =>
      cases step with
      | ref =>
        cases refs with
        | nil => simp [check] at h
        | cons t ts =>
          by_cases he : s=t
          · have hrest : check cfg rest ts ss = true := by
              simpa [check,he] using h
            have ht : ¬ V t := hr t (by simp)
            have hts : Closed V ts := fun q hq => hr q (List.mem_cons_of_mem _ hq)
            exact closed_cons (he.symm ▸ ht) (ih ts ss hrest hts)
          · simp [check,he] at h
      | node lo hi es =>
        have hboth : (checkBranch cfg s lo hi es &&
            check cfg rest refs (es.map (next s) ++ ss)) = true := h
        obtain ⟨hb,hrest⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp hboth
        have hall := ih refs (es.map (next s) ++ ss) hrest hr
        have hchildren : ∀ e ∈ es, ¬ V (next s e) := by
          intro e he
          exact hall (next s e) (List.mem_append.mpr
            (Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩)))
        have htail : Closed V ss := fun q hq =>
          hall q (List.mem_append.mpr (Or.inr hq))
        exact closed_cons (r.branch s lo hi es hb hchildren) htail
theorem close_chunk (cfg : Cfg) (root : St) (steps : List Step) (refs : List St)
    (h : check cfg steps refs [root] = true)
    (hr : Closed (Viable cfg) refs) : ¬ Viable cfg root :=
  check_sound (rulesViable cfg) steps refs [root] h hr root (by simp)
end Core243Preorder

-- OddSmallZero

namespace OddSmallZero
open Core243Large Core243Preorder
def config : Cfg := ⟨⟨464227514732017603087171584,309485009821345068724781057⟩,⟨154742504910672534362390528,103161669940448356241593685⟩,62,[3,7,17,67,83,331,661],by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem node0 : ¬ Viable config ⟨3,[],0,⟨1,1⟩⟩ := by
  apply close_chunk config ⟨3,[],0,⟨1,1⟩⟩
    [.node 3 3 []]
    []
  · decide +kernel
  · exact (closed_nil _)

theorem empty : ¬ Viable config ⟨3,[],0,⟨1,1⟩⟩ := node0
end OddSmallZero

-- OddSmallOne

namespace OddSmallOne
open Core243Large Core243Preorder
def config : Cfg := ⟨⟨348170636049013202315378688,309485009821345068724781057⟩,⟨116056878683004400771792896,103161669940448356241593685⟩,62,[3,5,7,17,67,83,331,661],by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem node0 : ¬ Viable config ⟨3,[],1,⟨1,1⟩⟩ := by
  apply close_chunk config ⟨3,[],1,⟨1,1⟩⟩
    [.node 7 31 [⟨11,2,1,[]⟩,⟨23,3,1,[]⟩,⟨31,5,0,[]⟩],.node 31 127 [⟨43,2,0,[11]⟩,⟨127,7,0,[]⟩],.node 127 265 [],.node 127 135 [],.node 23 31 [⟨31,5,0,[]⟩],.node 31 127 [⟨61,1,0,[31]⟩,⟨127,7,0,[]⟩],.node 61 148 [⟨127,7,0,[]⟩],.node 127 314 [],.node 127 145 [],.node 31 53 [⟨47,4,1,[]⟩],.node 47 72 [⟨61,1,0,[31]⟩],.node 61 122 []]
    []
  · decide +kernel
  · exact (closed_nil _)

theorem empty : ¬ Viable config ⟨3,[],1,⟨1,1⟩⟩ := node0
end OddSmallOne

-- OddSmallThree

namespace OddSmallThree
open Core243Large Core243Preorder
def config : Cfg := ⟨⟨391691965555139852604801024,309485009821345068724781057⟩,⟨130563988518379950868267008,103161669940448356241593685⟩,62,[3,5,7,17,67,83,331,661],by decide,by decide⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem node15 : ¬ Viable config ⟨1951,[43,127,733,751,1951],0,⟨61246259707357037592576,48400442231809365811751⟩⟩ := by
  apply close_chunk config ⟨1951,[43,127,733,751,1951],0,⟨61246259707357037592576,48400442231809365811751⟩⟩
    [.node 5805 65288 [⟨6007,3,0,[751]⟩,⟨8191,13,0,[]⟩,⟨15607,3,0,[1951]⟩],.node 172954 1729825 [⟨249727,7,0,[1951]⟩,⟨252151,3,0,[43,733]⟩,⟨524287,19,0,[]⟩,⟨699007,7,0,[43,127]⟩,⟨744727,3,0,[127,733]⟩,⟨1008607,5,0,[43,733]⟩],.node 562588 5628834 [⟨699007,7,0,[43,127]⟩,⟨744727,3,0,[127,733]⟩,⟨1008607,5,0,[43,733]⟩],.node 2882689 23123601 [⟨8806261,1,0,[733,6007]⟩,⟨22368223,5,0,[699007]⟩],.node 8806261 25816300 [⟨22368223,5,0,[699007]⟩],.node 22368223 27972274 [],.node 22368223 23386861 [],.node 2300304 18441948 [],.node 1272212 10189775 [],.node 550662 4407563 [⟨3995647,11,0,[1951]⟩],.node 3995647 4564414 [],.node 524287 3097908 [⟨699007,7,0,[43,127]⟩,⟨744727,3,0,[127,733]⟩,⟨1008607,5,0,[43,733]⟩,⟨1048573,1,0,[524287]⟩],.node 699007 4093359 [⟨1048573,1,0,[524287]⟩,⟨3995647,11,0,[1951]⟩],.node 1048573 6714543 [⟨3995647,11,0,[1951]⟩],.node 3995647 8070814 [],.node 3995647 4118538 [],.node 744727 3951307 [⟨1048573,1,0,[524287]⟩],.node 1048573 6340625 [⟨3995647,11,0,[1951]⟩],.node 3995647 7430892 [],.node 1008607 3469674 [⟨1048573,1,0,[524287]⟩],.node 1048573 5185542 [⟨3995647,11,0,[1951]⟩],.node 3995647 5602657 [],.node 1048573 4109723 [⟨3995647,11,0,[1951]⟩],.node 3995647 4133325 [],.node 699007 1838940 [],.node 744727 1802549 [],.node 1008607 1579779 [],.node 19934 258916 [⟨131071,17,0,[]⟩,⟨190753,1,0,[127,751]⟩,⟨249727,7,0,[1951]⟩,⟨252151,3,0,[43,733]⟩],.node 131071 361592 [⟨190753,1,0,[127,751]⟩,⟨249727,7,0,[1951]⟩,⟨252151,3,0,[43,733]⟩,⟨262111,5,0,[8191]⟩],.node 190753 354197 [⟨249727,7,0,[1951]⟩,⟨252151,3,0,[43,733]⟩,⟨262111,5,0,[8191]⟩],.node 249727 392672 [⟨252151,3,0,[43,733]⟩,⟨262111,5,0,[8191]⟩],.node 252151 325405 [⟨262111,5,0,[8191]⟩],.node 262111 403860 [],.node 262111 448526 [],.node 252151 295550 [⟨262111,5,0,[8191]⟩],.node 262111 315687 [],.node 262111 386923 [],.node 249727 390766 [⟨252151,3,0,[43,733]⟩,⟨262111,5,0,[8191]⟩],.node 252151 351229 [⟨262111,5,0,[8191]⟩],.node 262111 396123 [],.node 262111 433303 [],.node 252151 324824 [⟨262111,5,0,[8191]⟩],.node 262111 345489 [],.node 262111 386009 [],.node 190753 223075 [],.node 249727 260835 [⟨252151,3,0,[43,733]⟩],.node 252151 252151 [],.node 252151 252151 [],.node 15607 112240 []]
    []
  · decide +kernel
  · exact (closed_nil _)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem node14 : ¬ Viable config ⟨751,[43,61,127,733,751],0,⟨31376157636965695488,24808017545776199801⟩⟩ := by
  apply close_chunk config ⟨751,[43,61,127,733,751],0,⟨31376157636965695488,24808017545776199801⟩⟩
    [.node 1460 15024 [⟨1951,5,0,[61]⟩,⟨5503,7,0,[43]⟩,⟨6007,3,0,[751]⟩,⟨8191,13,0,[]⟩],.ref,.node 5503 20665 [⟨6007,3,0,[751]⟩,⟨8191,13,0,[]⟩,⟨15493,1,0,[61,127]⟩],.node 6007 31502 [⟨8191,13,0,[]⟩,⟨15493,1,0,[61,127]⟩,⟨31231,9,0,[61]⟩],.node 8191 61427 [⟨15493,1,0,[61,127]⟩,⟨16381,1,0,[8191]⟩,⟨31231,9,0,[61]⟩],.node 15493 76446 [⟨16381,1,0,[8191]⟩],.node 16381 131071 [⟨131071,17,0,[]⟩],.node 131071 143336 [],.node 16381 89346 [⟨31231,9,0,[61]⟩],.node 31231 117313 [],.node 31231 73468 [],.node 15493 31634 [],.node 31231 31571 [],.node 8191 33166 [⟨15493,1,0,[61,127]⟩,⟨16381,1,0,[8191]⟩,⟨31231,9,0,[61]⟩],.node 15493 33639 [⟨16381,1,0,[8191]⟩],.node 16381 42332 [],.node 16381 39897 [⟨31231,9,0,[61]⟩],.node 31231 42242 [],.node 31231 33582 [],.node 15493 16910 [],.node 6007 20034 [⟨8191,13,0,[]⟩,⟨15493,1,0,[61,127]⟩],.node 8191 31825 [⟨15493,1,0,[61,127]⟩,⟨16381,1,0,[8191]⟩,⟨20983,3,0,[43,61]⟩,⟨31231,9,0,[61]⟩],.node 15493 31998 [⟨16381,1,0,[8191]⟩],.node 16381 39766 [],.node 16381 37973 [⟨20983,3,0,[43,61]⟩,⟨31231,9,0,[61]⟩],.node 20983 36248 [],.node 31231 39686 [],.node 20983 28394 [],.node 31231 31947 [],.node 15493 16214 [],.node 8191 22078 [⟨15493,1,0,[61,127]⟩,⟨16381,1,0,[8191]⟩,⟨20983,3,0,[43,61]⟩],.node 15493 19303 [⟨16381,1,0,[8191]⟩],.node 16381 20524 [],.node 16381 23729 [⟨20983,3,0,[43,61]⟩],.node 20983 20983 [],.node 20983 20983 []]
    [⟨1951,[43,127,733,751,1951],0,⟨61246259707357037592576,48400442231809365811751⟩⟩]
  · decide +kernel
  · exact (closed_cons node15 (closed_nil _))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem node6 : ¬ Viable config ⟨61,[23,43,47,61],0,⟨1206779904,966892883⟩⟩ := by
  apply close_chunk config ⟨61,[23,43,47,61],0,⟨1206779904,966892883⟩⟩
    [.node 71 584 [⟨127,7,0,[]⟩,⟨367,4,0,[23]⟩,⟨487,3,0,[61]⟩],.node 163 1713 [⟨367,4,0,[23]⟩,⟨487,3,0,[61]⟩,⟨751,4,0,[47]⟩,⟨1471,6,0,[23]⟩],.node 367 3209 [⟨487,3,0,[61]⟩,⟨733,1,0,[367]⟩,⟨751,4,0,[47]⟩,⟨1951,5,0,[61]⟩],.node 752 8191 [⟨5503,7,0,[43]⟩,⟨8191,13,0,[]⟩],.node 5503 8466 [⟨8191,13,0,[]⟩],.node 8191 11332 [],.node 8191 9397 [],.node 733 5707 [⟨751,4,0,[47]⟩,⟨1951,5,0,[61]⟩,⟨5503,7,0,[43]⟩],.ref,.node 1951 8066 [⟨5503,7,0,[43]⟩],.node 5503 8191 [⟨8191,13,0,[]⟩],.node 8191 9130 [],.node 5503 5760 [],.node 751 5603 [⟨1951,5,0,[61]⟩,⟨5503,7,0,[43]⟩],.node 1951 7859 [⟨5503,7,0,[43]⟩,⟨6007,3,0,[751]⟩],.node 5503 8191 [⟨6007,3,0,[751]⟩,⟨8191,13,0,[]⟩],.node 6007 8191 [⟨8191,13,0,[]⟩],.node 8191 10417 [],.node 8191 8802 [],.node 6007 8191 [⟨8191,13,0,[]⟩],.node 8191 8516 [],.node 5503 5628 [],.node 1951 3827 [],.node 487 2641 [⟨751,4,0,[47]⟩,⟨1471,6,0,[23]⟩,⟨2161,1,0,[23,47]⟩],.node 751 4074 [⟨1471,6,0,[23]⟩],.node 1471 5633 [⟨5503,7,0,[43]⟩],.node 5503 5667 [],.node 1471 3219 [],.node 2161 2161 [],.node 751 2219 [⟨1471,6,0,[23]⟩,⟨1951,5,0,[61]⟩],.node 1471 2542 [⟨1951,5,0,[61]⟩],.node 1951 2828 [],.node 1951 2298 [],.node 1471 1786 [],.node 367 729 [⟨487,3,0,[61]⟩],.node 487 875 [⟨733,1,0,[367]⟩,⟨751,4,0,[47]⟩],.node 733 970 [⟨751,4,0,[47]⟩],.node 751 1137 [],.node 751 954 [],.node 487 626 []]
    [⟨751,[43,61,127,733,751],0,⟨31376157636965695488,24808017545776199801⟩⟩]
  · decide +kernel
  · exact (closed_cons node14 (closed_nil _))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem node2 : ¬ Viable config ⟨23,[11,23],1,⟨288,253⟩⟩ := by
  apply close_chunk config ⟨23,[11,23],1,⟨288,253⟩⟩
    [.node 23 66 [⟨31,5,0,[]⟩,⟨43,2,0,[11]⟩,⟨47,4,1,[]⟩],.node 31 127 [⟨43,2,0,[11]⟩,⟨47,4,1,[]⟩,⟨61,1,0,[31]⟩,⟨127,7,0,[]⟩],.node 43 156 [⟨47,4,1,[]⟩,⟨61,1,0,[31]⟩,⟨127,7,0,[]⟩,⟨137,1,1,[23]⟩],.node 47 267 [⟨61,1,0,[31]⟩,⟨127,7,0,[]⟩],.ref,.node 127 452 [⟨367,4,0,[23]⟩],.node 367 480 [],.node 61 230 [⟨127,7,0,[]⟩,⟨137,1,1,[23]⟩,⟨191,6,1,[]⟩],.node 127 371 [⟨137,1,1,[23]⟩,⟨191,6,1,[]⟩,⟨257,1,1,[43]⟩,⟨367,4,0,[23]⟩],.node 137 407 [],.node 191 461 [⟨367,4,0,[23]⟩],.node 367 493 [⟨487,3,0,[61]⟩],.node 487 495 [],.node 257 314 [],.node 367 373 [],.node 137 198 [],.node 191 247 [],.node 127 226 [⟨137,1,1,[23]⟩,⟨191,6,1,[]⟩],.node 137 193 [],.node 191 242 [],.node 137 137 [],.node 47 151 [⟨61,1,0,[31]⟩,⟨127,7,0,[]⟩],.node 61 218 [⟨127,7,0,[]⟩],.node 127 346 [],.node 127 215 [],.node 61 138 [⟨127,7,0,[]⟩,⟨131,2,1,[11]⟩,⟨137,1,1,[23]⟩],.node 127 190 [⟨131,2,1,[11]⟩,⟨137,1,1,[23]⟩],.node 131 149 [],.node 137 146 [],.node 131 131 [],.node 137 137 [],.node 127 137 [⟨131,2,1,[11]⟩,⟨137,1,1,[23]⟩],.node 131 131 [],.node 137 137 [],.node 43 89 [⟨47,4,1,[]⟩],.node 47 127 [⟨127,7,0,[]⟩],.node 127 130 [],.node 47 84 []]
    [⟨61,[23,43,47,61],0,⟨1206779904,966892883⟩⟩]
  · decide +kernel
  · exact (closed_cons node6 (closed_nil _))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem node0 : ¬ Viable config ⟨3,[],3,⟨1,1⟩⟩ := by
  apply close_chunk config ⟨3,[],3,⟨1,1⟩⟩
    [.node 3 31 [⟨11,2,1,[]⟩,⟨23,3,1,[]⟩,⟨31,5,0,[]⟩],.node 11 45 [⟨23,3,1,[]⟩,⟨31,5,0,[]⟩,⟨43,2,0,[11]⟩],.ref,.node 31 79 [⟨43,2,0,[11]⟩,⟨47,4,1,[]⟩,⟨61,1,0,[31]⟩,⟨71,3,2,[]⟩],.node 43 102 [⟨47,4,1,[]⟩,⟨61,1,0,[31]⟩,⟨71,3,2,[]⟩],.node 47 127 [⟨61,1,0,[31]⟩,⟨127,7,0,[]⟩],.node 61 142 [⟨127,7,0,[]⟩],.node 127 197 [⟨191,6,1,[]⟩],.node 191 199 [],.node 127 140 [],.node 61 127 [⟨71,3,2,[]⟩,⟨127,7,0,[]⟩],.node 71 118 [],.node 127 129 [],.node 71 76 [],.node 47 100 [⟨61,1,0,[31]⟩],.node 61 126 [],.node 61 88 [⟨71,3,2,[]⟩],.node 71 71 [],.node 71 71 [],.node 43 46 [],.node 23 31 [⟨31,5,0,[]⟩],.node 31 53 [⟨47,4,1,[]⟩],.node 47 57 [],.node 31 38 []]
    [⟨23,[11,23],1,⟨288,253⟩⟩]
  · decide +kernel
  · exact (closed_cons node2 (closed_nil _))

theorem empty : ¬ Viable config ⟨3,[],3,⟨1,1⟩⟩ := node0
end OddSmallThree

-- TripleCertificate

-- Source fragment partition/TripleSeedData.lean
/- The actual H2 balance strips to the specified support. All powers of three
    left in the smaller cyclotomic factor are retained in its valuation. -/

namespace CoreElevenTriple

open H2SeedResidues Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

def forcedSet : Finset ℕ := {7,17,67,83,331,661}
def W (m : ℕ) : ℕ := (2^m+1)/3
def V (m : ℕ) : ℕ := ((2^m)^2-2^m+1)/3
def shifts (R : Finset ℕ) : ℕ := ∏ p∈R,(p+1)
def labels (R : Finset ℕ) : ℕ := ∏ p∈R,p
def weight (R : Finset ℕ) : ℚ := ∏ p∈R,(1+1/(p:ℚ))
def bits (R : Finset ℕ) : ℕ := ∑ p∈R,(p+1).factorization 2
def charge (M : ℕ) (R : Finset ℕ) : ℕ := M.factorization 3+∑ p∈R,(p+1).factorization 3
def oddFee (p : ℕ) : ℕ := (p+1)/2^(p+1).factorization 2

theorem stripped_balance {a : ℕ} {S : Finset ℕ} (h : Balance a (3^11) S) :
    forcedSet ⊆ S ∧
    (∀ p∈S \ forcedSet,p.Prime ∧ p≠2 ∧ p≠3) ∧
    (2^a+1)*8192*shifts (S \ forcedSet)=2^(a+1)*6561*labels (S \ forcedSet) := by
  have two : 2 ∣ 2^a*3^11 := dvd_mul_of_dvd_left (dvd_pow_self 2 h.positive.ne') _
  have three : 3 ∣ 2^a*3^11 := dvd_mul_of_dvd_right (dvd_pow_self 3 (by decide : 11≠0)) _
  have pair (q : ℕ) (hq : q∈S) : q.Prime ∧ q≠2 := by
    refine ⟨h.prime q hq,?_⟩
    rintro rfl
    exact h.disjoint 2 hq two
  have sigma3 : sigma (3^11) = 1+3^11 := by
    unfold sigma
    rw [Nat.primeFactors_prime_pow (by decide : 11≠0) Nat.prime_three,Finset.prod_singleton,
      Nat.factorization_pow_self Nat.prime_three]
  have incoming := h.equation
  rw [sigma_two_power h.positive h.odd,sigma3] at incoming
  have E : (2^a+1)*(1+3^11)*(∏ p∈S,(p+1))=2^(a+1)*3^11*(∏ p∈S,p) := by
    have exp : 2*(2^a*3^11)=2^(a+1)*3^11 := by ring
    have sw : (∏ p∈S,(p+1))=∏ p∈S,(1+p) :=
      Finset.prod_congr rfl (fun p _ => Nat.add_comm p 1)
    rw [←exp,sw]
    exact incoming
  have ternary : ∀ q, q.Prime → q∣3^11 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts pair ternary E
  have fixed := E1052Strip.forced_fixed child seed
  refine ⟨fixed,?_,E1052Strip.strip_eleven fixed E⟩
  intro q hq
  have mem := (mem_sdiff.mp hq).1
  refine ⟨(pair q mem).1,(pair q mem).2,?_⟩
  rintro rfl
  exact h.disjoint 3 mem three

structure SeedData (m : ℕ) : Prop where
  ternary : 9*W m*V m=2^(3*m)+1
  first : 3*W m=2^m+1
  second : 3*V m=(2^m)^2-2^m+1
  positiveW : 0<W m
  positiveV : 0<V m
  coprime : Nat.Coprime (W m) (V m)
  oddW : ¬2∣W m
  oddV : ¬2∣V m
  noThreeV : ¬3∣V m
  valuationW : (W m).factorization 3=m.factorization 3

/-- Writing 2^m=3b+2 gives W=b+1 and V=3b(b+1)+1, as in
    OddTripleAudit.seed_split. Evaluating v₃(2^m+1) supplies the charge on W. -/
theorem seed_data {m : ℕ} (odd : Odd m) : SeedData m := by
  let x : ℕ := 2^m
  let b := x/3
  have xr : x%3=2 := by
    obtain ⟨k,hk⟩ := odd
    have ex : m=2*k+1 := by omega
    have base : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    have hp : (2^m:ℕ) ≡ 2 [MOD 3] := calc
      2^m = ((2:ℕ)^2)^k*2 := by rw [←pow_mul,←pow_succ,←ex]
      _ ≡ 2 [MOD 3] := by simpa only [one_pow,one_mul] using (base.pow k).mul_right 2
    exact hp
  have xb : x=3*b+2 := by dsimp [b]; omega
  have ew : W m=b+1 := by change (x+1)/3=b+1; omega
  have bx : x≤x^2 := by have xp : 1≤x := Nat.two_pow_pos m; nlinarith
  have poly : x^2-x+1=3*(3*b*(b+1)+1) := by
    rw [xb] at bx ⊢
    have sub := Nat.sub_add_cancel bx
    nlinarith only [sub]
  have ev : V m=3*b*(b+1)+1 := by change (x^2-x+1)/3=_; rw [poly]; simp
  have first : 3*W m=x+1 := by omega
  have second : 3*V m=x^2-x+1 := by rw [ev,poly]
  have all : 9*W m*V m=2^(3*m)+1 := by
    have exp : (2:ℕ)^(3*m)=x^3 := by dsimp [x]; rw [←pow_mul,Nat.mul_comm]
    rw [exp,ew,ev,xb]
    ring
  have wp : 0<W m := by omega
  have vp : 0<V m := by rw [ev]; omega
  have c : Nat.Coprime (W m) (V m) := by
    rw [ew,ev]
    exact (Nat.coprime_mul_right_add_right (b+1) 1 (3*b)).2 (by simp)
  have nd : ¬2 ∣ 9*W m*V m := by
    rw [all]
    have mp := odd.pos
    have d : 2∣(2:ℕ)^(3*m) := dvd_pow_self 2 (by omega)
    omega
  have nW : ¬2∣W m := fun d => nd ((d.mul_left 9).mul_right _)
  have nV : ¬2∣V m := fun d => nd (d.mul_left _)
  have n3 : ¬3∣V m := by rw [ev,Nat.mul_assoc]; omega
  have val := odd_seed_valuation odd
  change (x+1).factorization 3=1+m.factorization 3 at val
  rw [←first,Nat.factorization_mul (by decide) wp.ne',Finsupp.add_apply,
    Nat.prime_three.factorization_self] at val
  exact ⟨all,first,second,wp,vp,c,nW,nV,n3,by omega⟩

end CoreElevenTriple


-- Source fragment partition/TriplePartition.lean
/- Two-component specialization of @VestigeClub's source-component machinery
    (PRs #45898 and #46557), via the lead's E11PairForest. Both components
    retain the part of the seed divisible by 3 in their ternary charge. -/

namespace CoreElevenTriple

open H2SeedResidues Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

structure Component (M : ℕ) (R : Finset ℕ) : Prop where
  prime : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3
  excluded : ∀ p ∈ R, p ∉ forcedSet
  children : ∀ p ∈ R, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈R
  uniqueSupply : ∀ p∈R, ∀ p'∈R, ∀ q, q.Prime → q≠2 → q≠3 →
    q∣p+1 → q∣p'+1 → p=p'
  squareFreeSupply : ∀ p∈R, ∀ q, q.Prime → q≠2 → q≠3 → ¬q*q∣p+1
  fullBalance : M*(∏ p∈R,(p+1)) = 2^(bits R)*3^(charge M R)*(∏ p∈R,p)
  oddBalance : M*(∏ p∈R, oddFee p) = 3^(charge M R)*labels R
  weight_eq : weight R*(M : ℚ) = 2^(bits R)*3^(charge M R)
  weight_lo : 1 ≤ weight R
  weight_hi : weight R < 6561/4096

structure Partition (m : ℕ) (S P Q : Finset ℕ) : Prop where
  disjoint : Disjoint P Q
  union_eq : P∪Q=S \ forcedSet
  firstComponent : Component (W m) P
  secondComponent : Component (V m) Q
  ternaryBudget : charge (W m) P + charge (V m) Q = 6
  binaryBudget : bits P + bits Q + 12 = 3*m

theorem shifts_pos (R : Finset ℕ) : 0 < shifts R :=
  Finset.prod_pos fun p _ => Nat.succ_pos p

theorem shifts_val (R : Finset ℕ) (r : ℕ) :
    (shifts R).factorization r = ∑ p∈R, (p+1).factorization r := by
  exact Nat.factorization_prod_apply (p := r) (fun p _ => Nat.succ_ne_zero p)

theorem mul_val {x y : ℕ} (hx : 0<x) (hy : 0<y) (p : ℕ) :
    (x*y).factorization p=x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul hx.ne' hy.ne',Finsupp.add_apply]

theorem shifts_oddPart (R : Finset ℕ) :
    shifts R = 2^(bits R) * ∏ p∈R, oddFee p := by
  unfold shifts bits
  rw [←Finset.prod_pow_eq_pow_sum, ←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  exact (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm

private theorem weight_mono {R Q : Finset ℕ} (sub : R⊆Q) :
    weight R ≤ weight Q :=
  Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => 1+1/(p:ℚ)) sub
    (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))

private theorem whole_upper {a : ℕ} {Q : Finset ℕ} (prime : ∀q∈Q, q.Prime)
    (E : (2^a+1)*8192*shifts Q=2^(a+1)*6561*labels Q) :
    weight Q < 6561/4096 := by
  have hp : 0<labels Q := Finset.prod_pos fun q hq => (prime q hq).pos
  have hs := shifts_pos Q
  have small : shifts Q * 4096 < 6561 * labels Q := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2^a) h
    rw [pow_succ] at E
    nlinarith only [E,hh,hs]
  have h := E11PairForest.abundance prime
  change weight Q = (shifts Q:ℚ)/(labels Q:ℚ) at h
  rw [h]
  apply (div_lt_div_iff₀ (by exact_mod_cast hp) (by norm_num)).mpr
  exact_mod_cast small

private theorem component_values {M : ℕ} {R : Finset ℕ} (pr : ∀q∈R,q.Prime)
    (eqn : M*shifts R=2^(bits R)*3^(charge M R)*labels R) :
    M*(∏p∈R,oddFee p)=3^(charge M R)*labels R ∧
    weight R*(M:ℚ)=2^(bits R)*3^(charge M R) := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (bits R))
    rw [shifts_oddPart] at eqn
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using eqn
  · have hp : 0<labels R := Finset.prod_pos fun q hq => (pr q hq).pos
    have e : (M:ℚ)*(shifts R:ℚ)=(2:ℚ)^(bits R)*3^(charge M R)*(labels R:ℚ) := by
      exact_mod_cast eqn
    have h := E11PairForest.abundance pr
    change weight R=(shifts R:ℚ)/(labels R:ℚ) at h
    rw [h,div_mul_eq_mul_div]
    apply (div_eq_iff (by exact_mod_cast hp.ne')).mpr
    linear_combination e

theorem source_valuations {M : ℕ} (pos : 0<M) (odd : ¬2∣M) (R : Finset ℕ) :
    (M*shifts R).factorization 2=bits R ∧
    (M*shifts R).factorization 3=charge M R := by
  constructor
  · simp only [bits,mul_val pos (shifts_pos R) 2,Nat.factorization_eq_zero_of_not_dvd odd,
      zero_add,shifts_val]
  · simp only [charge,mul_val pos (shifts_pos R) 3,shifts_val]

/-- Supply conditions and component balance inherited from a stripped forest. -/
theorem component_from_stripped {a M : ℕ} {U R : Finset ℕ}
    (hU : ∀q∈U,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*8192*shifts U=2^(a+1)*6561*labels U)
    (sub : R⊆U) (excluded : ∀p∈R,p∉forcedSet)
    (closed : ∀p∈R,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈R)
    (eqn : M*shifts R = 2^(bits R)*3^(charge M R)*labels R) :
    Component M R := by
  have pr (q : ℕ) (hq : q∈U) : q.Prime ∧ q≠2 := ⟨(hU q hq).1,(hU q hq).2.1⟩
  have ker : ∀q, q.Prime → q∣6561 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=8) Nat.prime_three
  obtain ⟨_,_,uniq,_,_,square,_,_⟩ := facts pr ker E
  obtain ⟨bal,w⟩ := component_values (fun q hq => (hU q (sub hq)).1) eqn
  refine ⟨fun q hq => hU q (sub hq),excluded,closed,?_,?_,eqn,bal,w,?_,?_⟩
  · intro p hp r hr q pq q2 q3 dp dr
    exact uniq q pq q2 (by simpa using q3) p (sub hp) r (sub hr) dp dr
  · intro p hp q pq q2 q3
    exact square q pq q2 (by simpa using q3) p (sub hp)
  · exact Finset.one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)
  · exact (weight_mono sub).trans_lt (whole_upper (fun q hq => (hU q hq).1) E)

theorem support_split {U : Finset ℕ} (T : Fin 2 → Finset ℕ)
    (sub : ∀i,T i⊆U) (part : ∀q∈U,∃!i,q∈T i) :
    Disjoint (T 0) (T 1) ∧ T 0∪T 1=U := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro p left right
    exact (by decide : (0:Fin 2)≠1) ((part p (sub 0 left)).unique left right)
  · ext p
    constructor
    · intro hp
      exact (mem_union.mp hp).elim (fun h => sub 0 h) (fun h => sub 1 h)
    · intro hp
      obtain ⟨i,hi,_⟩ := part p hp
      fin_cases i
      · exact mem_union_left _ hi
      · exact mem_union_right _ hi

theorem pair_budgets {a : ℕ} {U : Finset ℕ}
    (hU : ∀q∈U,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*8192*shifts U=2^(a+1)*6561*labels U)
    (C : Fin 2 → ℕ) (T : Fin 2 → Finset ℕ)
    (src : 3*∏i,C i=2^a+1) (cpos : ∀i,0<C i)
    (sub : ∀i,T i⊆U) (part : ∀q∈U,∃!i,q∈T i) :
    ((∑i,(C i*shifts (T i)).factorization 2)+12=a) ∧
    ((∑i,(C i*shifts (T i)).factorization 3)+1=8) := by
  let X (i : Fin 2) := C i*shifts (T i)
  have xpos (i : Fin 2) : 0<X i := Nat.mul_pos (cpos i) (shifts_pos _)
  have ex : 3*(∏i,X i)*8192=2^(a+1)*6561*∏q∈U,q := by
    have xp : (∏i,X i)=(∏i,C i)*shifts U := by
      simp only [X,shifts,Finset.prod_mul_distrib,E11PairForest.split_product sub part]
    calc _ = (3*∏i,C i)*8192*shifts U := by rw [xp]; ring
         _ = _ := by rw [src]; exact E
  exact E11PairForest.budgets hU X xpos ex

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem get_partition {m : ℕ} {S : Finset ℕ} (om : Odd m)
    (h : Balance (3*m) (3^11) S) : ∃ P Q, Partition m S P Q := by
  classical
  let U := S \ forcedSet
  obtain ⟨_,hU,E⟩ := stripped_balance h
  change ∀q∈U,q.Prime ∧ q≠2 ∧ q≠3 at hU
  change (2^(3*m)+1)*8192*shifts U=2^(3*m+1)*6561*labels U at E
  have K := seed_data om
  let C : Fin 2 → ℕ := ![W m,3*V m]
  have c0 : C 0=W m := rfl
  have c1 : C 1=3*V m := rfl
  have src : 3*∏i,C i=2^(3*m)+1 := by
    rw [Fin.prod_univ_two,c0,c1,←K.ternary]
    ring
  obtain ⟨T,sub,part,fac,closed,_⟩ := E11PairForest.grouped hU E C src
  let X (i : Fin 2) := C i*shifts (T i)
  have cpos (i : Fin 2) : 0<C i := by
    fin_cases i
    · exact K.positiveW
    · exact Nat.mul_pos (by decide) K.positiveV
  obtain ⟨s2,s3⟩ := pair_budgets hU E C T src cpos sub part
  change (∑i,(X i).factorization 2)+12=3*m at s2
  change (∑i,(X i).factorization 3)+1=8 at s3
  have oddC (i : Fin 2) : ¬2∣C i := by
    fin_cases i
    · exact K.oddW
    · change ¬2∣3*V m
      exact fun hd => (Nat.prime_two.dvd_mul.mp hd).elim (by decide : ¬2∣3) K.oddV
  have v2 (i : Fin 2) : (X i).factorization 2=bits (T i) :=
    (source_valuations (cpos i) (oddC i) (T i)).1
  have v30 : (X 0).factorization 3=charge (W m) (T 0) :=
    (source_valuations K.positiveW K.oddW (T 0)).2
  have v31 : (X 1).factorization 3=charge (V m) (T 1)+1 := by
    change ((3*V m)*shifts (T 1)).factorization 3=_
    rw [Nat.mul_assoc,mul_val (by decide : 0<3) (Nat.mul_pos K.positiveV (shifts_pos _)) 3,
      Nat.prime_three.factorization_self,(source_valuations K.positiveV K.oddV (T 1)).2]
    omega
  have two : bits (T 0)+bits (T 1)+12=3*m := by
    simpa only [Fin.sum_univ_two,v2] using s2
  have three : charge (W m) (T 0)+charge (V m) (T 1)=6 := by
    rw [Fin.sum_univ_two,v30,v31] at s3
    omega
  have eq0 := fac 0
  change C 0*shifts (T 0)=2^(X 0).factorization 2*3^(X 0).factorization 3*labels (T 0) at eq0
  rw [c0,v2,v30] at eq0
  have eq1 := fac 1
  change C 1*shifts (T 1)=2^(X 1).factorization 2*3^(X 1).factorization 3*labels (T 1) at eq1
  rw [c1,v2,v31,pow_succ] at eq1
  have eq1' : V m*shifts (T 1)=2^(bits (T 1))*3^(charge (V m) (T 1))*labels (T 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using eq1
  have build (i : Fin 2) (M : ℕ)
      (eqn : M*shifts (T i)=2^(bits (T i))*3^(charge M (T i))*labels (T i)) :
      Component M (T i) :=
    component_from_stripped hU E (sub i) (fun _ hp => (mem_sdiff.mp (sub i hp)).2) (closed i) eqn
  obtain ⟨dj,un⟩ := support_split T sub part
  exact ⟨T 0,T 1,dj,un,build 0 (W m) eq0,build 1 (V m) eq1',three,two⟩

/-- The W seed consumes exactly the ternary valuation of the odd coexponent. -/
theorem split_charges {m : ℕ} (om : Odd m) (P Q : Finset ℕ) :
    charge (W m) P=m.factorization 3+∑p∈P,(p+1).factorization 3 ∧
    charge (V m) Q=∑p∈Q,(p+1).factorization 3 := by
  have sd := seed_data om
  have vz : (V m).factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd sd.noThreeV
  constructor
  · unfold charge
    rw [sd.valuationW]
  · unfold charge
    rw [vz,zero_add]

/-- Finite preorder input. The seed may consume some of the ternary budget. -/
theorem shift_budget {M : ℕ} {R : Finset ℕ} {b : ℕ} (hb : charge M R≤b) :
    ¬3^(b+1) ∣ shifts R := by
  intro div
  have v := (Nat.prime_three.pow_dvd_iff_le_factorization (shifts_pos R).ne').mp div
  rw [shifts_val] at v
  unfold charge at hb
  omega

/-- Original exponent form, before extracting its odd quotient by three. -/
theorem at_multiple {a : ℕ} {S : Finset ℕ} (h : Balance a (3^11) S)
    (oa : Odd a) (d : 3∣a) : ∃ m P Q, a=3*m ∧ Odd m ∧ Partition m S P Q := by
  obtain ⟨m,rfl⟩ := d
  have om : Odd m := (Nat.odd_mul.mp oa).2
  obtain ⟨P,Q,hPQ⟩ := get_partition om h
  exact ⟨m,P,Q,rfl,om,hPQ⟩

end CoreElevenTriple


-- Source fragment scalar/ComponentArithmetic.lean
namespace OddTripleAudit

/-- Put x = 3t+2. The second factor is one modulo both three and the first factor. -/
theorem seed_split (t : ℕ) :
    (3*t+2)^3+1 = 9*(t+1)*(3*t*(t+1)+1) ∧
    Nat.Coprime (t+1) (3*t*(t+1)+1) ∧ Nat.Coprime 3 (3*t*(t+1)+1) := by
  refine ⟨by ring, (Nat.coprime_mul_right_add_right (t+1) 1 (3*t)).2 (by simp), ?_⟩
  rw [Nat.mul_assoc]
  exact (Nat.coprime_mul_left_add_right 3 1 (t*(t+1))).2 (by simp)

/-- Once the exact power of three is removed, the two components can be recovered
from the total equality and the absence of primes crossing between components. -/
theorem split_products {X Y P Q : ℕ} (heq : X * Y = P * Q)
    (hXQ : Nat.Coprime X Q) (hYP : Nat.Coprime Y P) : X = P ∧ Y = Q := by
  have hXP : X ∣ P := hXQ.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right X Y)
  have hPX : P ∣ X := hYP.symm.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right P Q)
  have hYQ : Y ∣ Q := hYP.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left Y X)
  have hQY : Q ∣ Y := hXQ.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left Q P)
  exact ⟨Nat.dvd_antisymm hXP hPX, Nat.dvd_antisymm hYQ hQY⟩

/-- The rational correction on each side of the cyclotomic factor split. -/
theorem correction_bounds {x u : ℚ} (hu : 1 < u) (hux : u ≤ x) :
    (u / (u+1) ≤ x / (x+1) ∧ x / (x+1) < u / (u-1)) ∧
    (u / (u+1) ≤ x^2 / (x^2-x+1) ∧ x^2 / (x^2-x+1) < u / (u-1)) := by
  have hx : 1 < x := hu.trans_le hux
  have hxpos : 0 < x := by linarith
  have hp : 0 < x^2-x+1 := by nlinarith [sq_nonneg (x-1)]
  have hl : u / (u+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hh : 1 < u / (u-1) := (one_lt_div (by linarith)).mpr (by linarith)
  constructor
  · constructor
    · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    · exact lt_trans ((div_lt_one (by linarith)).mpr (by linarith)) hh
  · constructor
    · exact hl.trans ((one_le_div hp).mpr (by linarith))
    · have h₁ : x^2/(x^2-x+1) < x/(x-1) := by
        apply (div_lt_div_iff₀ hp (by linarith)).mpr
        nlinarith
      have h₂ : x/(x-1) ≤ u/(u-1) := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith
      exact h₁.trans_le h₂

private def U : ℕ := 2^88

/-- Cross multiplication of the rational interval containing the dyadic base. -/
def InWindow (j s : ℕ) : Prop :=
  (U-1)*2^s ≤ U*3^(j+1) ∧ 4096*U*3^(j+1) ≤ 6561*(U+1)*2^s

private instance (j s : ℕ) : Decidable (InWindow j s) := by unfold InWindow; infer_instance

def Listed (j s : ℕ) : Prop :=
  (j,s) = (0,1) ∨ (j,s) = (1,3) ∨ (j,s) = (3,6) ∨ (j,s) = (5,9) ∨ (j,s) = (6,11)

private instance (j s : ℕ) : Decidable (Listed j s) := by unfold Listed; infer_instance

theorem allocation {j s : ℕ} (hj : j ≤ 6) (hw : InWindow j s) : Listed j s := by
  have hs : s ≤ 12 := by
    by_contra! h
    have hpow : 2^13 ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
    have jpow : 3^(j+1) ≤ 3^7 := Nat.pow_le_pow_right (by decide) (by omega)
    have c := (Nat.mul_le_mul_left (U-1) hpow).trans
      (hw.1.trans (Nat.mul_le_mul_left U jpow))
    exact (by decide : ¬ (U-1)*2^13 ≤ U*3^7) c
  have table : ∀ j : Fin 7, ∀ s : Fin 13, InWindow j.val s.val → Listed j.val s.val :=
    by decide +kernel
  exact table ⟨j, by omega⟩ ⟨s, by omega⟩ hw

theorem allocation_pairs {j k s t : ℕ} (sum : j+k=6)
    (h₁ : InWindow j s) (h₂ : InWindow k t) :
    (j=0 ∧ k=6) ∨ (j=6 ∧ k=0) ∨ (j=1 ∧ k=5) ∨
    (j=5 ∧ k=1) ∨ (j=3 ∧ k=3) := by
  have H := allocation (by omega : j ≤ 6) h₁
  have K := allocation (by omega : k ≤ 6) h₂
  simp only [Listed, Prod.mk.injEq] at H K
  omega


end OddTripleAudit

-- Source fragment scalar/OddTripleScalar.lean
/- Scalar consequences of the two cyclotomic factors at core 3^11.
The rational center is located before running either finite search. -/

namespace OddTripleScalar

def cutoff : ℚ := 2^88
def lo : ℚ := cutoff/(cutoff+1)
def hi : ℚ := cutoff/(cutoff-1)
def center (j s : ℕ) : ℚ := 3^(j+1)/2^s

theorem locate {j k d : ℕ} {w z : ℚ}
    (wlo : 1 ≤ w) (whi : w ≤ 6561/4096) (zlo : lo ≤ z) (zhi : z < hi)
    (mass : w*2^d = 3^(j+1)*z*2^k) :
    ∃ s : ℕ, k+s=d ∧ OddTripleAudit.InWindow j s ∧
      center j s*lo ≤ w ∧ w < center j s*hi := by
  have three : (3:ℚ) ≤ 3^(j+1) := by
    rw [pow_succ]
    have one : (1:ℚ) ≤ 3^j := one_le_pow₀ (by norm_num)
    linarith
  have heavy : (2:ℚ) < 3^(j+1)*z := by
    exact (by norm_num [lo,cutoff] : (2:ℚ) < 3*lo).trans_le
      (mul_le_mul three zlo (by norm_num [lo,cutoff]) (by positivity))
  have kd : k ≤ d := by
    by_contra! h
    have p : (2:ℚ)^d ≤ 2^k := pow_le_pow_right₀ (by norm_num) h.le
    have a := mul_lt_mul_of_pos_right heavy (by positivity : (0:ℚ) < 2^d)
    have b := mul_le_mul_of_nonneg_left p (by linarith only [heavy] : 0 ≤ (3:ℚ)^(j+1)*z)
    have c := mul_lt_mul_of_pos_right (whi.trans_lt (by norm_num : (6561:ℚ)/4096 < 2))
      (by positivity : (0:ℚ) < 2^d)
    linarith only [mass,a,b,c]
  let s := d-k
  have sd : s+k=d := Nat.sub_add_cancel kd
  have p : (2:ℚ)^d = 2^s*2^k := by rw [←pow_add,sd]
  have mass' : w*2^s = 3^(j+1)*z := by
    apply mul_right_cancel₀ (show (2:ℚ)^k≠0 by positivity)
    rw [mul_assoc,←p,mass]
  have cw : w = center j s*z := by
    unfold center
    rw [div_mul_eq_mul_div,eq_div_iff (show (2:ℚ)^s≠0 by positivity)]
    exact mass'
  have cpos : (0:ℚ) < center j s := by unfold center; positivity
  refine ⟨s,by omega,?_,?_,?_⟩
  · have lower : (2:ℚ)^s < 3^(j+1)*hi := calc
      (2:ℚ)^s = 1*2^s := by rw [one_mul]
      _ ≤ w*2^s := mul_le_mul_of_nonneg_right wlo (by positivity)
      _ = 3^(j+1)*z := mass'
      _ < 3^(j+1)*hi := mul_lt_mul_of_pos_left zhi (by positivity)
    have upper : (3:ℚ)^(j+1)*lo ≤ (6561/4096)*2^s := calc
      (3:ℚ)^(j+1)*lo ≤ 3^(j+1)*z := mul_le_mul_of_nonneg_left zlo (by positivity)
      _ = w*2^s := mass'.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right whi (by positivity)
    unfold hi at lower
    unfold lo at upper
    rw [←mul_div_assoc] at lower upper
    have h₁ := (lt_div_iff₀ (show 0 < cutoff-1 by norm_num [cutoff])).mp lower
    have h₂ := (div_le_iff₀ (show 0 < cutoff+1 by norm_num [cutoff])).mp upper
    have l : (cutoff-1)*(2:ℚ)^s ≤ cutoff*3^(j+1) := by linarith only [h₁]
    have r : 4096*cutoff*(3:ℚ)^(j+1) ≤ 6561*(cutoff+1)*2^s := by linarith only [h₂]
    change (((2:ℕ)^88-1)*2^s ≤ 2^88*3^(j+1)) ∧ (4096*2^88*3^(j+1) ≤ 6561*(2^88+1)*2^s)
    norm_num [cutoff] at l r ⊢
    exact ⟨by exact_mod_cast l,by exact_mod_cast r⟩
  · rw [cw]
    exact mul_le_mul_of_nonneg_left zlo cpos.le
  · rw [cw]
    exact mul_lt_mul_of_pos_left zhi cpos

theorem bands {j k d : ℕ} {w z : ℚ}
    (budget : j ≤ 6) (wlo : 1 ≤ w) (whi : w ≤ 6561/4096) (zlo : lo ≤ z) (zhi : z < hi)
    (mass : w*2^d = 3^(j+1)*z*2^k) :
    ∃ s : ℕ, OddTripleAudit.Listed j s ∧ center j s*lo ≤ w ∧ w < center j s*hi := by
  obtain ⟨s,_,win,lower,upper⟩ := locate wlo whi zlo zhi mass
  exact ⟨s,OddTripleAudit.allocation budget win,lower,upper⟩

end OddTripleScalar


-- Source fragment scalar/CyclotomicWeights.lean
namespace OddTripleWeights

/-- Multiply the normalized component weight by the homogeneous power of two. -/
theorem first {m M k j : ℕ} {w : ℚ} (seed : 3*M=2^m+1)
    (unit : w*(M:ℚ)=2^k*3^j) :
    w*2^m = 3^(j+1)*((2:ℚ)^m/(2^m+1))*2^k := by
  let x : ℚ := 2^m
  have se : (3:ℚ)*M=x+1 := by dsimp [x]; exact_mod_cast seed
  have we : w*(x+1) = 3*((2:ℚ)^k*3^j) := by
    rw [←se]
    linear_combination 3*unit
  have pos : 0 < x+1 := by dsimp [x]; positivity
  calc w*x = w*(x+1)*(x/(x+1)) := by rw [mul_assoc,mul_div_cancel₀ _ pos.ne']
       _ = 3^(j+1)*(x/(x+1))*2^k := by rw [we,pow_succ]; ring

theorem second {m M k j : ℕ} {w : ℚ} (seed : 3*M=(2^m)^2-2^m+1)
    (unit : w*(M:ℚ)=2^k*3^j) :
    w*2^(2*m) = 3^(j+1)*(((2:ℚ)^m)^2/(((2:ℚ)^m)^2-2^m+1))*2^k := by
  let x : ℚ := 2^m
  have whole : (2:ℕ)^m ≤ (2^m)^2 := by
    have one : 1 ≤ (2:ℕ)^m := Nat.two_pow_pos m
    simpa only [pow_two,mul_one] using Nat.mul_le_mul_left ((2:ℕ)^m) one
  have sn : 3*M+2^m=(2^m)^2+1 := by
    have := Nat.sub_add_cancel whole
    omega
  have sq : (3:ℚ)*M+x=x^2+1 := by dsimp [x]; exact_mod_cast sn
  have se : (3:ℚ)*M=x^2-x+1 := by linarith only [sq]
  have we : w*(x^2-x+1)=3*((2:ℚ)^k*3^j) := by
    rw [←se]
    linear_combination 3*unit
  have pos : 0 < x^2-x+1 := by nlinarith [sq_nonneg (2*x-1)]
  have power : (2:ℚ)^(2*m)=x^2 := by dsimp [x]; rw [←pow_mul,Nat.mul_comm]
  calc w*2^(2*m) = w*x^2 := by rw [power]
       _ = w*(x^2-x+1)*(x^2/(x^2-x+1)) := by rw [mul_assoc,mul_div_cancel₀ _ pos.ne']
       _ = 3^(j+1)*(x^2/(x^2-x+1))*2^k := by rw [we,pow_succ]; ring

end OddTripleWeights


-- Source fragment finite/OddSmallInputs.lean
/- A full integer component identity supplies the entire initial window invariant. -/

namespace OddSmallInputs

open Finset Core243Large
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

theorem valid {M bits j : ℕ} {T : Finset ℕ} (cfg : Cfg)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : M * (∏ p ∈ T, (p + 1)) = 2^bits * 3^j * (∏ p ∈ T, p))
    (excluded : ∀ p ∈ T, p ∉ cfg.fixed)
    (lo : cfg.lower.val ≤ ∏ p ∈ T, (1 + 1 / (p : ℚ)))
    (hi : (∏ p ∈ T, (1 + 1 / (p : ℚ))) < cfg.upper.val) :
    Valid cfg ⟨3, [], j, ⟨1, 1⟩⟩ T := by
  have prime (p) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 :=
    ⟨(entries p hp).1, (entries p hp).2.1⟩
  have kernel (q : ℕ) (hq : q.Prime) (d : q ∣ 2^bits * 3^j) :
      q ∈ ({2, 3} : Finset ℕ) := by
    rcases hq.dvd_mul.mp d with d | d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow d)
      simp [eq]
    · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow d)
      simp [eq]
  have normalized : (2^0+1) * M * (∏ p ∈ T, (p + 1)) =
      2^(0+1) * (2^bits*3^j) * (∏ p ∈ T, p) := by
    calc
      _ = 2 * (M * (∏ p ∈ T, (p + 1))) := by ring
      _ = _ := by rw [E]; ring
  obtain ⟨child, _, unique, _, _, square, _, _⟩ :=
    facts (m := 0) prime kernel normalized
  have outside (q : ℕ) (q2 : q ≠ 2) (q3 : q ≠ 3) :
      q ∉ ({2, 3} : Finset ℕ) := by simp [q2, q3]
  have budget : ¬ 3^(j+1) ∣ ∏ p ∈ T, (p + 1) := by
    intro d
    have d' := d.mul_left M
    rw [E, pow_succ, show 2^bits*3^j*(∏ p ∈ T, p) =
      3^j*(2^bits*(∏ p ∈ T, p)) by ring] at d'
    have dv := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (3:ℕ)^j) d'
    rcases Nat.prime_three.dvd_mul.mp dv with pd | pd
    · exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow pd)
    · obtain ⟨p, hp, div⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp pd
      exact (entries p hp).2.2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (entries p hp).1).mp div).symm
  refine ⟨by change 3 ≤ 3; decide, by change ([] : List ℕ).Nodup; decide,
    by simp, ?_, ?_, ?_, ?_, excluded, budget,
    by change 0 < (1 : ℕ) ∧ 0 < (1 : ℕ); decide, ?_, ?_⟩
  · intro p hp
    obtain ⟨pp, p2, p3⟩ := entries p hp
    have p4 : p ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ pp)
    have low := pp.two_le
    exact ⟨pp, by omega, by change 3 < p; omega⟩
  · intro p hp q hq q2 q3 dvd
    simpa using child q hq q2 (outside q q2 q3) p hp dvd
  · intro p hp r hr q hq q2 q3 d₁ d₂
    exact unique q hq q2 (outside q q2 q3) p hp r hr d₁ d₂
  · intro p hp q hq q2 q3
    exact square q hq q2 (outside q q2 q3) p hp
  · simpa [Frac.val] using lo
  · simpa [Frac.val] using hi

/-- This root has terminal primes 31 and 43, a child 11 coming from 43+1,
    and two additional powers of three in the seed 11997 = 9*31*43. -/
theorem square_seed_control :
    Viable ⟨⟨1,1⟩,⟨2,1⟩,62,[3,5,7,17,67,83,331,661],by decide,by decide⟩
      ⟨3,[],3,⟨1,1⟩⟩ := by
  let T : Finset ℕ := {11,31,43}
  refine ⟨T, valid (M:=11997) (bits:=9) _ ?_ ?_ ?_ ?_ ?_⟩
  · intro p hp
    simp only [T, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel
  · intro p hp
    simp only [T, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · norm_num [T, Finset.prod_insert, Frac.val]
  · norm_num [T, Finset.prod_insert, Frac.val]

end OddSmallInputs


-- Source fragment finite/OddSmallRooms.lean
/- Exact finite component exclusions for the three relevant ternary charges. -/

namespace OddSmallRooms

open Core243Large Finset

def fixed : Finset ℕ := {7,17,67,83,331,661}
def lower (t : ℚ) : ℚ := t * ((2:ℚ)^88 / ((2:ℚ)^88+1))
def upper (t : ℚ) : ℚ := t * ((2:ℚ)^88 / ((2:ℚ)^88-1))
def Band (t : ℚ) (T : Finset ℕ) : Prop :=
  lower t ≤ (∏ p ∈ T, (1 + 1/(p:ℚ))) ∧
  (∏ p ∈ T, (1 + 1/(p:ℚ))) < upper t

theorem bounded_component {M bits j : ℕ} {T : Finset ℕ} (cfg : Cfg) (t : ℚ)
    (closed : ¬ Viable cfg ⟨3,[],j,⟨1,1⟩⟩)
    (bounds : cfg.lower.val = lower t ∧ cfg.upper.val = upper t)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : M*(∏ p ∈ T, (p + 1)) = 2^bits*3^j*(∏ p ∈ T, p))
    (excluded : ∀ p ∈ T, p ∉ cfg.fixed) (band : Band t T) : False := by
  apply closed
  refine ⟨T, OddSmallInputs.valid cfg entries E excluded ?_ ?_⟩
  · rw [bounds.1]
    exact band.1
  · rw [bounds.2]
    exact band.2

private theorem avoid {p : ℕ} (p3 : p ≠ 3) (h : p ∉ fixed) :
    p ∉ ([3,7,17,67,83,331,661] : List ℕ) := by
  simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or,
    fixed, Finset.mem_insert, Finset.mem_singleton] using And.intro p3 h

private theorem avoid_five {p : ℕ} (p3 : p ≠ 3) (p5 : p ≠ 5) (h : p ∉ fixed) :
    p ∉ ([3,5,7,17,67,83,331,661] : List ℕ) := by
  simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or,
    fixed, Finset.mem_insert, Finset.mem_singleton] using And.intro p3 (And.intro p5 h)

/-- At charge zero only the stripped core and three are removed. -/
theorem exclude_zero {M bits : ℕ} {T : Finset ℕ}
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : M*(∏ p ∈ T, (p + 1)) = 2^bits*3^0*(∏ p ∈ T, p))
    (stripped : ∀ p ∈ T, p ∉ fixed) (band : Band (3/2) T) : False := by
  apply bounded_component OddSmallZero.config (3/2) OddSmallZero.empty ?_ entries E ?_ band
  · norm_num [OddSmallZero.config, Frac.val, lower, upper]
  · intro p hp
    exact avoid (entries p hp).2.2 (stripped p hp)

/-- At charge one the upper edge of the actual weight interval implies five is absent. -/
theorem exclude_one {M bits : ℕ} {T : Finset ℕ}
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : M*(∏ p ∈ T, (p + 1)) = 2^bits*3^1*(∏ p ∈ T, p))
    (stripped : ∀ p ∈ T, p ∉ fixed) (five : 5 ∉ T)
    (band : Band (9/8) T) : False := by
  apply bounded_component OddSmallOne.config (9/8) OddSmallOne.empty ?_ entries E ?_ band
  · norm_num [OddSmallOne.config, Frac.val, lower, upper]
  · intro p hp
    exact avoid_five (entries p hp).2.2 (fun e => five (e ▸ hp)) (stripped p hp)

/-- This applies to the member of the equal-charge pair omitting five. -/
theorem exclude_three {M bits : ℕ} {T : Finset ℕ}
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : M*(∏ p ∈ T, (p + 1)) = 2^bits*3^3*(∏ p ∈ T, p))
    (stripped : ∀ p ∈ T, p ∉ fixed) (five : 5 ∉ T)
    (band : Band (81/64) T) : False := by
  apply bounded_component OddSmallThree.config (81/64) OddSmallThree.empty ?_ entries E ?_ band
  · norm_num [OddSmallThree.config, Frac.val, lower, upper]
  · intro p hp
    exact avoid_five (entries p hp).2.2 (fun e => five (e ▸ hp)) (stripped p hp)

end OddSmallRooms


-- Source fragment scalar/OddTripleExclusion.lean
/- The odd 3-divisibility disjunct in the registered five-small-prime step at 3^11. -/
namespace CoreElevenTriple

open Finset OddTripleScalar H2SeedResidues

theorem five_weight {R : Finset ℕ} (h : 5∈R) : (6:ℚ)/5 ≤ weight R := by
  have sub : ({5}:Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr h
  have m := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) sub
    (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  change (6:ℚ)/5 ≤ ∏p∈R,(1+1/(p:ℚ))
  norm_num only [Finset.prod_singleton,Nat.cast_ofNat] at m
  convert m using 1 <;> norm_num

theorem toBand {R : Finset ℕ} {j s : ℕ} {t : ℚ} (ct : center j s=t)
    (L : center j s*lo ≤ weight R) (H : weight R < center j s*hi) :
    OddSmallRooms.Band t R := by
  change t*lo ≤ weight R ∧ weight R < t*hi
  rw [←ct]
  exact ⟨L,H⟩

theorem close_component {M s : ℕ} {R : Finset ℕ} (C : Component M R)
    (lst : OddTripleAudit.Listed (charge M R) s)
    (low : center (charge M R) s*lo ≤ weight R)
    (high : weight R < center (charge M R) s*hi)
    (small : charge M R=0 ∨ charge M R=1 ∨ (charge M R=3 ∧ 5∉R)) : False := by
  have E := C.fullBalance
  have bound : charge M R ≤ 3 := by rcases small with h | h | ⟨h,_⟩ <;> omega
  rcases lst with H|H|H|H|H
  all_goals simp only [Prod.mk.injEq] at H
  · obtain ⟨hj,rfl⟩ := H
    rw [hj] at E low high
    exact OddSmallRooms.exclude_zero C.prime E C.excluded
      (toBand (by norm_num [center] : center 0 1=3/2) low high)
  · obtain ⟨hj,rfl⟩ := H
    rw [hj] at E low high
    have F : 5∉R := fun mem =>
      (not_lt_of_ge (five_weight mem))
        (high.trans_le (by norm_num [center,hi,cutoff] : center 1 3*hi ≤ (6:ℚ)/5))
    exact OddSmallRooms.exclude_one C.prime E C.excluded F
      (toBand (by norm_num [center] : center 1 3=9/8) low high)
  · obtain ⟨hj,rfl⟩ := H
    rw [hj] at E low high
    have F : 5∉R := by
      rcases small with q|q|⟨_,q⟩
      · omega
      · omega
      · exact q
    exact OddSmallRooms.exclude_three C.prime E C.excluded F
      (toBand (by norm_num [center] : center 3 6=81/64) low high)
  · omega
  · omega

theorem charge_cases {j s : ℕ} (h : OddTripleAudit.Listed j s) :
    j=0 ∨ j=1 ∨ j=3 ∨ j=5 ∨ j=6 := by
  simp only [OddTripleAudit.Listed,Prod.mk.injEq] at h
  omega

theorem no_odd_three {a : ℕ} {S : Finset ℕ} (balance : Balance a (3^11) S)
    (odd : Odd a) (lower : 262 ≤ a) (three : 3∣a) : False := by
  obtain ⟨m,rfl⟩ := three
  have om : Odd m := by
    rw [Nat.odd_iff] at odd ⊢
    omega
  have big : 88 ≤ m := by omega
  obtain ⟨P,Q,D⟩ := get_partition om balance
  have K := seed_data om
  have c := D.ternaryBudget
  have xp : cutoff ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) big
  have widths := OddTripleAudit.correction_bounds (by norm_num [cutoff] : 1 < cutoff) xp
  obtain ⟨s,L,Pl,Ph⟩ := bands (by omega : charge (W m) P ≤ 6)
    D.firstComponent.weight_lo D.firstComponent.weight_hi.le widths.1.1 widths.1.2
    (OddTripleWeights.first K.first D.firstComponent.weight_eq)
  obtain ⟨t,R,Ql,Qh⟩ := bands (by omega : charge (V m) Q ≤ 6)
    D.secondComponent.weight_lo D.secondComponent.weight_hi.le widths.2.1 widths.2.2
    (OddTripleWeights.second K.second D.secondComponent.weight_eq)
  have jp := charge_cases L
  have jq := charge_cases R
  by_cases p : charge (W m) P ≤ 1
  · exact close_component D.firstComponent L Pl Ph (by omega)
  by_cases q : charge (V m) Q ≤ 1
  · exact close_component D.secondComponent R Ql Qh (by omega)
  have middle : charge (W m) P=3 ∧ charge (V m) Q=3 := by omega
  by_cases h : 5∈P
  · have hq : 5∉Q := Finset.disjoint_left.mp D.disjoint h
    exact close_component D.secondComponent R Ql Qh (Or.inr (Or.inr ⟨middle.2,hq⟩))
  · exact close_component D.firstComponent L Pl Ph (Or.inr (Or.inr ⟨middle.1,h⟩))

end CoreElevenTriple


-- Source fragment scalar/OddThreeEndpoint.lean
/-- The 3-divisibility alternative in the registered odd-exponent bound at 3^11. -/
theorem CoreElevenTriple.genuine_no_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (eleven : n.factorization 3=11) (odd : padicValNat 2 n % 2=1)
    (lower : 262 ≤ padicValNat 2 n) : ¬3∣padicValNat 2 n := by
  have h := PureThreeOddAntichain.genuine_balance hn sole
  rw [eleven] at h
  exact CoreElevenTriple.no_odd_three h (Nat.odd_iff.mpr odd) lower


-- Source fragment scalar/OddThreeRegisteredLiteral.lean
namespace CoreElevenTriple

/-- Verbatim proposition of H1 in the merged reduction #42531. -/
theorem three_child :
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    (padicValNat 2 n % 6 = 3 ∨ padicValNat 2 n % 18 = 9) →
    ¬ 5 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 11 ∣ padicValNat 2 n → ¬ 13 ∣ padicValNat 2 n →
    3 * 409 ≤ padicValNat 2 n →
    (9 ∣ padicValNat 2 n → 9 * 409 ≤ padicValNat 2 n) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → q ≠ 3 → 409 ≤ q) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → q ≠ 3 → q ≤ 1450 → q ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447] : List ℕ)) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    padicValNat 2 n ≤ A := by
  refine ⟨0,?_⟩
  intro n perf sole eleven odd shape _ _ _ _ lower _ _ _ _
  have three : 3∣padicValNat 2 n := by rcases shape with h|h <;> omega
  exact False.elim (genuine_no_three perf sole eleven odd (by omega) three)

end CoreElevenTriple


end RickyDashErdos1052Three

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  RickyDashErdos1052Three.CoreElevenTriple.three_child
