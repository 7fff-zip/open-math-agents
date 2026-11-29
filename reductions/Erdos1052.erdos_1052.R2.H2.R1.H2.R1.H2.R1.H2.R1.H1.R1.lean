import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Prime descent in the odd base-five branch of the unitary-perfect-number problem

For each positive input, factor it into primes, retain each occurrence, and replace
each ordinary prime p by the factors of p+1. Two and five are terminals. This
triangular operation is injective on positive inputs. Applied to the balance
equation, the two seeds recover every ordinary prime in the support with its
multiplicity. The finite test below also suffices to reconstruct the equation.

Fix the odd exponent e and let b be e minus the total number of fives in the
descent from 1+5^e. Each selected Aurifeuillean quotient in a factor chain for
a/2 lies just above a power of two and must spend a five in the binary descent.
An initial factor five is reserved. Thus a/2 has at most b+1 prime factors
counted with multiplicity.

For a=4k+2 with k at least 10, both Aurifeuillean halves spend fives.
A lower half with zero fives would give an entire prime chain. Its ten
residues modulo eleven would imply 5 divides k, making a chain member
composite by the sixth cyclotomic polynomial. The two halves and the
fixed seed then give b=8, with allocations (1,7), (4,4), or (7,1), or b at
least 11. Both remaining statements ask only for a bound on the size of
the prime factors of a/2. The converse below proves that both are necessary.

Mathematical sources include M. V. Subbarao and L. J. Warren for the unitary
divisor product, Sophie Germain's fourth-power identity for the two factors,
and Jiho Lee's fixed-core dyadic interval. The exact parent is PR 60136.
-/

namespace Q5Descent
open Finset
open Finset

theorem atom_step :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  ∀ p r : ℕ, atom p r = (if p = r then 1 else 0) +
    if p.Prime ∧ 2 < p ∧ p ≠ 5 then
      ((p+1).primeFactorsList.map (fun q => if h : q < p then atom q r else 0)).sum
    else 0 := by
  intro atom p r
  exact WellFounded.fix_eq Nat.lt_wfRel.wf _ p
theorem visits_mul :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := by
  intro atom visits x y hx hy r
  have eq := ((Nat.perm_primeFactorsList_mul hx hy).map (fun p => atom p r)).sum_eq
  simpa [visits] using eq

theorem visits_prime :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {p : ℕ} (hp : p.Prime) (r : ℕ),
    visits p r = atom p r := by
  intro atom visits p hp r
  simp [visits, Nat.primeFactorsList_prime hp]

theorem visits_one :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ (r : ℕ),
    visits 1 r = 0 := by
  intro atom visits r
  simp [visits]

theorem visits_two :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ (r : ℕ),
    visits 2 r = (if 2 = r then 1 else 0) := by
  intro atom visits r
  have atom_step : ∀ p r : ℕ, atom p r = (if p = r then 1 else 0) + if p.Prime ∧ 2 < p ∧ p ≠ 5 then ((p+1).primeFactorsList.map (fun q => if h : q < p then atom q r else 0)).sum else 0 := @Q5Descent.atom_step
  have visits_prime : ∀ {p : ℕ} (hp : p.Prime) (r : ℕ),
    visits p r = atom p r := @Q5Descent.visits_prime
  rw [visits_prime Nat.prime_two,atom_step]
  simp

theorem visits_five :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ (r : ℕ),
    visits 5 r = (if 5 = r then 1 else 0) := by
  intro atom visits r
  have atom_step : ∀ p r : ℕ, atom p r = (if p = r then 1 else 0) + if p.Prime ∧ 2 < p ∧ p ≠ 5 then ((p+1).primeFactorsList.map (fun q => if h : q < p then atom q r else 0)).sum else 0 := @Q5Descent.atom_step
  have visits_prime : ∀ {p : ℕ} (hp : p.Prime) (r : ℕ),
    visits p r = atom p r := @Q5Descent.visits_prime
  rw [visits_prime (by decide : Nat.Prime 5),atom_step]
  simp

theorem small_child {q p : ℕ} (hp : p.Prime) (ht : 2 < p)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  have pr := Nat.prime_of_mem_primeFactorsList hq
  have divides := Nat.dvd_of_mem_primeFactorsList hq
  have ev := hp.odd_of_ne_two (by omega)
  have double : p+1 = 2*((p+1)/2) := by obtain ⟨k,hk⟩ := ev; omega
  rw [double] at divides
  rcases pr.dvd_mul.mp divides with tw | half
  · have := Nat.le_of_dvd (by decide : 0 < 2) tw
    omega
  · have := Nat.le_of_dvd (by omega : 0 < (p+1)/2) half
    omega

theorem visits_ordinary :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5) (r : ℕ),
    visits p r = (if p=r then 1 else 0) + visits (p+1) r := by
  intro atom visits p hp p2 p5 r
  have atom_step : ∀ p r : ℕ, atom p r = (if p = r then 1 else 0) + if p.Prime ∧ 2 < p ∧ p ≠ 5 then ((p+1).primeFactorsList.map (fun q => if h : q < p then atom q r else 0)).sum else 0 := @Q5Descent.atom_step
  have visits_prime : ∀ {p : ℕ} (hp : p.Prime) (r : ℕ),
    visits p r = atom p r := @Q5Descent.visits_prime
  have ht : 2<p := by have := hp.two_le; omega
  rw [visits_prime hp,atom_step]
  simp only [if_pos (show p.Prime ∧ 2 < p ∧ p ≠ 5 from ⟨hp,ht,p5⟩)]
  congr 1
  unfold visits
  congr 1
  apply List.map_congr_left
  intro q hq
  simp [small_child hp ht hq]

theorem visits_pow :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {b : ℕ} (hb : b ≠ 0) (k r : ℕ),
    visits (b^k) r = k * visits b r := by
  intro atom visits b hb k r
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  have visits_one : ∀ (r : ℕ),
    visits 1 r = 0 := @Q5Descent.visits_one
  induction k with
  | zero => simp [visits_one]
  | succ k ih => rw [pow_succ,visits_mul (pow_ne_zero _ hb) hb,ih,Nat.succ_mul]

theorem visits_prod :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ p∈S, f p ≠ 0) (r : ℕ),
    visits (∏ p∈S, f p) r = ∑ p∈S, visits (f p) r := by
  intro atom visits S f pos r
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  have visits_one : ∀ (r : ℕ),
    visits 1 r = 0 := @Q5Descent.visits_one
  classical
  induction S using Finset.induction_on with
  | empty => simp [visits_one]
  | @insert p S h ih =>
    have ppos := pos p (mem_insert_self ..)
    have spos (q : ℕ) (hq : q∈S) := pos q (mem_insert_of_mem hq)
    rw [prod_insert h,sum_insert h,visits_mul ppos (prod_ne_zero_iff.mpr spos),ih spos]

theorem balance_at_iff :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {a e : ℕ} {S : Finset ℕ} (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠5) (r : ℕ),
    (visits ((1+2^a)*(1+5^e)*(∏p∈S,(1+p))) r =
      visits (2^(a+1)*5^e*(∏p∈S,p)) r) ↔
    visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0) := by
  intro atom visits a e S pr r
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  have visits_two : ∀ (r : ℕ),
    visits 2 r = (if 2 = r then 1 else 0) := @Q5Descent.visits_two
  have visits_five : ∀ (r : ℕ),
    visits 5 r = (if 5 = r then 1 else 0) := @Q5Descent.visits_five
  have visits_ordinary : ∀ {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5) (r : ℕ),
    visits p r = (if p=r then 1 else 0) + visits (p+1) r := @Q5Descent.visits_ordinary
  have visits_pow : ∀ {b : ℕ} (hb : b ≠ 0) (k r : ℕ),
    visits (b^k) r = k * visits b r := @Q5Descent.visits_pow
  have visits_prod : ∀ (S : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ p∈S, f p ≠ 0) (r : ℕ),
    visits (∏ p∈S, f p) r = ∑ p∈S, visits (f p) r := @Q5Descent.visits_prod
  classical
  have sp : (∏ p∈S, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (pr p hp).1.ne_zero
  have ss : (∏ p∈S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => by omega
  rw [visits_mul (by positivity) ss,visits_mul (by positivity) (by positivity),
    visits_mul (by positivity) sp,visits_mul (by positivity) (by positivity),
    visits_pow (by decide : (2:ℕ)≠0), visits_pow (by decide : (5:ℕ)≠0),
    visits_two,visits_five,
    visits_prod S (fun p=>1+p) (fun _ _=>by omega),
    visits_prod S (fun p=>p) (fun p hp=>(pr p hp).1.ne_zero)]
  have decomposition : (∑p∈S,visits p r) = (if r∈S then 1 else 0)+(∑p∈S,visits (1+p) r) := by
    calc
      _ = ∑p∈S, ((if p=r then 1 else 0) + visits (1+p) r) := by
        apply sum_congr rfl
        intro p hp
        simpa only [Nat.add_comm 1] using visits_ordinary (pr p hp).1 (pr p hp).2.1 (pr p hp).2.2 r
      _ = _ := by rw [sum_add_distrib]; simp
  have term (x k : ℕ) : k*(if x=r then 1 else 0) = if r=x then k else 0 := by
    by_cases eq : r=x
    · subst x; simp
    · simp [eq,Ne.symm eq]
  rw [decomposition,term,term]
  omega

/-- Each support prime occurs exactly once in the two descents together. -/
theorem balance_visits :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {a e : ℕ} {S : Finset ℕ} (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠5) (bal : (1+2^a)*(1+5^e)*(∏p∈S,(1+p)) = 2^(a+1)*5^e*(∏p∈S,p)) (r : ℕ),
    visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0) := by
  intro atom visits a e S pr bal r
  have balance_at_iff : ∀ {a e : ℕ} {S : Finset ℕ} (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠5) (r : ℕ),
    (visits ((1+2^a)*(1+5^e)*(∏p∈S,(1+p))) r =
      visits (2^(a+1)*5^e*(∏p∈S,p)) r) ↔
    visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0) := @Q5Descent.balance_at_iff
  exact (balance_at_iff pr r).mp (congrArg (fun n => visits n r) bal)

end Q5Descent

namespace Q5Descent
open Finset
open Finset

private theorem list_zero (L : List ℕ) (f : ℕ → ℕ) (h : ∀ x∈L, f x=0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp [h p (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- A smaller starting value cannot reach a larger value. -/
theorem atom_below :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  ∀ p r : ℕ, p<r → atom p r = 0 := by
  intro atom
  have atom_step : ∀ p r : ℕ, atom p r = (if p = r then 1 else 0) + if p.Prime ∧ 2 < p ∧ p ≠ 5 then ((p+1).primeFactorsList.map (fun q => if h : q < p then atom q r else 0)).sum else 0 := @Q5Descent.atom_step
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro r pr
    rw [atom_step]
    simp only [if_neg (Nat.ne_of_lt pr),zero_add]
    split_ifs
    · apply list_zero
      intro q hq
      split_ifs with qp
      · exact ih q qp r (qp.trans pr)
      · rfl
    · rfl

theorem atom_diagonal :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  ∀ (p : ℕ),
    atom p p = 1 := by
  intro atom p
  have atom_step : ∀ p r : ℕ, atom p r = (if p = r then 1 else 0) + if p.Prime ∧ 2 < p ∧ p ≠ 5 then ((p+1).primeFactorsList.map (fun q => if h : q < p then atom q r else 0)).sum else 0 := @Q5Descent.atom_step
  have atom_below : ∀ p r : ℕ, p<r → atom p r = 0 := @Q5Descent.atom_below
  rw [atom_step]
  simp only [ite_true,eq_self]
  suffices h : (if p.Prime ∧ 2 < p ∧ p≠5 then
      ((p+1).primeFactorsList.map (fun q => if _h : q<p then atom q p else 0)).sum
      else 0) = 0 by simp only [h,Nat.add_zero]
  split_ifs
  · apply list_zero
    intro q hq
    split_ifs with qp
    · exact atom_below q p qp
    · rfl
  · rfl

private theorem visits_on :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ (n r : ℕ) {P : Finset ℕ} (cover : n.primeFactorsList.toFinset ⊆ P),
    visits n r = ∑ p∈P,n.primeFactorsList.count p * atom p r := by
  intro atom visits n r P cover
  classical
  unfold visits
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  exact sum_subset cover (fun p _ off => by
    have h : p ∉ n.primeFactorsList := by simpa using off
    simp [List.count_eq_zero.mpr h])

/-- The visit counts determine every ordinary prime factor by descending
from the largest multiplicity on which two factorizations differ. -/
theorem visits_injective :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {x y : ℕ} (hx : x≠0) (hy : y≠0) (same : ∀ r, visits x r = visits y r),
    x=y := by
  intro atom visits x y hx hy same
  have atom_below : ∀ p r : ℕ, p<r → atom p r = 0 := @Q5Descent.atom_below
  have atom_diagonal : ∀ (p : ℕ),
    atom p p = 1 := @Q5Descent.atom_diagonal
  have visits_on : ∀ (n r : ℕ) {P : Finset ℕ} (cover : n.primeFactorsList.toFinset ⊆ P),
    visits n r = ∑ p∈P,n.primeFactorsList.count p * atom p r := @Q5Descent.visits_on
  classical
  let P := x.primeFactorsList.toFinset ∪ y.primeFactorsList.toFinset
  have L : x.primeFactorsList.toFinset ⊆ P := subset_union_left
  have R : y.primeFactorsList.toFinset ⊆ P := subset_union_right
  have counts : ∀ r, x.primeFactorsList.count r = y.primeFactorsList.count r := by
    by_contra! fail
    let D := P.filter (fun r => x.primeFactorsList.count r ≠ y.primeFactorsList.count r)
    have non : D.Nonempty := by
      obtain ⟨r,hr⟩ := fail
      refine ⟨r,mem_filter.mpr ⟨?_,hr⟩⟩
      by_contra off
      have xl : r∉x.primeFactorsList := fun h => off (L (List.mem_toFinset.mpr h))
      have yl : r∉y.primeFactorsList := fun h => off (R (List.mem_toFinset.mpr h))
      simp [List.count_eq_zero.mpr xl,List.count_eq_zero.mpr yl] at hr
    let r := D.max' non
    have hrD : r∈D := max'_mem D non
    obtain ⟨hrP,diff⟩ := mem_filter.mp hrD
    have tails : (∑ p∈P.erase r, x.primeFactorsList.count p * atom p r)
        = ∑ p∈P.erase r, y.primeFactorsList.count p * atom p r := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨ne,inP⟩ := mem_erase.mp hp
      by_cases lt : p<r
      · simp [atom_below _ _ lt]
      · have equal : x.primeFactorsList.count p = y.primeFactorsList.count p := by
          by_contra off
          have pd : p∈D := mem_filter.mpr ⟨inP,off⟩
          have le : p≤r := le_max' D p pd
          omega
        rw [equal]
    have eq := same r
    rw [visits_on x r L,visits_on y r R,
      ← sum_erase_add P (fun p => x.primeFactorsList.count p * atom p r) hrP,
      ← sum_erase_add P (fun p => y.primeFactorsList.count p * atom p r) hrP,
      tails,atom_diagonal,mul_one,mul_one] at eq
    exact diff (Nat.add_left_cancel eq)
  have eq := (List.perm_iff_count.mpr counts).prod_eq
  simpa [Nat.prod_primeFactorsList hx,Nat.prod_primeFactorsList hy] using eq

end Q5Descent

namespace Q5Descent
open Finset
open Finset

theorem terminal_mul :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ {m n : ℕ} (hm : m≠0) (hn : n≠0),
    terminal (m*n) = terminal m*terminal n := by
  intro atom visits terminal m n hm hn
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  unfold terminal
  rw [visits_mul hm hn,visits_mul hm hn,pow_add,pow_add]
  ring

theorem terminal_one :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  terminal 1 = 1 := by
  intro atom visits terminal
  have visits_one : ∀ (r : ℕ),
    visits 1 r = 0 := @Q5Descent.visits_one
  simp [terminal,visits_one]

theorem terminal_two :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  terminal 2 = 2 := by
  intro atom visits terminal
  have visits_two : ∀ (r : ℕ),
    visits 2 r = (if 2 = r then 1 else 0) := @Q5Descent.visits_two
  norm_num [terminal,visits_two]

theorem terminal_five :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  terminal 5 = 5 := by
  intro atom visits terminal
  have visits_five : ∀ (r : ℕ),
    visits 5 r = (if 5 = r then 1 else 0) := @Q5Descent.visits_five
  norm_num [terminal,visits_five]

theorem terminal_ordinary :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5),
    terminal p = terminal (p+1) := by
  intro atom visits terminal p hp p2 p5
  have visits_ordinary : ∀ {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5) (r : ℕ),
    visits p r = (if p=r then 1 else 0) + visits (p+1) r := @Q5Descent.visits_ordinary
  simp [terminal,visits_ordinary hp p2 p5,p2,p5]

private theorem list_adequate :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ (L : List ℕ) (ok : ∀ q∈L, 0<q ∧ q≤terminal q),
    L.prod ≤ terminal L.prod := by
  intro atom visits terminal L ok
  have terminal_mul : ∀ {m n : ℕ} (hm : m≠0) (hn : n≠0),
    terminal (m*n) = terminal m*terminal n := @Q5Descent.terminal_mul
  have terminal_one : terminal 1 = 1 := @Q5Descent.terminal_one
  induction L with
  | nil => simp [terminal_one]
  | cons p L ih =>
    have atp := ok p (by simp)
    have rest (q : ℕ) (h : q∈L) := ok q (by simp [h])
    have pos : L.prod ≠ 0 := List.prod_ne_zero (by
      intro h
      exact (lt_irrefl 0) (rest 0 h).1)
    rw [List.prod_cons,terminal_mul atp.1.ne' pos]
    exact Nat.mul_le_mul atp.2 (ih rest)

theorem le_terminal :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ (n : ℕ),
    n ≤ terminal n := by
  intro atom visits terminal n
  have terminal_two : terminal 2 = 2 := @Q5Descent.terminal_two
  have terminal_five : terminal 5 = 5 := @Q5Descent.terminal_five
  have terminal_ordinary : ∀ {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5),
    terminal p = terminal (p+1) := @Q5Descent.terminal_ordinary
  have list_adequate : ∀ (L : List ℕ) (ok : ∀ q∈L, 0<q ∧ q≤terminal q),
    L.prod ≤ terminal L.prod := @Q5Descent.list_adequate
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases nz : n=0
    · simp [nz]
    by_cases pr : n.Prime
    · by_cases p2 : n=2
      · simp [p2,terminal_two]
      by_cases p5 : n=5
      · simp [p5,terminal_five]
      have ht : 2<n := by have := pr.two_le; omega
      have hh := list_adequate (n+1).primeFactorsList fun q hq =>
        ⟨Nat.pos_of_mem_primeFactorsList hq, ih q (small_child pr ht hq)⟩
      rw [Nat.prod_primeFactorsList (by omega)] at hh
      rw [terminal_ordinary pr p2 p5]
      omega
    · have hh := list_adequate n.primeFactorsList fun q hq => by
        have qp := Nat.prime_of_mem_primeFactorsList hq
        have le := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (Nat.dvd_of_mem_primeFactorsList hq)
        exact ⟨qp.pos, ih q (lt_of_le_of_ne le (fun h => pr (h ▸ qp)))⟩
      simpa [Nat.prod_primeFactorsList nz] using hh

end Q5Descent

namespace Q5Descent
open Finset
open Finset

/-- Every visit starting at n is at most n. -/
theorem visits_above :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {n r : ℕ} (nz : n≠0) (lt : n<r),
    visits n r=0 := by
  intro atom visits n r nz lt
  have atom_below : ∀ p r : ℕ, p<r → atom p r = 0 := @Q5Descent.atom_below
  have eq : n.primeFactorsList.map (fun p => atom p r) = n.primeFactorsList.map (fun _ => 0) := by
    apply List.map_congr_left
    intro p hp
    exact atom_below p r ((Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (Nat.dvd_of_mem_primeFactorsList hp)).trans_lt lt)
  simp [visits,eq]

theorem support_prime :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let bound := fun (a e : ℕ) =>
    max (1+2^a) (1+5^e)
  let support := fun (a e : ℕ) =>
    (Icc 3 (bound a e)).filter (fun p => p.Prime ∧ p≠5 ∧ 0<visits (1+2^a) p+visits (1+5^e) p)
  ∀ {a e p : ℕ} (hp : p∈support a e),
    p.Prime ∧ p≠2 ∧ p≠5 := by
  intro atom visits bound support a e p hp
  obtain ⟨rng,pr,p5,_⟩ := mem_filter.mp hp
  exact ⟨pr,by have := (mem_Icc.mp rng).1; omega,p5⟩

theorem support_range :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let bound := fun (a e : ℕ) =>
    max (1+2^a) (1+5^e)
  let support := fun (a e : ℕ) =>
    (Icc 3 (bound a e)).filter (fun p => p.Prime ∧ p≠5 ∧ 0<visits (1+2^a) p+visits (1+5^e) p)
  ∀ {a e p : ℕ} (hp : p∈support a e),
    3≤p ∧ p≤bound a e := by
  intro atom visits bound support a e p hp
  exact mem_Icc.mp (mem_filter.mp hp).1

theorem support_eq :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let bound := fun (a e : ℕ) =>
    max (1+2^a) (1+5^e)
  let support := fun (a e : ℕ) =>
    (Icc 3 (bound a e)).filter (fun p => p.Prime ∧ p≠5 ∧ 0<visits (1+2^a) p+visits (1+5^e) p)
  ∀ {a e : ℕ} {S : Finset ℕ} (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠5) (bal : (1+2^a)*(1+5^e)*(∏p∈S,(1+p)) = 2^(a+1)*5^e*(∏p∈S,p)),
    S=support a e := by
  intro atom visits bound support a e S pr bal
  have balance_visits : ∀ {a e : ℕ} {S : Finset ℕ} (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠5) (bal : (1+2^a)*(1+5^e)*(∏p∈S,(1+p)) = 2^(a+1)*5^e*(∏p∈S,p)) (r : ℕ),
    visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0) := @Q5Descent.balance_visits
  have visits_above : ∀ {n r : ℕ} (nz : n≠0) (lt : n<r),
    visits n r=0 := @Q5Descent.visits_above
  classical
  ext p
  have eq := balance_visits pr bal p
  constructor
  · intro hp
    obtain ⟨pp,p2,p5⟩ := pr p hp
    simp only [if_neg p2,if_neg p5,if_pos hp,zero_add] at eq
    have lim : p ≤ bound a e := by
      by_contra! bad
      have la : 1+2^a<p := (le_max_left _ _).trans_lt bad
      have le : 1+5^e<p := (le_max_right _ _).trans_lt bad
      rw [visits_above (by positivity) la,visits_above (by positivity) le] at eq
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := pp.two_le; omega,lim⟩,pp,p5,by omega⟩
  · intro hp
    obtain ⟨rng,_,p5,pos⟩ := mem_filter.mp hp
    have p2 : p≠2 := by have := (mem_Icc.mp rng).1; omega
    by_contra off
    simp only [if_neg p2,if_neg p5,if_neg off,zero_add] at eq
    omega

theorem certificate_of_model :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let bound := fun (a e : ℕ) =>
    max (1+2^a) (1+5^e)
  let support := fun (a e : ℕ) =>
    (Icc 3 (bound a e)).filter (fun p => p.Prime ∧ p≠5 ∧ 0<visits (1+2^a) p+visits (1+5^e) p)
  let certificate := fun (e a : ℕ) =>
    let S := support a e
    5≤a ∧ a%4=2 ∧ a.factorization 2=1 ∧ 5∣1+2^a ∧
    4≤S.card ∧ 3∈S ∧ (∀p∈S,p%3≠2) ∧
    (S.filter (fun p => p≠3 ∧ Even ((1+p).factorization 2))).card+1≤e ∧
    ∀ r ∈ range (bound a e+1), visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0)
  let model := fun (e a : ℕ) =>
    5 ≤ a ∧ a % 4 = 2 ∧ a.factorization 2 = 1 ∧
    5 ∣ 1 + 2 ^ a ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 5 ^ e)) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧
      S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 5 ^ e)) ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧
      3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
      (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 5 ^ e → r ∈ S) ∧
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)
  ∀ {a e : ℕ} (h : model e a),
    certificate e a := by
  intro atom visits bound support certificate model a e h
  have balance_visits : ∀ {a e : ℕ} {S : Finset ℕ} (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠5) (bal : (1+2^a)*(1+5^e)*(∏p∈S,(1+p)) = 2^(a+1)*5^e*(∏p∈S,p)) (r : ℕ),
    visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0) := @Q5Descent.balance_visits
  have support_eq : ∀ {a e : ℕ} {S : Finset ℕ} (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠5) (bal : (1+2^a)*(1+5^e)*(∏p∈S,(1+p)) = 2^(a+1)*5^e*(∏p∈S,p)),
    S=support a e := @Q5Descent.support_eq
  obtain ⟨a5,am,val,fd,_,_,S,card,_,pr,three,mods,cap,_,_,bal⟩ := h
  have eq := support_eq pr bal
  subst S
  exact ⟨a5,am,val,fd,card,three,mods,cap,fun r _ => balance_visits pr bal r⟩

theorem certificate_counts :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let bound := fun (a e : ℕ) =>
    max (1+2^a) (1+5^e)
  let support := fun (a e : ℕ) =>
    (Icc 3 (bound a e)).filter (fun p => p.Prime ∧ p≠5 ∧ 0<visits (1+2^a) p+visits (1+5^e) p)
  let certificate := fun (e a : ℕ) =>
    let S := support a e
    5≤a ∧ a%4=2 ∧ a.factorization 2=1 ∧ 5∣1+2^a ∧
    4≤S.card ∧ 3∈S ∧ (∀p∈S,p%3≠2) ∧
    (S.filter (fun p => p≠3 ∧ Even ((1+p).factorization 2))).card+1≤e ∧
    ∀ r ∈ range (bound a e+1), visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0)
  ∀ {a e : ℕ} (h : certificate e a) (r : ℕ),
    visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈support a e then 1 else 0) := by
  intro atom visits bound support certificate a e h r
  have visits_above : ∀ {n r : ℕ} (nz : n≠0) (lt : n<r),
    visits n r=0 := @Q5Descent.visits_above
  have support_range : ∀ {a e p : ℕ} (hp : p∈support a e),
    3≤p ∧ p≤bound a e := @Q5Descent.support_range
  obtain ⟨a5,_,_,_,_,_,_,_,point⟩ := h
  by_cases le : r≤bound a e
  · exact point r (mem_range.mpr (by omega))
  · have lA : 1+2^a<r := (le_max_left _ _).trans_lt (lt_of_not_ge le)
    have lB : 1+5^e<r := (le_max_right _ _).trans_lt (lt_of_not_ge le)
    have off : r∉support a e := fun hp => le (support_range hp).2
    have size : 32≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) a5
    simp [visits_above (by positivity) lA,visits_above (by positivity) lB,
      show r≠2 by omega,show r≠5 by omega,off]

private theorem visits_ge_dvd :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {n p : ℕ} (nz : n≠0) (hp : p.Prime) (pd : p∣n),
    1≤visits n p := by
  intro atom visits n p nz hp pd
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  have visits_prime : ∀ {p : ℕ} (hp : p.Prime) (r : ℕ),
    visits p r = atom p r := @Q5Descent.visits_prime
  have atom_diagonal : ∀ (p : ℕ),
    atom p p = 1 := @Q5Descent.atom_diagonal
  obtain ⟨z,eq⟩ := pd
  have nz' : p*z≠0 := eq ▸ nz
  rw [eq,visits_mul hp.ne_zero (right_ne_zero_of_mul nz'),visits_prime hp,atom_diagonal]
  omega

theorem model_of_certificate :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let bound := fun (a e : ℕ) =>
    max (1+2^a) (1+5^e)
  let support := fun (a e : ℕ) =>
    (Icc 3 (bound a e)).filter (fun p => p.Prime ∧ p≠5 ∧ 0<visits (1+2^a) p+visits (1+5^e) p)
  let certificate := fun (e a : ℕ) =>
    let S := support a e
    5≤a ∧ a%4=2 ∧ a.factorization 2=1 ∧ 5∣1+2^a ∧
    4≤S.card ∧ 3∈S ∧ (∀p∈S,p%3≠2) ∧
    (S.filter (fun p => p≠3 ∧ Even ((1+p).factorization 2))).card+1≤e ∧
    ∀ r ∈ range (bound a e+1), visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0)
  let model := fun (e a : ℕ) =>
    5 ≤ a ∧ a % 4 = 2 ∧ a.factorization 2 = 1 ∧
    5 ∣ 1 + 2 ^ a ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 5 ^ e)) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧
      S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 5 ^ e)) ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧
      3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
      (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 5 ^ e → r ∈ S) ∧
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)
  ∀ {a e : ℕ} (hc : certificate e a),
    model e a := by
  intro atom visits bound support certificate model a e hc
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  have visits_prime : ∀ {p : ℕ} (hp : p.Prime) (r : ℕ),
    visits p r = atom p r := @Q5Descent.visits_prime
  have visits_pow : ∀ {b : ℕ} (hb : b ≠ 0) (k r : ℕ),
    visits (b^k) r = k * visits b r := @Q5Descent.visits_pow
  have balance_at_iff : ∀ {a e : ℕ} {S : Finset ℕ} (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠5) (r : ℕ),
    (visits ((1+2^a)*(1+5^e)*(∏p∈S,(1+p))) r =
      visits (2^(a+1)*5^e*(∏p∈S,p)) r) ↔
    visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0) := @Q5Descent.balance_at_iff
  have atom_diagonal : ∀ (p : ℕ),
    atom p p = 1 := @Q5Descent.atom_diagonal
  have visits_injective : ∀ {x y : ℕ} (hx : x≠0) (hy : y≠0) (same : ∀ r, visits x r = visits y r),
    x=y := @Q5Descent.visits_injective
  have support_prime : ∀ {a e p : ℕ} (hp : p∈support a e),
    p.Prime ∧ p≠2 ∧ p≠5 := @Q5Descent.support_prime
  have support_range : ∀ {a e p : ℕ} (hp : p∈support a e),
    3≤p ∧ p≤bound a e := @Q5Descent.support_range
  have certificate_counts : ∀ {a e : ℕ} (h : certificate e a) (r : ℕ),
    visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈support a e then 1 else 0) := @Q5Descent.certificate_counts
  have visits_ge_dvd : ∀ {n p : ℕ} (nz : n≠0) (hp : p.Prime) (pd : p∣n),
    1≤visits n p := @Q5Descent.visits_ge_dvd
  have pt := certificate_counts hc
  obtain ⟨a5,am,val,fd,card,three,mods,cap,_⟩ := hc
  let S := support a e
  have pr (p : ℕ) (hp : p∈S) := support_prime hp
  have nzA : 1+2^a≠0 := by positivity
  have nzB : 1+5^e≠0 := by positivity
  have hits (r : ℕ) (r2 : r≠2) (r5 : r≠5) :
      visits (1+2^a) r+visits (1+5^e) r = (if r∈S then 1 else 0) := by
    simpa only [if_neg r2,if_neg r5,zero_add,S] using pt r
  have lim (r : ℕ) (r2 : r≠2) (r5 : r≠5) :
      visits (1+2^a) r + visits (1+5^e) r ≤ 1 := by
    rw [hits r r2 r5]; split <;> omega
  have sq (r : ℕ) (rp : r.Prime) (r2 : r≠2) (r5 : r≠5) : ¬r^2∣1+2^a := by
    rintro ⟨z,eq⟩
    have nz' : r^2*z≠0 := eq ▸ nzA
    have two := lim r r2 r5
    rw [eq,visits_mul (pow_ne_zero _ rp.ne_zero) (right_ne_zero_of_mul nz'),
      visits_pow rp.ne_zero,visits_prime rp,atom_diagonal] at two
    omega
  have sep (r : ℕ) (rp : r.Prime) (r2 : r≠2) (r5 : r≠5) :
      ¬(r∣1+2^a ∧ r∣1+5^e) := by
    rintro ⟨dA,dB⟩
    have := visits_ge_dvd nzA rp dA
    have := visits_ge_dvd nzB rp dB
    have := lim r r2 r5
    omega
  have into (r : ℕ) (rp : r.Prime) (r2 : r≠2) (r5 : r≠5)
      (d : r∣1+2^a ∨ r∣1+5^e) : r∈S := by
    by_contra off
    have eq := hits r r2 r5
    rw [if_neg off] at eq
    rcases d with h | h
    · have := visits_ge_dvd nzA rp h; omega
    · have := visits_ge_dvd nzB rp h; omega
  have bal : (1+2^a)*(1+5^e)*(∏p∈S,(1+p))=2^(a+1)*5^e*(∏p∈S,p) := by
    have pos : (∏p∈S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (pr p hp).1.ne_zero
    apply visits_injective (by positivity) (mul_ne_zero (by positivity) pos)
    intro r
    exact (balance_at_iff pr r).mpr (pt r)
  refine ⟨a5,am,val,fd,sq,sep,S,card,?_,pr,three,mods,cap,
    (fun r h h2 h5 d => into r h h2 h5 (Or.inl d)),
    (fun r h h2 h5 d => into r h h2 h5 (Or.inr d)),bal⟩
  intro p hp
  obtain ⟨lo,hi⟩ := support_range hp
  have boundProd : bound a e ≤ (1+2^a)*(1+5^e) := by
    exact max_le (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.le_mul_of_pos_left _ (by positivity))
  exact mem_Icc.mpr ⟨lo,hi.trans boundProd⟩

end Q5Descent

/-! Terminal mass of the fixed seed and the dyadic interval for the other seed. -/

namespace Q5Small
open Q5Descent Finset

private theorem visit_divisor :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {n z : ℕ} (hn : n ≠ 0) (hz : z ∣ n) (r : ℕ),
    visits z r ≤ visits n r := by
  intro atom visits n z hn hz r
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  obtain ⟨m, hm⟩ := hz
  have hn' : z*m ≠ 0 := hm ▸ hn
  rw [hm,visits_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]
  omega

theorem positive_two :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ {m : ℕ} (hm : 2 ≤ m) (h5 : ¬ 5 ∣ m),
    1 ≤ visits m 2 := by
  intro atom visits m hm h5
  have visits_two : ∀ (r : ℕ),
    visits 2 r = (if 2 = r then 1 else 0) := @Q5Descent.visits_two
  have visits_ordinary : ∀ {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5) (r : ℕ),
    visits p r = (if p=r then 1 else 0) + visits (p+1) r := @Q5Descent.visits_ordinary
  have visit_divisor : ∀ {n z : ℕ} (hn : n ≠ 0) (hz : z ∣ n) (r : ℕ),
    visits z r ≤ visits n r := @Q5Small.visit_divisor
  let p := m.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have divides : p ∣ m := Nat.minFac_dvd m
  have p5 : p ≠ 5 := fun eq => h5 (eq ▸ divides)
  apply le_trans _ (visit_divisor (by omega : m ≠ 0) divides 2)
  by_cases p2 : p=2
  · simp [p2,visits_two]
  rw [visits_ordinary pp p2 p5,if_neg p2,zero_add]
  have even : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two p2; omega
  simpa [visits_two] using visit_divisor (by omega : p+1≠0) even 2

theorem six_cost :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ {m : ℕ} (hm : 2 ≤ m) (h5 : ¬5 ∣ m),
    4 ≤ visits (6*m) 2 ∧ 4*(6*m) ≤ 3*terminal (6*m) := by
  intro atom visits terminal m hm h5
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  have visits_two : ∀ (r : ℕ),
    visits 2 r = (if 2 = r then 1 else 0) := @Q5Descent.visits_two
  have visits_ordinary : ∀ {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5) (r : ℕ),
    visits p r = (if p=r then 1 else 0) + visits (p+1) r := @Q5Descent.visits_ordinary
  have visits_pow : ∀ {b : ℕ} (hb : b ≠ 0) (k r : ℕ),
    visits (b^k) r = k * visits b r := @Q5Descent.visits_pow
  have terminal_mul : ∀ {m n : ℕ} (hm : m≠0) (hn : n≠0),
    terminal (m*n) = terminal m*terminal n := @Q5Descent.terminal_mul
  have le_terminal : ∀ (n : ℕ),
    n ≤ terminal n := @Q5Descent.le_terminal
  have positive_two : ∀ {m : ℕ} (hm : 2 ≤ m) (h5 : ¬ 5 ∣ m),
    1 ≤ visits m 2 := @Q5Small.positive_two
  have three (r : ℕ) : visits 3 r = (if 3 = r then 1 else 0) + 2*(if 2 = r then 1 else 0) := by
    rw [visits_ordinary (by decide : Nat.Prime 3) (by decide) (by decide),
      show (3+1:ℕ)=2^2 by decide,visits_pow (by decide),visits_two]
  have six (r : ℕ) : visits 6 r = visits 2 r + visits 3 r := by
    rw [show (6:ℕ)=2*3 by decide,visits_mul (by decide) (by decide)]
  have cost2 : visits 6 2 = 3 := by norm_num [six,three,visits_two]
  have cost5 : visits 6 5 = 0 := by norm_num [six,three,visits_two]
  have sixMass : terminal 6 = 8 := by norm_num [terminal,cost2,cost5]
  constructor
  · rw [visits_mul (by decide) (by omega),cost2]
    have := positive_two hm h5
    omega
  · rw [terminal_mul (by decide) (by omega),sixMass]
    have := le_terminal m
    omega

theorem fixed_cost :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ {e : ℕ} (he : 3 ≤ e) (od : Odd e),
    4 ≤ visits (1+5^e) 2 ∧ 4*(1+5^e) ≤ 3*terminal (1+5^e) := by
  intro atom visits terminal e he od
  have six_cost : ∀ {m : ℕ} (hm : 2 ≤ m) (h5 : ¬5 ∣ m),
    4 ≤ visits (6*m) 2 ∧ 4*(6*m) ≤ 3*terminal (6*m) := @Q5Small.six_cost
  have dv : 6 ∣ 1+5^e := by
    simpa [Nat.add_comm] using od.nat_add_dvd_pow_add_pow 5 1
  obtain ⟨m,hm⟩ := dv
  have big : 125 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0 < 5) he
  have no5 : ¬5∣m := by
    intro d
    have dx : 5∣1+5^e := hm ▸ (d.mul_left 6)
    have dp : 5∣5^e := dvd_pow_self _ (by omega)
    omega
  rw [hm]
  exact six_cost (by omega) no5

theorem dyadic_phase {a e B2 Q2 B5 Q5 : ℕ}
    (qlo : 4 ≤ Q2) (two : B2+Q2=a+1) (five : B5+Q5=e)
    (binary : 2^a+1 ≤ 2^B2*5^B5)
    (core : 4*(5^e+1) ≤ 3*2^Q2*5^Q5) :
    2^(Q2-1)<5^B5 ∧ 4*5^B5<3*2^Q2 ∧
    Q2=Nat.log 2 (5^B5)+1 ∧ 4≤B5 ∧ B5≠5 ∧ B5≠6 := by
  have ae : a=B2+(Q2-1) := by omega
  have lo : 2^(Q2-1)<5^B5 := by
    have left : 2^a<2^B2*5^B5 := by omega
    rw [ae,pow_add] at left
    exact Nat.lt_of_mul_lt_mul_left left
  have hi : 4*5^B5<3*2^Q2 := by
    rw [←five,pow_add] at core
    apply Nat.lt_of_mul_lt_mul_right (a := 5^Q5)
    calc
      (4*5^B5)*5^Q5 = 4*(5^B5*5^Q5) := by ring
      _ < 4*(5^B5*5^Q5+1) := by omega
      _ ≤ _ := core
  have succ : Q2-1+1=Q2 := by omega
  have logValue : Nat.log 2 (5^B5)=Q2-1 := Nat.log_eq_of_pow_le_of_lt_pow lo.le (by
    rw [succ]
    omega)
  have exactQ : Q2=Nat.log 2 (5^B5)+1 := by omega
  have check : ∀ k : Fin 7, 4 ≤ Nat.log 2 (5^k.val)+1 →
      4*5^k.val<3*2^(Nat.log 2 (5^k.val)+1) → k.val=4 := by decide +kernel
  have narrowed : B5=4 ∨ 7≤B5 := by
    by_cases small : B5<7
    · exact Or.inl (check ⟨B5,small⟩ (exactQ ▸ qlo) (exactQ ▸ hi))
    · omega
  exact ⟨lo,hi,exactQ,by omega,by omega,by omega⟩

end Q5Small

namespace Q5Descent
open Finset

theorem halves :
  let lower := fun (k : ℕ) =>
    2*(2^k)^2+1-2*2^k
  let upper := fun (k : ℕ) =>
    2*(2^k)^2+1+2*2^k
  ∀ {k : ℕ} (hk : 2≤k),
    lower k * upper k = 1+2^(4*k+2) ∧
    lower k < 2^(2*k+1) ∧ 2^(2*k+1) < 2*lower k ∧
    2^(2*k+1) < upper k ∧ 3*upper k < 4*2^(2*k+1) := by
  intro lower upper k hk
  let x := 2^k
  have hx : 4≤x := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
  have hxx := Nat.mul_le_mul_right x hx
  have low : 2*x ≤ 2*x^2+1 := by nlinarith
  have low_eq : lower k + 2*x = 2*x^2+1 := Nat.sub_add_cancel low
  have up : upper k = 2*x^2+1+2*x := rfl
  have mid : (2:ℕ)^(2*k+1) = 2*x^2 := by
    rw [pow_succ, mul_comm 2 k, pow_mul]
    dsimp [x]; ring
  have big : (2:ℕ)^(4*k+2) = 4*x^4 := by
    rw [pow_add, mul_comm 4 k, pow_mul]
    dsimp [x]; ring
  rw [mid,big,up]
  constructor
  · have step := congrArg (fun v : ℕ => v*(2*x^2+1+2*x)) low_eq
    nlinarith only [step, low_eq, congrArg (fun v : ℕ => v*(2*x)) low_eq]
  · refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

/-- Every divisor of the binary seed has terminal product less than three
halves of its starting value. The factor 3 in the other seed accounts for
the gain from 3 to 4 before this estimate is applied. -/
theorem divisor_gain :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ {a e : ℕ} (tw : visits (1+2^a) 2 + visits (1+5^e) 2 = a+1) (fv : visits (1+2^a) 5 + visits (1+5^e) 5 = e) (core : 4*(1+5^e) ≤ 3*terminal (1+5^e)) {z : ℕ} (dz : z∣1+2^a),
    2*terminal z < 3*z := by
  intro atom visits terminal a e tw fv core z dz
  have terminal_mul : ∀ {m n : ℕ} (hm : m≠0) (hn : n≠0),
    terminal (m*n) = terminal m*terminal n := @Q5Descent.terminal_mul
  have le_terminal : ∀ (n : ℕ),
    n ≤ terminal n := @Q5Descent.le_terminal
  let A := 1+2^a
  let B := 1+5^e
  have total : terminal A * terminal B = 2^(a+1)*5^e := by
    calc
      _ = 2^(visits A 2 + visits B 2)*5^(visits A 5 + visits B 5) := by
        unfold terminal
        rw [pow_add,pow_add]; ring
      _ = 2^(a+1)*5^e := by rw [tw,fv]
  have gain : 2*terminal A < 3*A := by
    have q := Nat.mul_le_mul_left (terminal A) core
    change terminal A * (4*B) ≤ terminal A * (3*terminal B) at q
    have small : 2*terminal A*B < 3*A*B := by
      have ub : 4 * (terminal A * B) ≤ 3*(terminal A*terminal B) := by nlinarith only [q]
      rw [total,pow_succ] at ub
      have gap : 2^a*5^e < A*B :=
        (Nat.mul_lt_mul_of_pos_right (show 2^a<A by dsimp [A]; omega)
          (by positivity : 0<5^e)).trans_le
          (Nat.mul_le_mul_left A (show 5^e≤B by dsimp [B]; omega))
      nlinarith only [ub,gap]
    exact Nat.lt_of_mul_lt_mul_right small
  obtain ⟨v,eq⟩ := dz
  have eqA : A=z*v := eq
  have pos : 0<A := by dsimp [A]; positivity
  have z0 : z≠0 := by intro h; simp [h] at eqA; omega
  have v0 : v≠0 := by intro h; simp [h] at eqA; omega
  rw [eqA,terminal_mul z0 v0] at gain
  have m := Nat.mul_le_mul_left (2*terminal z) (le_terminal v)
  apply Nat.lt_of_mul_lt_mul_right (a:=v)
  nlinarith only [gain,m]

theorem half_costs :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  let lower := fun (k : ℕ) =>
    2*(2^k)^2+1-2*2^k
  let upper := fun (k : ℕ) =>
    2*(2^k)^2+1+2*2^k
  ∀ {a k : ℕ} (shape : a=4*k+2) (hk : 2≤k) (gain : ∀ z, z∣1+2^a → 2*terminal z < 3*z),
    0<visits (upper k) 5 ∧
    (visits (lower k) 5=0 → visits (lower k) 2=2*k+1) := by
  intro atom visits terminal lower upper a k shape hk gain
  have le_terminal : ∀ (n : ℕ),
    n ≤ terminal n := @Q5Descent.le_terminal
  have halves : ∀ {k : ℕ} (hk : 2≤k),
    lower k * upper k = 1+2^(4*k+2) ∧
    lower k < 2^(2*k+1) ∧ 2^(2*k+1) < 2*lower k ∧
    2^(2*k+1) < upper k ∧ 3*upper k < 4*2^(2*k+1) := @Q5Descent.halves
  obtain ⟨prod,ltL,hiL,ltU,hiU⟩ := halves hk
  have E : 1+2^a = lower k*upper k := by simpa only [shape] using prod.symm
  have gU := gain (upper k) (E ▸ dvd_mul_left _ _)
  have gL := gain (lower k) (E ▸ dvd_mul_right _ _)
  have posU := le_terminal (upper k)
  have posL := le_terminal (lower k)
  constructor
  · by_contra! h
    have off : visits (upper k) 5=0 := by omega
    simp only [terminal,off,pow_zero,mul_one] at gU posU
    have exp : 2*k+1<visits (upper k) 2 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (ltU.trans_le posU)
    have up := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) exp
    rw [pow_succ] at up
    omega
  · intro off
    simp only [terminal,off,pow_zero,mul_one] at gL posL
    apply le_antisymm
    · by_contra! bad
      have up := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
      rw [pow_succ] at up
      omega
    · by_contra! bad
      have up := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
      rw [pow_succ] at up
      omega

end Q5Descent

/-! The two Sophie Germain factors along an odd exponent extension. -/

namespace Q5Weight

private theorem quarter_turn {R : Type*} [CommRing R] (x y : R)
    (hs : y ^ 2 = 2*x) (hy : x+1=y) (k : ℕ) :
    x^(2*k+1)+1 = if k%4=0 ∨ k%4=3 then y*x^k else -(y*x^k) := by
  have hx : x^2 = -1 := by rw [← hy] at hs; linear_combination hs
  have h4 : x^4 = 1 := by rw [show x^4=(x^2)^2 by ring, hx]; norm_num
  have h3 : x^3 = -x := by rw [show x^3=x^2*x by ring, hx]; ring
  have red : x^k=x^(k%4) := by
    conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, h4, one_pow, mul_one]
  have eqn : x^(2*k+1) = x*(x^k)^2 := by
    rw [show 2*k+1=k*2+1 by omega, pow_succ, pow_mul]; ring
  rw [eqn, red, ← hy]
  have rem := Nat.mod_lt k (by decide : 0<4)
  interval_cases h : k%4 <;> simp [hx, h3] <;> linear_combination hx

private theorem oriented {D Y l h l' h' k : ℕ}
    (sq : Y^2=2*D) (lo : l+Y=D+1) (hi : h=D+1+Y)
    (lo' : l'+Y*D^k=D^(2*k+1)+1) (hi' : h'=D^(2*k+1)+1+Y*D^k) :
    (l ∣ l' ∧ h ∣ h') ∨ (l ∣ h' ∧ h ∣ l') := by
  have castlo (m : ℕ) : (l' : ZMod m)+(Y : ZMod m)*(D : ZMod m)^k=
      (D : ZMod m)^(2*k+1)+1 := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod m)) lo'
  have casthi (m : ℕ) : (h' : ZMod m)=(D : ZMod m)^(2*k+1)+1+(Y : ZMod m)*(D : ZMod m)^k := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod m)) hi'
  have a := quarter_turn (D : ZMod l) (Y : ZMod l) (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod l)) sq) (by
    have rel : (l : ZMod l)+(Y : ZMod l)=(D : ZMod l)+1 := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod l)) lo
    simpa using rel.symm) k
  have b := quarter_turn (D : ZMod h) (-(Y : ZMod h)) (by
    rw [neg_sq]; simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod h)) sq) (by
    have rel : (h : ZMod h)=(D : ZMod h)+1+(Y : ZMod h) := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod h)) hi
    rw [ZMod.natCast_self] at rel
    linear_combination -rel) k
  by_cases st : k%4=0 ∨ k%4=3
  · simp only [if_pos st] at a b
    left
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      linear_combination castlo l + a
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      linear_combination casthi h + b
  · simp only [if_neg st] at a b
    right
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      linear_combination casthi l + a
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      linear_combination castlo h + b

private theorem width {D Y V l B : ℕ}
    (hY : 2≤Y) (hDY : 8*Y≤D) (hV : D≤V) (lo : l+Y=D+1)
    (hB : l*B+Y*V = D*V^2+1 ∨ l*B = D*V^2+1+Y*V) :
    V^2 < B ∧ 3*B < 4*V^2 := by
  have vv : 0 < V := by omega
  have v2 : 0 < V^2 := by positivity
  have low : D*V^2+1 ≤ l*B+Y*V := by rcases hB with hb|hb <;> omega
  have upp : l*B ≤ D*V^2+1+Y*V := by rcases hB with hb|hb <;> omega
  have ly := congrArg (fun z : ℕ => z*V^2) lo
  have yv := Nat.mul_le_mul_right V hY
  have slab : V+Y < Y*V := by omega
  have slab2 := Nat.mul_lt_mul_of_pos_right slab vv
  have lhs : l*V^2<l*B := by nlinarith only [ly, low, slab2]
  have four : 3*D+4*Y+4 ≤ 4*l := by omega
  have four2 := Nat.mul_le_mul_right (V^2) four
  have vgrow : V ≤ V^2 := by nlinarith only [Nat.mul_le_mul_right V (show 1≤V by omega)]
  have ygrow := Nat.mul_le_mul_left Y vgrow
  have rhs : l*(3*B)<l*(4*V^2) := by nlinarith only [upp, four2, ygrow, v2]
  exact ⟨lt_of_mul_lt_mul_left' lhs, lt_of_mul_lt_mul_left' rhs⟩

private theorem factor_pair {D Y l h : ℕ} (sq : Y^2=2*D) (lo : l+Y=D+1)
    (hi : h=D+1+Y) : l*h=D^2+1 := by
  rw [hi]
  have eqn := congrArg (fun z : ℕ => z*(D+1+Y)) lo
  nlinarith only [eqn, sq]

/-- Each odd extension has a factor of its exact quotient lying between a power
of two and four thirds of that power. -/
theorem block {d p : ℕ} (hdo : Odd d) (hd : 7≤d) (hpo : Odd p) (hp : 3≤p) :
    ∃ B C : ℕ, (4^d+1)*(B*C)=4^(d*p)+1 ∧
      2^(d*(p-1)) < B ∧ 3*B < 4*2^(d*(p-1)) := by
  obtain ⟨j, hj⟩ := hdo
  obtain ⟨k, hk⟩ := hpo
  let D : ℕ := 2^d
  let Y : ℕ := 2^(j+1)
  let V : ℕ := D^k
  have sq : Y^2=2*D := by
    change ((2:ℕ)^(j+1))^2=2*2^d
    rw [← pow_mul, show (j+1)*2=d+1 by omega, pow_succ, Nat.mul_comm]
  have ytwo : 2≤Y := by
    exact pow_le_pow_right' (a := 2) (by decide) (show 1≤j+1 by omega)
  have dy : 8*Y ≤ D := by
    change 2^3*2^(j+1)≤2^d
    rw [←pow_add]
    exact pow_le_pow_right' (by decide) (by omega)
  have dpos : 0<D := by dsimp [D]; positivity
  have vd : D≤V := le_self_pow (by omega) (by omega)
  have vpos : 0<V := by omega
  have vgrow : V≤V^2 := by nlinarith only [Nat.mul_le_mul_right V (show 1≤V by omega)]
  have rat : D^(2*k+1)=D*V^2 := by
    rw [show 2*k+1=k*2+1 by omega, pow_succ, pow_mul]; dsimp [V]; ring
  have ys : Y*V≤D^(2*k+1)+1 := by
    have uhl := Nat.mul_le_mul (show Y≤D by omega) vgrow
    omega
  let l := D+1-Y
  let h := D+1+Y
  let l' := D^(2*k+1)+1-Y*V
  let h' := D^(2*k+1)+1+Y*V
  have el : l+Y=D+1 := Nat.sub_add_cancel (by omega)
  have el' : l'+Y*V=D^(2*k+1)+1 := Nat.sub_add_cancel ys
  have sc : (Y*V)^2=2*D^(2*k+1) := by
    rw [rat, mul_pow, sq]; ring
  have seed (x : ℕ) : ((2:ℕ)^x)^2=4^x := by
    rw [← pow_mul, Nat.mul_comm x 2, pow_mul]; norm_num
  have base : l*h=4^d+1 := (factor_pair sq el rfl).trans (by rw [←seed d])
  have last : l'*h'=4^(d*p)+1 := by
    rw [factor_pair sc el' rfl, ← hk]
    change ((2^d)^p)^2+1=_
    rw [← pow_mul (2:ℕ) d p, seed]
  have scale : V^2=2^(d*(p-1)) := by
    change (((2:ℕ)^d)^k)^2=_
    rw [←pow_mul, ←pow_mul, show p-1=2*k by omega]
    congr 1 <;> ring
  rcases oriented sq el (show h=D+1+Y from rfl) el' (show h'=D^(2*k+1)+1+Y*D^k from rfl) with
    ⟨⟨B, eB⟩, ⟨C, eC⟩⟩ | ⟨⟨B, eB⟩, ⟨C, eC⟩⟩
  · refine ⟨B,C,?_,?_⟩
    · rw [← base, ← last, eB, eC]; ring
    · rw [← scale]
      apply width ytwo dy vd el (Or.inl ?_)
      rw [← eB, el', rat]
  · refine ⟨B,C,?_,?_⟩
    · rw [← base, ← last, eB, eC]; ring
    · rw [← scale]
      apply width ytwo dy vd el (Or.inr ?_)
      rw [← eB, ← rat]

end Q5Weight

namespace Q5Fermat

private theorem chain_product_floor (xs : List ℕ) (hp : ∀p∈xs, 3≤p) :
    3^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.length_cons,List.prod_cons,pow_succ,Nat.mul_comm (3^xs.length)]
    exact Nat.mul_le_mul (hp p (by simp)) (ih (fun q hq=>hp q (List.mem_cons_of_mem _ hq)))

private theorem odd_product (xs : List ℕ) (hp : ∀p∈xs, Odd p) : Odd xs.prod := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    rw [List.prod_cons]
    exact (hp p (List.mem_cons_self ..)).mul (ih (fun q hq=>hp q (List.mem_cons_of_mem _ hq)))

/-- Along a factor chain all suffix products from the third factor onwards
exceed the threshold seven. Good factors are collected with their multiplicity. -/
theorem chain_blocks
    (step : ∀ {d p : ℕ}, Odd d → 7≤d → Odd p → 3≤p →
      ∃ B C : ℕ, (4^d+1)*(B*C)=4^(d*p)+1 ∧ 2^(d*(p-1))<B ∧ 3*B<4*2^(d*(p-1)))
    (xs : List ℕ) (pr : ∀p∈xs, 3≤p ∧ Odd p) :
    ∃ L : List ℕ, ∃ Y : ℕ, 4^xs.prod+1=L.prod*Y ∧ xs.length≤L.length+2 ∧ 5∣Y ∧
      ∀B∈L, ∃t : ℕ, 2^t<B ∧ 3*B<4*2^t := by
  induction xs with
  | nil => exact ⟨[],5,by decide,by decide,by decide,by simp⟩
  | cons p xs ih =>
    have ptag := pr p (List.mem_cons_self ..)
    have tags : ∀q∈xs, 3≤q ∧ Odd q := fun q hq=>pr q (List.mem_cons_of_mem _ hq)
    by_cases low : xs.prod<7
    · have len : xs.length<2 := by
        by_contra! big
        have h := (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) big).trans
          (chain_product_floor _ (fun q hq=>(tags q hq).1))
        norm_num at h
        omega
      refine ⟨[],4^(p*xs.prod)+1,by simp,?_,?_,by simp⟩
      · simpa using len
      · have odd := ptag.2.mul (odd_product xs (fun q hq=>(tags q hq).2))
        simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 4 1
    · obtain ⟨B,C,eq,lo,hi⟩ := step (odd_product _ (fun q hq=>(tags q hq).2)) (by omega) ptag.2 ptag.1
      obtain ⟨L,Y,rep,n,five,ok⟩ := ih tags
      refine ⟨B::L,Y*C,?_,?_,dvd_mul_of_dvd_left five C,?_⟩
      · rw [List.prod_cons,Nat.mul_comm p xs.prod,←eq,rep,List.prod_cons]; ring
      · simp only [List.length_cons]; omega
      · intro Z hZ
        rcases List.mem_cons.mp hZ with rfl|hZ
        · exact ⟨_,lo,hi⟩
        · exact ok Z hZ

end Q5Fermat

namespace Q5Descent
open Finset

/-- Every near-dyadic block in the binary seed consumes a terminal five.
Its terminal product, and hence its exact binary logarithm, is localized. -/
theorem block_charge :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ {x t : ℕ} (lo : 2^t<x) (hi : 3*x<4*2^t) (gain : 2*terminal x<3*x),
    0<visits x 5 ∧ Nat.log 2 (terminal x)=t := by
  intro atom visits terminal x t lo hi gain
  have le_terminal : ∀ (n : ℕ),
    n ≤ terminal n := @Q5Descent.le_terminal
  have mid : 2^t<terminal x := lo.trans_le (le_terminal x)
  have endp : terminal x<2^(t+1) := by rw [pow_succ]; omega
  refine ⟨?_, Nat.log_eq_of_pow_le_of_lt_pow mid.le endp⟩
  by_contra! z
  have zero : visits x 5=0 := by omega
  simp only [terminal,zero,pow_zero,mul_one] at mid endp
  have up := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp mid
  have dn := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp endp
  omega

private theorem list_charge :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  ∀ (L : List ℕ) (h : ∀z∈L, z≠0 ∧ 0<visits z 5),
    L.length ≤ visits L.prod 5 := by
  intro atom visits L h
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  have visits_one : ∀ (r : ℕ),
    visits 1 r = 0 := @Q5Descent.visits_one
  induction L with
  | nil => simp [visits_one]
  | cons z L ih =>
    have charges := h z (by simp)
    have tl (p : ℕ) (hp : p∈L) := h p (List.mem_cons_of_mem _ hp)
    have nz : L.prod≠0 := List.prod_ne_zero (by intro mem; exact (tl 0 mem).1 rfl)
    rw [List.length_cons,List.prod_cons,visits_mul charges.1 nz]
    have rem := ih tl
    omega

/-- The rank bound spends only the fives assigned to the binary seed,
with the initial factor 5 reserved. -/
theorem binary_rank :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ {a : ℕ} (phase : a%4=2) (gain : ∀ z, z∣1+2^a → 2*terminal z<3*z),
    (a/2).primeFactorsList.length ≤ visits (1+2^a) 5+1 := by
  intro atom visits terminal a phase gain
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  have visits_five : ∀ (r : ℕ),
    visits 5 r = (if 5 = r then 1 else 0) := @Q5Descent.visits_five
  have block_charge : ∀ {x t : ℕ} (lo : 2^t<x) (hi : 3*x<4*2^t) (gain : 2*terminal x<3*x),
    0<visits x 5 ∧ Nat.log 2 (terminal x)=t := @Q5Descent.block_charge
  have list_charge : ∀ (L : List ℕ) (h : ∀z∈L, z≠0 ∧ 0<visits z 5),
    L.length ≤ visits L.prod 5 := @Q5Descent.list_charge
  let m := a/2
  have om : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have repr : a=2*m := by dsimp [m]; omega
  have prod := Nat.prod_primeFactorsList om.pos.ne'
  have tags (p : ℕ) (hp : p∈m.primeFactorsList) : 3≤p ∧ Odd p := by
    have prime := Nat.prime_of_mem_primeFactorsList hp
    have od := om.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨by have := prime.two_le; have := Nat.odd_iff.mp od; omega,od⟩
  obtain ⟨L,Y,rep,sz,five,good⟩ := Q5Fermat.chain_blocks Q5Weight.block m.primeFactorsList tags
  rw [prod] at rep
  have eq : 1+2^a=L.prod*Y := by
    simpa only [repr,pow_mul,show (2:ℕ)^2=4 by decide,add_comm 1] using rep
  have base : L.prod*Y≠0 := eq ▸ (by positivity : 1+2^a≠0)
  have paid := list_charge L (by
    intro z hz
    obtain ⟨t,lo,hi⟩ := good z hz
    have dv : z∣1+2^a := by
      rw [eq]
      exact dvd_mul_of_dvd_left (List.dvd_prod hz) _
    exact ⟨by omega,(block_charge lo hi (gain z dv)).1⟩)
  have reserve : 0<visits Y 5 := by
    obtain ⟨v,ev⟩ := five
    have pv : 5*v≠0 := ev ▸ right_ne_zero_of_mul base
    rw [ev,visits_mul (by decide) (right_ne_zero_of_mul pv),visits_five]
    simp
  rw [eq,visits_mul (left_ne_zero_of_mul base) (right_ne_zero_of_mul base)]
  change m.primeFactorsList.length ≤ _
  omega

end Q5Descent

/-! Primality along the whole descending chain of a lower factor with dyadic terminal mass. -/

namespace Q5Small
open Q5Descent Finset

private theorem gain_of_odd :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  ∀ {v : ℕ} (large : 1<v) (odd : ¬2∣v) (five : ¬5∣v),
    v < terminal v := by
  intro atom visits terminal v large odd five
  have terminal_mul : ∀ {m n : ℕ} (hm : m≠0) (hn : n≠0),
    terminal (m*n) = terminal m*terminal n := @Q5Descent.terminal_mul
  have terminal_ordinary : ∀ {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5),
    terminal p = terminal (p+1) := @Q5Descent.terminal_ordinary
  have le_terminal : ∀ (n : ℕ),
    n ≤ terminal n := @Q5Descent.le_terminal
  let p := v.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : v≠1)
  have divides : p∣v := Nat.minFac_dvd v
  have p2 : p≠2 := fun h => odd (h ▸ divides)
  have p5 : p≠5 := fun h => five (h ▸ divides)
  have gain : p<terminal p := by
    rw [terminal_ordinary prime p2 p5]
    exact (Nat.lt_succ_self p).trans_le (le_terminal (p+1))
  obtain ⟨w,hw⟩ := divides
  have pos : 0<w := by
    by_contra! z
    have : w=0 := by omega
    simp [this] at hw
    omega
  rw [hw,terminal_mul prime.ne_zero pos.ne']
  exact (Nat.mul_lt_mul_of_pos_right gain pos).trans_le (Nat.mul_le_mul_left _ (le_terminal w))

private theorem close_prime :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  let lower := fun (k : ℕ) =>
    2*(2^k)^2+1-2*2^k
  let upper := fun (k : ℕ) =>
    2*(2^k)^2+1+2*2^k
  ∀ {n s h x : ℕ} (big : 2≤n) (odd : ¬2∣n) (hs : terminal n=2^s) (tb : 2^s=h*x) (nb : n+h=h*x+1) (bound : h≤2*x) (xl : 2≤x),
    n.Prime := by
  intro atom visits terminal lower upper n s h x big odd hs tb nb bound xl
  have terminal_mul : ∀ {m n : ℕ} (hm : m≠0) (hn : n≠0),
    terminal (m*n) = terminal m*terminal n := @Q5Descent.terminal_mul
  have terminal_five : terminal 5 = 5 := @Q5Descent.terminal_five
  have gain_of_odd : ∀ {v : ℕ} (large : 1<v) (odd : ¬2∣v) (five : ¬5∣v),
    v < terminal v := @Q5Small.gain_of_odd
  have nf : ¬5∣n := by
    rintro ⟨w,ew⟩
    have w0 : w≠0 := by intro z; simp [z] at ew; omega
    have d : 5∣(2:ℕ)^s := by
      rw [←hs,ew,terminal_mul (by decide) w0,terminal_five]
      exact dvd_mul_right _ _
    exact (by decide : ¬5∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow d)
  by_contra np
  obtain ⟨u,v,hu,hv,uv⟩ := (Nat.not_prime_iff_exists_mul_eq big).mp np
  have u1 : 1<u := by
    by_contra! z
    interval_cases u <;> simp_all
  have v1 : 1<v := by
    by_contra! z
    interval_cases v <;> simp_all
  have du : u∣n := uv ▸ dvd_mul_right u v
  have dv : v∣n := uv ▸ dvd_mul_left v u
  have gu := gain_of_odd u1 (fun d => odd (d.trans du)) (fun d => nf (d.trans du))
  have gv := gain_of_odd v1 (fun d => odd (d.trans dv)) (fun d => nf (d.trans dv))
  have grow := Nat.mul_le_mul gu gv
  have vals : terminal n=terminal u*terminal v := by
    rw [←uv,terminal_mul (by omega) (by omega)]
  have small : u+v ≤ h := by nlinarith only [grow, vals, hs, tb, nb, uv]
  have square := Nat.mul_le_mul small small
  have amgm := four_mul_le_sq_add u v
  have upper := Nat.mul_le_mul_left h bound
  have lower := Nat.mul_le_mul_left h xl
  nlinarith only [square,amgm,upper,lower,nb,uv]

theorem lower_chain :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  let lower := fun (k : ℕ) =>
    2*(2^k)^2+1-2*2^k
  ∀ {k : ℕ} (hk : 2≤k) (off : visits (lower k) 5=0) (tm : visits (lower k) 2=2*k+1),
    ∀ t : ℕ, 1≤t → t≤k+1 → (2^t*(2^k-1)+1).Prime := by
  intro atom visits terminal lower k hk off tm
  have terminal_mul : ∀ {m n : ℕ} (hm : m≠0) (hn : n≠0),
    terminal (m*n) = terminal m*terminal n := @Q5Descent.terminal_mul
  have terminal_two : terminal 2 = 2 := @Q5Descent.terminal_two
  have terminal_ordinary : ∀ {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5),
    terminal p = terminal (p+1) := @Q5Descent.terminal_ordinary
  have close_prime : ∀ {n s h x : ℕ} (big : 2≤n) (odd : ¬2∣n) (hs : terminal n=2^s) (tb : 2^s=h*x) (nb : n+h=h*x+1) (bound : h≤2*x) (xl : 2≤x),
    n.Prime := @Q5Small.close_prime
  let x : ℕ := 2^k
  let q (t : ℕ) := 2^t*(x-1)+1
  have xl : 4≤x := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
  have coeff : x-1+1=x := by omega
  have edge (t : ℕ) : q (t+1)+1=2*q t := by simp only [q,pow_succ]; ring
  have identity (t : ℕ) : q t+2^t=2^t*x+1 := by
    have eq := congrArg (fun z : ℕ => 2^t*z) coeff
    dsimp only [q] at *
    nlinarith only [eq]
  have top : q (k+1)=lower k := by
    have n := identity (k+1)
    rw [pow_succ] at n
    change q (k+1)+x*2=x*2*x+1 at n
    change q (k+1)=2*x^2+1-2*x
    have low : 2*x≤2*x^2+1 := by nlinarith only [Nat.mul_le_mul_left x xl]
    have hx := Nat.sub_add_cancel low
    nlinarith only [n,hx]
  let P (t : ℕ) := terminal (q t)=2^(t+k)
  have topMass : P (k+1) := by
    dsimp [P]
    rw [top]
    simp only [terminal,off,tm,pow_zero,mul_one]
    congr 1
    omega
  have prime (t : ℕ) (tl : 1≤t) (tu : t≤k+1) (mass : P t) : (q t).Prime := by
    have pl : 2≤(2:ℕ)^t := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) tl
    have qu : 2≤q t := by
      dsimp [q]
      have z : 1≤x-1 := by omega
      nlinarith only [Nat.mul_le_mul pl z]
    have even : 2∣(2:ℕ)^t := dvd_pow_self _ (by omega)
    have odd : ¬2∣q t := by
      have de : 2∣2^t*(x-1) := dvd_mul_of_dvd_left even _
      dsimp [q]
      omega
    have up : 2^t≤2*x := by
      have z := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) tu
      simpa only [pow_succ,Nat.mul_comm 2 x,x] using z
    exact close_prime qu odd mass (by rw [pow_add]) (identity t) up (by omega)
  intro t tl tu
  apply prime t tl tu
  apply Nat.decreasingInduction' (P := P) (m := t) (n := k+1) _ tu topMass
  intro j ju jt next
  have pr := prime (j+1) (by omega) (by omega) next
  have large : 5<q (j+1) := by
    dsimp [q]
    have p2 : 2≤(2:ℕ)^(j+1) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤j+1)
    have x3 : 3≤x-1 := by omega
    nlinarith only [Nat.mul_le_mul p2 x3]
  have q0 : q j≠0 := by simp [q]
  change terminal (q (j+1))=2^(j+1+k) at next
  rw [terminal_ordinary pr (by omega) (by omega),edge,terminal_mul (by decide) q0,terminal_two] at next
  rw [show j+1+k=j+k+1 by omega,pow_succ] at next
  dsimp [P]
  omega

end Q5Small

namespace Q5Descent
open Finset

private theorem order_eleven {k : ℕ} (h : 2^k % 11=1) : 10∣k := by
  have cycle (v : ℕ) : (2^(10*v) : ℕ)%11=1 := by
    induction v with
    | zero => decide
    | succ v ih => rw [Nat.mul_succ,pow_add,Nat.mul_mod,ih]; norm_num
  have rem : (2^k : ℕ)%11=2^(k%10)%11 := by
    calc
      _ = (2^(10*(k/10))*2^(k%10))%11 := by rw [←pow_add]; congr 2; omega
      _ = _ := by rw [Nat.mul_mod,cycle]; simp
  have table : ∀ n : Fin 10, (2^n.val:ℕ)%11=1 → n.val=0 := by decide +kernel
  exact Nat.dvd_of_mod_eq_zero (table ⟨k%10,Nat.mod_lt _ (by decide)⟩ (rem ▸ h))

/-- A proper cyclotomic divisor of the second chain entry whenever five divides k. -/
private theorem cyclotomic_composite {y : ℕ} (hy : 2≤y) :
    ¬ (y^5*(y^5-1)+1).Prime := by
  let D := y*(y-1)+1
  let N := y^5*(y^5-1)+1
  have h1 : 1≤y := by omega
  have ylt : y<y^5 := by
    simpa using Nat.pow_lt_pow_right (show 1<y by omega) (show 1<5 by decide)
  have h5 : 1≤y^5 := by omega
  have posD : 1<D := by
    have h := Nat.mul_pos (by omega : 0<y) (by omega : 0<y-1)
    dsimp [D]; omega
  have ltN : D<N := by
    have h := (Nat.mul_lt_mul_of_pos_right ylt (by omega : 0<y-1)).trans_le
      (Nat.mul_le_mul_left (y^5) (show y-1≤y^5-1 by omega))
    dsimp [D,N]; omega
  have base : (y:ZMod D)^2-y+1=0 := by
    have hh : ((y*(y-1)+1 : ℕ):ZMod D)=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl D)
    push_cast [Nat.cast_sub h1] at hh
    linear_combination hh
  have divides : D∣N := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [N]
    push_cast [Nat.cast_sub h5]
    linear_combination ((y:ZMod D)^8+y^7-y^5-y^4-y^3+y+1)*base
  intro prime
  exact ((Nat.dvd_prime prime).mp divides).elim (by omega) (by change D≠N; omega)

/-- No complete prime chain from the lower half can survive k≥10. Ten
consecutive entries force 10 to divide k, making the second entry composite. -/
theorem no_large_chain {k : ℕ} (hk : 10≤k)
    (chain : ∀ t : ℕ, 1≤t → t≤k+1 → (2^t*(2^k-1)+1).Prime) : False := by
  let w := 2^k-1
  have huge : 1024≤2^k := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
  have div11 : w%11=0 := by
    by_contra off
    have table : ∀ z : Fin 11, z.val≠0 →
        ∃ t : Fin 11, 1≤t.val ∧ (2^t.val*z.val+1)%11=0 := by decide +kernel
    obtain ⟨t,t1,tz⟩ := table ⟨w%11,Nat.mod_lt _ (by decide)⟩ off
    have div : 11 ∣ 2^t.val*w+1 := by
      apply Nat.dvd_of_mod_eq_zero
      calc
        _ = ((2^t.val%11)*(w%11)+1)%11 := by
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = 0 := by simpa only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] using tz
    have prime := chain t.val t1 (by have := t.isLt; omega)
    have eq : (11:ℕ)=2^t.val*w+1 :=
      (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp div
    have low : w≤2^t.val*w := Nat.le_mul_of_pos_left _ (by positivity)
    dsimp [w] at low eq
    omega
  have po : 2^k%11=1 := by dsimp [w] at div11; omega
  obtain ⟨h,kh⟩ := order_eleven po
  let y := 2^(2*h)
  have he : 2≤y := by
    exact Nat.one_lt_pow (by omega : 2*h≠0) (by decide : 1<(2:ℕ))
  have eq : 2^k=y^5 := by dsimp [y]; rw [←pow_mul]; congr 1; omega
  have prime := chain k (by omega) (by omega)
  rw [eq] at prime
  exact cyclotomic_composite he prime

end Q5Descent

/-! Small quinary terminal costs of the two Aurifeuillean halves. -/
namespace Q5WeightFloor

private theorem in_band {t u j : ℕ} (small : j≤10) (pos : 0<j)
    (lo : 99*2^t < 100*(2^u*5^j)) (hi : 100*(2^u*5^j) < 151*2^t) :
    j=1 ∨ j=4 ∨ j=7 ∨ j=8 ∨ j=10 := by
  have fpos : 5≤5^j := Nat.pow_le_pow_right (by decide : 0<(5:ℕ)) (show 1≤j by omega)
  have ju : u≤t := by
    by_contra! bad
    have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad.le
    have grow := Nat.mul_le_mul pow fpos
    have tp : 0 < (2:ℕ)^t := by positivity
    nlinarith only [hi, grow, tp]
  let h := t-u
  have expn : u+h=t := by dsimp [h]; omega
  have lower : 99*2^h<100*5^j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^u)
    rw [←expn, pow_add] at lo
    nlinarith only [lo]
  have upper : 100*5^j<151*2^h := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^u)
    rw [←expn, pow_add] at hi
    nlinarith only [hi]
  have hsmall : h<25 := by
    by_contra! bad
    have huge := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
    have tiny := Nat.pow_le_pow_right (by decide : 0<(5:ℕ)) small
    norm_num at huge tiny
    omega
  have table : ∀ j : Fin 11, ∀ h : Fin 25, 0<j.val →
      99*2^h.val<100*5^j.val → 100*5^j.val<151*2^h.val →
      j.val=1 ∨ j.val=4 ∨ j.val=7 ∨ j.val=8 ∨ j.val=10 := by decide +kernel
  exact table ⟨j,by omega⟩ ⟨h,hsmall⟩ pos lower upper

/-- The only combined positive quinary cost below eleven is eight, with
precisely three possible ordered allocations. -/
theorem below_eleven {k L U l2 l5 u2 u5 b : ℕ} (hk : 10≤k)
    (lrep : L+2*2^k=2*(2^k)^2+1) (urep : U=2*(2^k)^2+1+2*2^k)
    (llo : L≤2^l2*5^l5) (lhi : 2*(2^l2*5^l5)<3*L)
    (ulo : U≤2^u2*5^u5) (uhi : 2*(2^u2*5^u5)<3*U)
    (lp : 0<l5) (up : 0<u5) (total : l5+u5=b) (small : b≤10)
    (phase : 4*5^b < 3*2^(Nat.log 2 (5^b)+1)) :
    b=8 ∧ ((l5=1 ∧ u5=7) ∨ (l5=4 ∧ u5=4) ∨ (l5=7 ∧ u5=1)) := by
  let x := 2^k
  have big : 1024≤x := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
  have sq := Nat.mul_le_mul_right x big
  have mid : (2:ℕ)^(2*k+1) = 2*x^2 := by
    rw [pow_succ, Nat.mul_comm 2 k, pow_mul]; dsimp [x]; ring
  change L+2*x=2*x^2+1 at lrep
  change U=2*x^2+1+2*x at urep
  have lU : L≤U := by omega
  have low : 99*2^(2*k+1)<100*L := by rw [mid]; nlinarith only [lrep,sq,big]
  have high : 150*U<151*2^(2*k+1) := by rw [mid]; nlinarith only [urep,sq,big]
  have row (s j : ℕ) (jp : 0<j) (js : j≤10) (gl : L≤2^s*5^j) (gu : 2*(2^s*5^j)<3*U) :
      j=1 ∨ j=4 ∨ j=7 ∨ j=8 ∨ j=10 :=
    in_band js jp (low.trans_le (Nat.mul_le_mul_left 100 gl)) (by omega)
  have lrow := row l2 l5 lp (by omega) llo (lhi.trans_le (Nat.mul_le_mul_left 3 lU))
  have urow := row u2 u5 up (by omega) (lU.trans ulo) uhi
  have pairs : ∀ L U : Fin 11, ∀ t : Fin 11,
      (L.val=1 ∨ L.val=4 ∨ L.val=7 ∨ L.val=8 ∨ L.val=10) →
      (U.val=1 ∨ U.val=4 ∨ U.val=7 ∨ U.val=8 ∨ U.val=10) → L.val+U.val=t.val →
      4*5^t.val<3*2^(Nat.log 2 (5^t.val)+1) →
      t.val=8 ∧ ((L.val=1 ∧ U.val=7) ∨ (L.val=4 ∧ U.val=4) ∨ (L.val=7 ∧ U.val=1)) :=
    by decide +kernel
  exact pairs ⟨l5,by omega⟩ ⟨u5,by omega⟩ ⟨b,by omega⟩ lrow urow total phase

end Q5WeightFloor

/-! A bounded number of prime factors makes a largest-prime cap sufficient. -/
namespace Q5Fermat

private theorem list_product_cap (L : List ℕ) (M : ℕ) (cap : ∀p∈L,p≤M) :
    L.prod ≤ M^L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.prod_cons,List.length_cons,pow_succ,Nat.mul_comm (M^L.length)]
    exact Nat.mul_le_mul (cap p (List.mem_cons_self ..)) (ih (fun q hq=>cap q (List.mem_cons_of_mem _ hq)))

theorem exponent_of_prime_cap {a P b : ℕ} (phase : a%4=2)
    (length : (a/2).primeFactorsList.length ≤ b) (cap : ∀ p, p.Prime → p∣a/2 → p≤P) :
    a ≤ 2*(max 1 P)^b := by
  have nz : a/2≠0 := by omega
  have bound := list_product_cap (a/2).primeFactorsList (max 1 P)
    (fun p hp=>(cap p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)).trans
      (le_max_right _ _))
  rw [Nat.prod_primeFactorsList nz] at bound
  have mh := bound.trans (Nat.pow_le_pow_right (by omega : 0 < max 1 P) length)
  omega

end Q5Fermat

namespace Q5Descent
open Finset

theorem large_algebra :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  let model := fun (e a : ℕ) =>
    5 ≤ a ∧ a % 4 = 2 ∧ a.factorization 2 = 1 ∧
    5 ∣ 1 + 2 ^ a ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 5 ^ e)) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧
      S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 5 ^ e)) ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧
      3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
      (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 5 ^ e → r ∈ S) ∧
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)
  let lower := fun (k : ℕ) =>
    2*(2^k)^2+1-2*2^k
  let upper := fun (k : ℕ) =>
    2*(2^k)^2+1+2*2^k
  let budget := fun (e : ℕ) =>
    e - visits (1+5^e) 5
  let fixedPhase := fun (e : ℕ) =>
    let q := visits (1+5^e) 2
    let b := budget e
    2^(q-1)<5^b ∧ 4*5^b<3*2^q ∧ q=Nat.log 2 (5^b)+1
  ∀ {a e : ℕ} (big : 42≤a) (h : model e a) (he : 3≤e) (od : Odd e),
    let k := a/4
    let L := lower k
    let U := upper k
    fixedPhase e ∧ (a/2).primeFactorsList.length ≤ budget e+1 ∧
      0<visits U 5 ∧ (visits L 5=0 → visits L 2=2*k+1) ∧
      visits L 5+visits U 5=budget e ∧
      visits L 2+visits U 2+visits (1+5^e) 2=a+1 ∧
      2*terminal L<3*L ∧ 2*terminal U<3*U := by
  intro atom visits terminal model lower upper budget fixedPhase a e big h he od
  have visits_mul : ∀ {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (r : ℕ),
    visits (x*y) r = visits x r + visits y r := @Q5Descent.visits_mul
  have balance_visits : ∀ {a e : ℕ} {S : Finset ℕ} (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠5) (bal : (1+2^a)*(1+5^e)*(∏p∈S,(1+p)) = 2^(a+1)*5^e*(∏p∈S,p)) (r : ℕ),
    visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0) := @Q5Descent.balance_visits
  have le_terminal : ∀ (n : ℕ),
    n ≤ terminal n := @Q5Descent.le_terminal
  have fixed_cost : ∀ {e : ℕ} (he : 3 ≤ e) (od : Odd e),
    4 ≤ visits (1+5^e) 2 ∧ 4*(1+5^e) ≤ 3*terminal (1+5^e) := @Q5Small.fixed_cost
  have halves : ∀ {k : ℕ} (hk : 2≤k),
    lower k * upper k = 1+2^(4*k+2) ∧
    lower k < 2^(2*k+1) ∧ 2^(2*k+1) < 2*lower k ∧
    2^(2*k+1) < upper k ∧ 3*upper k < 4*2^(2*k+1) := @Q5Descent.halves
  have divisor_gain : ∀ {a e : ℕ} (tw : visits (1+2^a) 2 + visits (1+5^e) 2 = a+1) (fv : visits (1+2^a) 5 + visits (1+5^e) 5 = e) (core : 4*(1+5^e) ≤ 3*terminal (1+5^e)) {z : ℕ} (dz : z∣1+2^a),
    2*terminal z < 3*z := @Q5Descent.divisor_gain
  have half_costs : ∀ {a k : ℕ} (shape : a=4*k+2) (hk : 2≤k) (gain : ∀ z, z∣1+2^a → 2*terminal z < 3*z),
    0<visits (upper k) 5 ∧
    (visits (lower k) 5=0 → visits (lower k) 2=2*k+1) := @Q5Descent.half_costs
  have binary_rank : ∀ {a : ℕ} (phase : a%4=2) (gain : ∀ z, z∣1+2^a → 2*terminal z<3*z),
    (a/2).primeFactorsList.length ≤ visits (1+2^a) 5+1 := @Q5Descent.binary_rank
  obtain ⟨a5,am,_,_,_,_,S,_,_,pr,_,_,_,_,_,bal⟩ := h
  have no2 : 2∉S := fun hp => (pr 2 hp).2.1 rfl
  have no5 : 5∉S := fun hp => (pr 5 hp).2.2 rfl
  have tw : visits (1+2^a) 2+visits (1+5^e) 2=a+1 := by
    simpa [no2] using balance_visits pr bal 2
  have fv : visits (1+2^a) 5+visits (1+5^e) 5=e := by
    simpa [no5] using balance_visits pr bal 5
  have alloc : visits (1+2^a) 5=budget e := by dsimp [budget]; omega
  obtain ⟨qlo,qgain⟩ := fixed_cost he od
  have binary := le_terminal (1+2^a)
  have ph := Q5Small.dyadic_phase qlo tw fv
    (by simpa only [Nat.add_comm (2^a) 1,terminal] using binary)
    (by simpa only [Nat.add_comm (5^e) 1,terminal,Nat.mul_assoc] using qgain)
  rw [alloc] at ph
  have gain (z : ℕ) (dv : z∣1+2^a) := divisor_gain tw fv qgain dv
  let k := a/4
  have shape : a=4*k+2 := by dsimp [k]; omega
  have kbig : 10≤k := by dsimp [k]; omega
  have cut := half_costs shape (by omega : 2≤k) gain
  have prod : 1+2^a=lower k*upper k := by rw [shape]; exact (halves (by omega : 2≤k)).1.symm
  have nz : lower k*upper k≠0 := prod ▸ (by positivity : 1+2^a≠0)
  have half (r : ℕ) : visits (1+2^a) r=visits (lower k) r+visits (upper k) r := by
    rw [prod,visits_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
  have rank := binary_rank am gain
  rw [alloc] at rank
  rw [half 5] at alloc
  rw [half 2] at tw
  exact ⟨⟨ph.1,ph.2.1,ph.2.2.1⟩,rank,cut.1,cut.2,alloc,tw,
    gain _ (prod ▸ dvd_mul_right _ _),gain _ (prod ▸ dvd_mul_left _ _)⟩

end Q5Descent

namespace Q5Descent
open Finset

theorem classify :
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits := fun (n r : ℕ) =>
    (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal := fun (n : ℕ) =>
    2^(visits n 2)*5^(visits n 5)
  let bound := fun (a e : ℕ) =>
    max (1+2^a) (1+5^e)
  let support := fun (a e : ℕ) =>
    (Icc 3 (bound a e)).filter (fun p => p.Prime ∧ p≠5 ∧ 0<visits (1+2^a) p+visits (1+5^e) p)
  let certificate := fun (e a : ℕ) =>
    let S := support a e
    5≤a ∧ a%4=2 ∧ a.factorization 2=1 ∧ 5∣1+2^a ∧
    4≤S.card ∧ 3∈S ∧ (∀p∈S,p%3≠2) ∧
    (S.filter (fun p => p≠3 ∧ Even ((1+p).factorization 2))).card+1≤e ∧
    ∀ r ∈ range (bound a e+1), visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0)
  let model := fun (e a : ℕ) =>
    5 ≤ a ∧ a % 4 = 2 ∧ a.factorization 2 = 1 ∧
    5 ∣ 1 + 2 ^ a ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 5 ^ e)) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧
      S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 5 ^ e)) ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧
      3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
      (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 5 ^ e → r ∈ S) ∧
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)
  let lower := fun (k : ℕ) =>
    2*(2^k)^2+1-2*2^k
  let upper := fun (k : ℕ) =>
    2*(2^k)^2+1+2*2^k
  let fixedCore := fun (e : ℕ) =>
    3≤e ∧ Odd e ∧ 1+5∣1+5^e ∧ Nat.Coprime (1+5) ((1+5^e)/(1+5)) ∧
    Nat.Coprime (ordCompl[2] (1+5)) e ∧
    (∀ r : ℕ, r.Prime → r≠2 → r≠5 → ¬r^2∣1+5^e) ∧
    (∀ r : ℕ, r.Prime → r≠2 → r≠5 → r∣1+5^e → r%3≠2)
  let budget := fun (e : ℕ) =>
    e - visits (1+5^e) 5
  let fixedPhase := fun (e : ℕ) =>
    let q := visits (1+5^e) 2
    let b := budget e
    2^(q-1)<5^b ∧ 4*5^b<3*2^q ∧ q=Nat.log 2 (5^b)+1
  let largeState := fun (e a : ℕ) =>
    let L := lower (a/4)
    let U := upper (a/4)
    42≤a ∧ certificate e a ∧ (a/2).primeFactorsList.length ≤ budget e+1 ∧
    0<visits L 5 ∧ 0<visits U 5 ∧ visits L 5+visits U 5=budget e ∧
    visits L 2+visits U 2+visits (1+5^e) 2=a+1
  let eightWays := fun (a : ℕ) =>
    let l := visits (lower (a/4)) 5
    let u := visits (upper (a/4)) 5
    (l=1 ∧ u=7) ∨ (l=4 ∧ u=4) ∨ (l=7 ∧ u=1)
  ∀ {a e : ℕ} (he : fixedCore e) (big : 42≤a) (h : model e a),
    fixedPhase e ∧ largeState e a ∧
      ((budget e=8 ∧ eightWays a) ∨ 11≤budget e) := by
  intro atom visits terminal bound support certificate model lower upper fixedCore budget fixedPhase largeState eightWays a e he big h
  have le_terminal : ∀ (n : ℕ),
    n ≤ terminal n := @Q5Descent.le_terminal
  have certificate_of_model : ∀ {a e : ℕ} (h : model e a),
    certificate e a := @Q5Descent.certificate_of_model
  have lower_chain : ∀ {k : ℕ} (hk : 2≤k) (off : visits (lower k) 5=0) (tm : visits (lower k) 2=2*k+1),
    ∀ t : ℕ, 1≤t → t≤k+1 → (2^t*(2^k-1)+1).Prime := @Q5Small.lower_chain
  have large_algebra : ∀ {a e : ℕ} (big : 42≤a) (h : model e a) (he : 3≤e) (od : Odd e),
    let k := a/4
    let L := lower k
    let U := upper k
    fixedPhase e ∧ (a/2).primeFactorsList.length ≤ budget e+1 ∧
      0<visits U 5 ∧ (visits L 5=0 → visits L 2=2*k+1) ∧
      visits L 5+visits U 5=budget e ∧
      visits L 2+visits U 2+visits (1+5^e) 2=a+1 ∧
      2*terminal L<3*L ∧ 2*terminal U<3*U := @Q5Descent.large_algebra
  let k := a/4
  have hk : 10≤k := by dsimp [k]; omega
  obtain ⟨ph,rank,up,lo,add5,add2,gL,gU⟩ := large_algebra big h he.1 he.2.1
  have posL : 0<visits (lower k) 5 := by
    by_contra! off
    have off' : visits (lower k) 5=0 := by omega
    exact no_large_chain hk (lower_chain (by omega) off' (lo off'))
  refine ⟨ph,⟨big,certificate_of_model h,rank,posL,up,add5,add2⟩,?_⟩
  by_cases small : budget e≤10
  · left
    have xl : 4≤2^k := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤k by omega)
    have sq := Nat.mul_le_mul_right (2^k) xl
    have lrep : lower k+2*2^k=2*(2^k)^2+1 := Nat.sub_add_cancel (by nlinarith : 2*2^k≤2*(2^k)^2+1)
    have phase : 4*5^(budget e)<3*2^(Nat.log 2 (5^(budget e))+1) := by
      rw [←ph.2.2]
      exact ph.2.1
    exact Q5WeightFloor.below_eleven hk lrep rfl
      (le_terminal (lower k)) gL (le_terminal (upper k)) gU posL up add5 small phase
  · omega

end Q5Descent

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Q5Descent Finset

/-- Budget eight permits three ordered allocations to the two halves. -/
def H1 : Prop :=
  let F := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let V := fun n r : ℕ => (n.primeFactorsList.map (fun p => F p r)).sum
  ∀ e : ℕ,
    let Q := 1+5^e
    let b := e-V Q 5
    let q := V Q 2
    (3≤e ∧ Odd e ∧ 6∣Q ∧ Nat.Coprime 6 (Q/6) ∧ Nat.Coprime (ordCompl[2] 6) e ∧
      (∀ r : ℕ, r.Prime → r≠2 → r≠5 → ¬r^2∣Q) ∧
      (∀ r : ℕ, r.Prime → r≠2 → r≠5 → r∣Q → r%3≠2)) →
    (2^(q-1)<5^b ∧ 4*5^b<3*2^q ∧ q=Nat.log 2 (5^b)+1) → b=8 →
    ∃ M : ℕ, ∀ a : ℕ,
      let A := 1+2^a
      let N := max A Q
      let S := (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p≠5 ∧ 0<V A p+V Q p)
      let x := 2^(a/4)
      let L := 2*x^2+1-2*x
      let U := 2*x^2+1+2*x
      let l := V L 5
      let u := V U 5
      (42≤a ∧
        (5≤a ∧ a%4=2 ∧ a.factorization 2=1 ∧ 5∣A ∧ 4≤S.card ∧ 3∈S ∧
          (∀ p∈S, p%3≠2) ∧ (S.filter (fun p => p≠3 ∧ Even ((1+p).factorization 2))).card+1≤e ∧
          ∀ r∈Finset.range (N+1), V A r+V Q r =
            (if r=2 then a+1 else 0)+(if r=5 then e else 0)+(if r∈S then 1 else 0)) ∧
        (a/2).primeFactorsList.length≤b+1 ∧ 0<l ∧ 0<u ∧ l+u=b ∧ V L 2+V U 2+q=a+1) →
      (l=1 ∧ u=7 ∨ l=4 ∧ u=4 ∨ l=7 ∧ u=1) → ∀ p : ℕ, p.Prime → p∣a/2 → p≤M

/-- Budgets of at least eleven leave a largest-prime question with bounded multiplicity. -/
def H2 : Prop :=
  let F := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let V := fun n r : ℕ => (n.primeFactorsList.map (fun p => F p r)).sum
  ∀ e : ℕ,
    let Q := 1+5^e
    let b := e-V Q 5
    let q := V Q 2
    (3≤e ∧ Odd e ∧ 6∣Q ∧ Nat.Coprime 6 (Q/6) ∧ Nat.Coprime (ordCompl[2] 6) e ∧
      (∀ r : ℕ, r.Prime → r≠2 → r≠5 → ¬r^2∣Q) ∧
      (∀ r : ℕ, r.Prime → r≠2 → r≠5 → r∣Q → r%3≠2)) →
    (2^(q-1)<5^b ∧ 4*5^b<3*2^q ∧ q=Nat.log 2 (5^b)+1) → 11≤b →
    ∃ M : ℕ, ∀ a : ℕ,
      let A := 1+2^a
      let N := max A Q
      let S := (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p≠5 ∧ 0<V A p+V Q p)
      let x := 2^(a/4)
      let L := 2*x^2+1-2*x
      let U := 2*x^2+1+2*x
      let l := V L 5
      let u := V U 5
      (42≤a ∧
        (5≤a ∧ a%4=2 ∧ a.factorization 2=1 ∧ 5∣A ∧ 4≤S.card ∧ 3∈S ∧
          (∀ p∈S, p%3≠2) ∧ (S.filter (fun p => p≠3 ∧ Even ((1+p).factorization 2))).card+1≤e ∧
          ∀ r∈Finset.range (N+1), V A r+V Q r =
            (if r=2 then a+1 else 0)+(if r=5 then e else 0)+(if r∈S then 1 else 0)) ∧
        (a/2).primeFactorsList.length≤b+1 ∧ 0<l ∧ 0<u ∧ l+u=b ∧ V L 2+V U 2+q=a+1) →
      ∀ p : ℕ, p.Prime → p∣a/2 → p≤M

/-- Every original finiteness bound also bounds both sets of prime divisors. -/
theorem converse (original : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1) : H1 ∧ H2 := by
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits (n r : ℕ) : ℕ := (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal (n : ℕ) : ℕ := 2^(visits n 2)*5^(visits n 5)
  let bound (a e : ℕ) : ℕ := max (1+2^a) (1+5^e)
  let support (a e : ℕ) : Finset ℕ :=
    (Icc 3 (bound a e)).filter (fun p => p.Prime ∧ p≠5 ∧ 0<visits (1+2^a) p+visits (1+5^e) p)
  let certificate (e a : ℕ) : Prop :=
    let S := support a e
    5≤a ∧ a%4=2 ∧ a.factorization 2=1 ∧ 5∣1+2^a ∧
    4≤S.card ∧ 3∈S ∧ (∀p∈S,p%3≠2) ∧
    (S.filter (fun p => p≠3 ∧ Even ((1+p).factorization 2))).card+1≤e ∧
    ∀ r ∈ range (bound a e+1), visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0)
  let model (e a : ℕ) : Prop :=
      5 ≤ a ∧ a % 4 = 2 ∧ a.factorization 2 = 1 ∧
      5 ∣ 1 + 2 ^ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 5 ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 5 ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧
        3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
        (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 5 ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)
  let lower (k : ℕ) : ℕ := 2*(2^k)^2+1-2*2^k
  let upper (k : ℕ) : ℕ := 2*(2^k)^2+1+2*2^k
  let fixedCore (e : ℕ) : Prop :=
    3≤e ∧ Odd e ∧ 1+5∣1+5^e ∧ Nat.Coprime (1+5) ((1+5^e)/(1+5)) ∧
    Nat.Coprime (ordCompl[2] (1+5)) e ∧
    (∀ r : ℕ, r.Prime → r≠2 → r≠5 → ¬r^2∣1+5^e) ∧
    (∀ r : ℕ, r.Prime → r≠2 → r≠5 → r∣1+5^e → r%3≠2)
  let budget (e : ℕ) : ℕ := e - visits (1+5^e) 5
  let fixedPhase (e : ℕ) : Prop :=
    let q := visits (1+5^e) 2
    let b := budget e
    2^(q-1)<5^b ∧ 4*5^b<3*2^q ∧ q=Nat.log 2 (5^b)+1
  let largeState (e a : ℕ) : Prop :=
    let L := lower (a/4)
    let U := upper (a/4)
    42≤a ∧ certificate e a ∧ (a/2).primeFactorsList.length ≤ budget e+1 ∧
    0<visits L 5 ∧ 0<visits U 5 ∧ visits L 5+visits U 5=budget e ∧
    visits L 2+visits U 2+visits (1+5^e) 2=a+1
  let eightWays (a : ℕ) : Prop :=
    let l := visits (lower (a/4)) 5
    let u := visits (upper (a/4)) 5
    (l=1 ∧ u=7) ∨ (l=4 ∧ u=4) ∨ (l=7 ∧ u=1)
  have cap (e : ℕ) (he : fixedCore e) :
      ∃ M : ℕ, ∀ a : ℕ, largeState e a → ∀p : ℕ, p.Prime → p∣a/2 → p≤M := by
    obtain ⟨el,od,d,c,c',sq,m⟩ := he
    have fin : {a : ℕ | model e a}.Finite := original e el od d c c' sq m
    obtain ⟨M,ub⟩ := fin.bddAbove
    refine ⟨M,?_⟩
    intro a state p _ dv
    have a0 := state.1
    have y := ub (show a∈{x : ℕ | model e x} from model_of_certificate state.2.1)
    have z := Nat.le_of_dvd (by omega : 0<a/2) dv
    omega
  constructor
  · change ∀ e : ℕ, fixedCore e → fixedPhase e → budget e=8 →
      ∃ M : ℕ, ∀ a : ℕ, largeState e a → eightWays a → ∀ p : ℕ, p.Prime → p∣a/2 → p≤M
    intro e he _ _
    obtain ⟨M,hM⟩ := cap e he
    exact ⟨M,fun a h _ => hM a h⟩
  · change ∀ e : ℕ, fixedCore e → fixedPhase e → 11≤budget e →
      ∃ M : ℕ, ∀ a : ℕ, largeState e a → ∀ p : ℕ, p.Prime → p∣a/2 → p≤M
    intro e he _ _
    exact cap e he

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  let atom := fun p r : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec => (if n = r then 1 else 0) + if n.Prime ∧ 2 < n ∧ n ≠ 5 then ((n+1).primeFactorsList.map (fun q => if h : q < n then rec q h else 0)).sum else 0)
  let visits (n r : ℕ) : ℕ := (n.primeFactorsList.map (fun p => atom p r)).sum
  let terminal (n : ℕ) : ℕ := 2^(visits n 2)*5^(visits n 5)
  let bound (a e : ℕ) : ℕ := max (1+2^a) (1+5^e)
  let support (a e : ℕ) : Finset ℕ :=
    (Icc 3 (bound a e)).filter (fun p => p.Prime ∧ p≠5 ∧ 0<visits (1+2^a) p+visits (1+5^e) p)
  let certificate (e a : ℕ) : Prop :=
    let S := support a e
    5≤a ∧ a%4=2 ∧ a.factorization 2=1 ∧ 5∣1+2^a ∧
    4≤S.card ∧ 3∈S ∧ (∀p∈S,p%3≠2) ∧
    (S.filter (fun p => p≠3 ∧ Even ((1+p).factorization 2))).card+1≤e ∧
    ∀ r ∈ range (bound a e+1), visits (1+2^a) r + visits (1+5^e) r =
      (if r=2 then a+1 else 0) + (if r=5 then e else 0) + (if r∈S then 1 else 0)
  let model (e a : ℕ) : Prop :=
      5 ≤ a ∧ a % 4 = 2 ∧ a.factorization 2 = 1 ∧
      5 ∣ 1 + 2 ^ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 5 ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + 5 ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧
        3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
        (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 5 ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)
  let lower (k : ℕ) : ℕ := 2*(2^k)^2+1-2*2^k
  let upper (k : ℕ) : ℕ := 2*(2^k)^2+1+2*2^k
  let fixedCore (e : ℕ) : Prop :=
    3≤e ∧ Odd e ∧ 1+5∣1+5^e ∧ Nat.Coprime (1+5) ((1+5^e)/(1+5)) ∧
    Nat.Coprime (ordCompl[2] (1+5)) e ∧
    (∀ r : ℕ, r.Prime → r≠2 → r≠5 → ¬r^2∣1+5^e) ∧
    (∀ r : ℕ, r.Prime → r≠2 → r≠5 → r∣1+5^e → r%3≠2)
  let budget (e : ℕ) : ℕ := e - visits (1+5^e) 5
  let fixedPhase (e : ℕ) : Prop :=
    let q := visits (1+5^e) 2
    let b := budget e
    2^(q-1)<5^b ∧ 4*5^b<3*2^q ∧ q=Nat.log 2 (5^b)+1
  let largeState (e a : ℕ) : Prop :=
    let L := lower (a/4)
    let U := upper (a/4)
    42≤a ∧ certificate e a ∧ (a/2).primeFactorsList.length ≤ budget e+1 ∧
    0<visits L 5 ∧ 0<visits U 5 ∧ visits L 5+visits U 5=budget e ∧
    visits L 2+visits U 2+visits (1+5^e) 2=a+1
  let eightWays (a : ℕ) : Prop :=
    let l := visits (lower (a/4)) 5
    let u := visits (upper (a/4)) 5
    (l=1 ∧ u=7) ∨ (l=4 ∧ u=4) ∨ (l=7 ∧ u=1)
  intro h1 h2 e el od d c c' sq mod3
  have he : fixedCore e := ⟨el,od,d,c,c',sq,mod3⟩
  change {a : ℕ | model e a}.Finite
  by_cases existsLarge : ∃a : ℕ, 42≤a ∧ model e a
  · obtain ⟨a₀,a₀big,h₀⟩ := existsLarge
    obtain ⟨ph,_,narrow⟩ := classify he a₀big h₀
    have cap : ∃ M : ℕ, ∀a : ℕ, 42≤a → model e a → a≤2*(max 1 M)^(budget e+1) := by
      rcases narrow with ⟨eq,_⟩ | large
      · obtain ⟨M,hM⟩ := h1 e he ph eq
        refine ⟨M,?_⟩
        intro a big modelled
        obtain ⟨_,state,hcase⟩ := classify he big modelled
        have low : eightWays a := hcase.elim (fun small => small.2) (fun high => by omega)
        exact Q5Fermat.exponent_of_prime_cap modelled.2.1 state.2.2.1 (hM a state low)
      · obtain ⟨M,hM⟩ := h2 e he ph large
        refine ⟨M,?_⟩
        intro a big modelled
        have state := (classify he big modelled).2.1
        exact Q5Fermat.exponent_of_prime_cap modelled.2.1 state.2.2.1 (hM a state)
    obtain ⟨M,lim⟩ := cap
    apply (Set.finite_Iic (max 41 (2*(max 1 M)^(budget e+1)))).subset
    intro a ha
    change a≤_
    by_cases big : 42≤a
    · exact (lim a big ha).trans (le_max_right ..)
    · exact (show a≤41 by omega).trans (le_max_left ..)
  · apply (Set.finite_Iic (41:ℕ)).subset
    intro a ha
    change a≤41
    by_contra! big
    exact existsLarge ⟨a,big,ha⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
