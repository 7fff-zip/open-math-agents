import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4
import Mathlib

/-!
# Detecting minimal stripped unitary completions by the height of their divisors

For a fixed odd denominator d and dyadic parameter k as in the parent,
write E(a) = h(2^a+1)-a for Defant's completely additive height. At a
completed exponent a, every permitted divisor b with a/b odd is completed
if and only if E(b)=E(a). Thus minimality can be read off the height
function at the divisors of a, without searches for smaller prime supports.
In fact, there is at most one test: when the odd part of a is a prime power
p^t with t≥2 and a/p is above the cutoff, compare E(a/p) with E(a).
Every other factorization of a is automatically minimal.

More generally, inside any completed top seed, a proper odd interval from
b above the cutoff with equal endpoint excess has a purely dyadic
allocation. Its multiplier is the unique odd prime dividing b. Consequently
two successive proper odd steps above max(5,k) spend a unit of the fixed
excess. This bounds the total multiplicity of odd prime factors of every
completed exponent. It leaves the dyadic valuation and, at fixed dyadic
valuation, the largest odd prime at height-minimal exponents.

The unitary balance is due to Subbarao and Warren. This argument uses
Defant's height, the prime-power layer accounting in sections 5 and 6 of
ubuwaits' fixed-core notes, and the pure quotient classification in
the proof of the sibling hypothesis (PR 77170). That classification uses
Graham's path bound, Rob Van's finite prime-forest estimate, drdedge's
two-source partition, and Pixelstorm44's cubic obstruction in the merged
parent. The height descent reconstructs the smaller completion from the
larger one and proves both directions of the minimality test.
-/

namespace UnitaryDyadic

open Finset
open scoped Classical

/-- A successor forest's Euler product is bounded by the product of its terminal charges.
    A leaf r has charge (r+1)/(r-1), the exact limiting upper bound for a single path
    whose successive vertices take the smallest permitted values. -/
theorem leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (large : ∀ r ∈ T, 1 < r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i+1)
    (uniq : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, r ∣ i+1 → r ∣ j+1 → i=j)
    (grow : ∀ r ∈ T, ∀ i ∈ T, r ∣ i+1 → 2*r ≤ i+1) :
    ∏ r ∈ T, (((r:ℚ)+1)/r) ≤ ∏ r ∈ E, (((r:ℚ)+1)/(r-1)) := by
  classical
  let I := T \ E
  let u (r : ℕ) : ℚ := (r+1)/r
  let v (r : ℕ) : ℚ := (r+1)/(r-1)
  let w (r : ℕ) : ℚ := r/(r-1)
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj he
    exact uniq _ (hf i hi).1 _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1
      (hf i hi).2 (he ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (hf i hi).1
  have pos {r : ℕ} (hr : r ∈ T) : (1:ℚ) < r := by exact_mod_cast large r hr
  have wone {r : ℕ} (hr : r ∈ T) : 1 ≤ w r := by
    have h := pos hr
    exact (le_div_iff₀ (by linarith : 0 < (r:ℚ)-1)).mpr (by linarith)
  have bound (i : ℕ) (hi : i ∈ I) : v i ≤ w (f i) := by
    have h1 := pos (hf i hi).1
    have h2 := pos (mem_sdiff.mp hi).1
    have h3 : 2*(f i : ℚ) ≤ (i:ℚ)+1 := by
      exact_mod_cast grow _ (hf i hi).1 _ (mem_sdiff.mp hi).1 (hf i hi).2
    apply (div_le_div_iff₀ (by linarith : 0 < (i:ℚ)-1)
      (by linarith : 0 < (f i:ℚ)-1)).mpr
    nlinarith
  have paid : ∏ i ∈ I, v i ≤ ∏ r ∈ T, w r := calc
    _ ≤ ∏ i ∈ I, w (f i) := Finset.prod_le_prod (fun i hi => by
      have h := pos (mem_sdiff.mp hi).1; dsimp [v]; positivity) bound
    _ = ∏ r ∈ I.image f, w r := (Finset.prod_image inj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le inc (fun r hr => (wone (inc hr)).trans' zero_le_one) (fun r hr _ => wone hr)
  have eq : (∏ r ∈ T, w r) * (∏ r ∈ T, u r) = ∏ r ∈ T, v r := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have h := pos hr
    dsimp [u,v,w]
    field_simp
  have hu : 0 ≤ ∏ r ∈ T, u r := by
    apply Finset.prod_nonneg; intro r hr; dsimp [u]; positivity
  have total := mul_le_mul_of_nonneg_right paid hu
  rw [eq] at total
  have split : (∏ r ∈ I, v r) * (∏ r ∈ E, v r) = ∏ r ∈ T, v r := Finset.prod_sdiff sub
  rw [← split] at total
  have vi : 0 < ∏ r ∈ I, v r := by
    apply Finset.prod_pos
    intro r hr
    have h := pos (mem_sdiff.mp hr).1
    dsimp [v]; positivity
  exact (le_of_mul_le_mul_left total vi)

/-- Bonferroni's product inequality for a finite list of retention factors. -/
theorem retention_loss (T : Finset ℕ) (f : ℕ → ℚ)
    (nonneg : ∀ r ∈ T, 0 ≤ f r) (atMostOne : ∀ r ∈ T, f r ≤ 1) :
    1 - ∏ r ∈ T, f r ≤ ∑ r ∈ T, (1 - f r) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    have hmem (r : ℕ) (hr : r ∈ T) : r ∈ insert x T := Finset.mem_insert_of_mem hr
    have old := ih (fun r hr => nonneg r (hmem r hr)) (fun r hr => atMostOne r (hmem r hr))
    have hprod : ∏ r ∈ T, f r ≤ 1 :=
      Finset.prod_le_one (fun r hr => nonneg r (hmem r hr)) (fun r hr => atMostOne r (hmem r hr))
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hxle := atMostOne x (Finset.mem_insert_self x T)
    nlinarith only [old, mul_nonneg (sub_nonneg.mpr hxle) (sub_nonneg.mpr hprod)]

/-- Every nonterminal has an odd prime child and every child has at most one
parent. The reciprocal loss is paid entirely by distinct terminal primes. -/
theorem leaf_loss (T E : Finset ℕ) (sub : E ⊆ T)
    (oddPrime : ∀ r ∈ T, r.Prime ∧ r ≠ 2)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i+1)
    (uniq : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, r ∣ i+1 → r ∣ j+1 → i=j) :
    1 - ∏ r ∈ T, ((r:ℚ)/(r+1)) ≤ ∑ r ∈ E, (2/((r:ℚ)+1)) := by
  classical
  have large (r : ℕ) (hr : r ∈ T) : 1 < r := (oddPrime r hr).1.one_lt
  have grow (r : ℕ) (hr : r ∈ T) (i : ℕ) (hi : i ∈ T) (dv : r ∣ i+1) : 2*r ≤ i+1 := by
    obtain ⟨t,ht⟩ := dv
    have ro := (oddPrime r hr).1.odd_of_ne_two (oddPrime r hr).2
    have io := (oddPrime i hi).1.odd_of_ne_two (oddPrime i hi).2
    have two : 2 ≤ t := by
      by_contra! small
      obtain ⟨a,ha⟩ := ro
      obtain ⟨b,hb⟩ := io
      rcases (show t=0 ∨ t=1 by omega) with h|h <;> subst t <;> simp at ht
      omega
    simpa [ht,Nat.mul_comm] using Nat.mul_le_mul_right r two
  have charge := leaf_product T E sub large child uniq grow
  have positive (r : ℕ) (hr : r ∈ T) : (1:ℚ) < r := by exact_mod_cast large r hr
  have prodpos : 0 < ∏ r ∈ T, (((r:ℚ)+1)/r) := by
    apply Finset.prod_pos
    intro r hr
    have := positive r hr
    positivity
  have inv := one_div_le_one_div_of_le prodpos charge
  simp only [one_div, ← Finset.prod_inv_distrib, inv_div] at inv
  have leaf (r : ℕ) (hr : r ∈ E) : 0 ≤ ((r:ℚ)-1)/(r+1) := by
    have h := positive r (sub hr)
    positivity
  have leafle (r : ℕ) (hr : r ∈ E) : ((r:ℚ)-1)/(r+1) ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℚ) < r+1)).mpr
    linarith
  have losses := retention_loss E (fun r => ((r:ℚ)-1)/(r+1)) leaf leafle
  refine (sub_le_sub_left inv 1).trans (losses.trans ?_)
  exact le_of_eq (Finset.sum_congr rfl fun r _ => by field_simp; ring)

/-- A finite odd-prime forest whose terminal successors are powers of two. -/
theorem mersenne_leaf_loss (T : Finset ℕ)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r) :
    1 - ∏ p ∈ T, ((p:ℚ)/(p+1)) ≤
      ∑ p ∈ T.filter (fun q => ∃ k : ℕ, 1+q = 2^k), (2/((p:ℚ)+1)) := by
  classical
  apply leaf_loss T _ (Finset.filter_subset _ _) oddPrime
  · intro p hp
    obtain ⟨hpT,hpN⟩ := Finset.mem_sdiff.mp hp
    simpa only [Nat.add_comm 1] using
      (closed p hpT).resolve_left (fun h => hpN (Finset.mem_filter.mpr ⟨hpT,h⟩))
  · simpa only [Nat.add_comm 1] using uniqueParent

end UnitaryDyadic

namespace UnitaryDyadic

open scoped Classical

/-- The dyadic mass of distinct odd indices starting at b. -/
theorem odd_geometric_tail (K : Finset ℕ) (b : ℕ)
    (large : ∀ k ∈ K, b ≤ k) (odd : ∀ k ∈ K, Odd k) :
    (∑ k ∈ K, (1/2 : ℚ)^k) ≤ (4/3 : ℚ)*(1/2 : ℚ)^b := by
  induction K using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert k K lower ih =>
    have hk : k ∈ insert k K := Finset.mem_insert_self k K
    have inc (r : ℕ) (hr : r ∈ K) : r ∈ insert k K := Finset.mem_insert_of_mem hr
    have step (r : ℕ) (hr : r ∈ K) : k+2 ≤ r := by
      obtain ⟨i,hi⟩ := odd k hk
      obtain ⟨j,hj⟩ := odd r (inc r hr)
      have := lower r hr
      omega
    have next := ih (k+2) step (fun r hr => odd r (inc r hr))
    have nmem : k ∉ K := fun h => (Nat.lt_irrefl k) (lower k h)
    rw [Finset.sum_insert nmem]
    rw [pow_add] at next
    have lepow := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num : (1/2 : ℚ) ≤ 1) (large k hk)
    linarith

/-- A Mersenne terminal above 2^d whose exponent differs from d+1 costs
part of a geometric tail with ratio 1/4, since its exponent is an odd prime. -/
theorem missing_first_leaf_charge (T : Finset ℕ) {d : ℕ}
    (hd : 2 ≤ d) (hT : ∀ p ∈ T, p.Prime) (large : ∀ p ∈ T, 2^d < p)
    (missing : 2^(d+1)-1 ∉ T) :
    (∑ p ∈ T.filter (fun q => ∃ k : ℕ, 1+q = 2^k), (2/((p:ℚ)+1))) ≤
      (2/3 : ℚ)*(1/2 : ℚ)^d := by
  classical
  let L := T.filter (fun q => ∃ k : ℕ, 1+q = 2^k)
  let j (p : ℕ) := (1+p).factorization 2
  have shape (p : ℕ) (hp : p ∈ L) : 1+p = 2^(j p) := by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
    have hj : j p = k := by
      dsimp only [j]
      rw [hk]
      exact Nat.factorization_pow_self Nat.prime_two
    rwa [hj]
  have indexes (p : ℕ) (hp : p ∈ L) : d+2 ≤ j p ∧ Odd (j p) := by
    have hpT := (Finset.mem_filter.mp hp).1
    have big := large p hpT
    have pow_gt : 2^d < (2:ℕ)^(j p) := by rw [← shape p hp]; omega
    have j_gt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp pow_gt
    have jb : j p ≠ d+1 := by
      intro e
      have val := shape p hp
      rw [e] at val
      exact missing (show 2^(d+1)-1 ∈ T from (by simpa [show 2^(d+1)-1 = p by omega] using hpT))
    have mers : mersenne (j p) = p := by
      dsimp only [mersenne]
      have := shape p hp
      omega
    have prime := Nat.Prime.of_mersenne (mers ▸ hT p hpT)
    exact ⟨by omega, prime.odd_of_ne_two (by omega)⟩
  have inj : Set.InjOn j L := by
    intro u hu v hv same
    have eq : 1+u = 1+v := (shape u hu).trans ((congrArg ((2:ℕ)^·) same).trans (shape v hv).symm)
    omega
  have all (k : ℕ) (hk : k ∈ L.image j) : d+2 ≤ k ∧ Odd k := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    exact indexes p hp
  have tail := odd_geometric_tail (L.image j) (d+2) (fun k hk => (all k hk).1) (fun k hk => (all k hk).2)
  rw [Finset.sum_image inj] at tail
  have total : (∑ p ∈ L, 2/((p:ℚ)+1)) = 2*(∑ p ∈ L, (1/2 : ℚ)^(j p)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have cast : 1+(p:ℚ) = 2^(j p) := by exact_mod_cast shape p hp
    rw [add_comm (p:ℚ) 1, cast, div_pow, one_pow]
    ring
  change (∑ p ∈ L, _) ≤ _
  rw [total]
  rw [pow_add] at tail
  linarith

/-- Between exponent d and at least 3d, the exact binary ratio incurs more
reciprocal loss than all Mersenne exponents strictly above d+1 can supply. -/
theorem extension_gap {d a : ℕ} (hd : 2 ≤ d) (ha : 3*d ≤ a) :
    (2/3 : ℚ)*(1/2 : ℚ)^d < 1 - ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) := by
  let y := (1/2:ℚ)^d
  let z := (1/2:ℚ)^a
  have yi : 0 < y := by dsimp only [y]; positivity
  have ye : y ≤ 1/4 := by
    calc y ≤ (1/2:ℚ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
         _ = 1/4 := by norm_num
  have cube : z ≤ y^3 := by
    dsimp only [z,y]
    rw [← pow_mul, Nat.mul_comm d]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have ratio : ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) = (1+z)/(1+y) := by
    dsimp only [z,y]
    simp only [div_pow, one_pow]
    field_simp
  rw [ratio]
  change 2/3*y < 1-(1+z)/(1+y)
  have base : (1+z)/(1+y) ≤ 1-y+y^2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1+y)).mpr
    nlinarith only [cube]
  nlinarith only [base, yi, mul_nonneg yi.le (sub_nonneg.mpr ye)]

/-- Fresh support in a nested extension at the same odd core must contain
the specific Mersenne prime with exponent d+1. -/
theorem forced_mersenne_in_extension {d a : ℕ} (T : Finset ℕ)
    (hd : 2 ≤ d) (ha : 3*d ≤ a) (large : ∀ p ∈ T, 2^d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    2^(d+1)-1 ∈ T := by
  classical
  by_contra missing
  have tree := mersenne_leaf_loss T oddPrime closed uniqueParent
  have charge := missing_first_leaf_charge T hd (fun p hp => (oddPrime p hp).1) large missing
  rw [ratio] at tree
  exact (not_lt_of_ge (tree.trans charge)) (extension_gap hd ha)

end UnitaryDyadic

namespace UnitaryDyadic
open scoped Classical

/-- Remove one terminal m before charging the remaining forest. If its only
possible parent is at least B*m-1, that path costs at most (1+2/B)/(m+1). -/
theorem prune_one_terminal (T : Finset ℕ) {m B : ℕ} (hm : m ∈ T) (hB : 0 < B)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (largeParent : ∀ p ∈ T, m ∣ 1+p → B*m ≤ 1+p) :
    1 - ∏ p ∈ T, ((p:ℚ)/(p+1)) ≤
      (1+2/(B:ℚ))/(m+1) + ∑ p ∈ (T.erase m).filter (fun q => ∃ k : ℕ, 1+q = 2^k),
        (2/((p:ℚ)+1)) := by
  classical
  let R := T.erase m
  let L := R.filter (fun q => ∃ k : ℕ, 1+q = 2^k)
  let W := R.filter (fun p => m ∣ 1+p)
  let w (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  let v (p : ℕ) : ℚ := p/((p:ℚ)+1)
  have sub : R ⊆ T := Finset.erase_subset _ _
  have tree : 1 - ∏ p ∈ R, v p ≤ ∑ p ∈ L ∪ W, w p := by
    apply leaf_loss R (L ∪ W) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (fun p hp => oddPrime p (sub hp))
    · intro p hp
      obtain ⟨hR,hn⟩ := Finset.mem_sdiff.mp hp
      have hL : p ∉ L := fun h => hn (Finset.mem_union_left W h)
      obtain ⟨q,hq,dv⟩ := (closed p (sub hR)).resolve_left (fun h => hL (Finset.mem_filter.mpr ⟨hR,h⟩))
      have ne : q ≠ m := by
        rintro rfl
        exact hn (Finset.mem_union_right L (Finset.mem_filter.mpr ⟨hR,dv⟩))
      exact ⟨q,Finset.mem_erase.mpr ⟨ne,hq⟩,by simpa only [Nat.add_comm 1] using dv⟩
    · intro q hq p hp r hr h1 h2
      exact uniqueParent q (sub hq) p (sub hp) r (sub hr) (by simpa only [Nat.add_comm 1] using h1)
        (by simpa only [Nat.add_comm 1] using h2)
  have disj : Disjoint L W := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hw
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hp).2
    have dv := (Finset.mem_filter.mp hw).2
    rw [hk] at dv
    exact (oddPrime m hm).2 ((Nat.prime_dvd_prime_iff_eq (oddPrime m hm).1 Nat.prime_two).mp
      ((oddPrime m hm).1.dvd_of_dvd_pow dv))
  rw [Finset.sum_union disj] at tree
  have mpos : (0:ℚ) < m := by exact_mod_cast (oddPrime m hm).1.pos
  have Bpos : (0:ℚ) < B := by exact_mod_cast hB
  have parentCost : ∑ p ∈ W, w p ≤ 2/((B:ℚ)*m) := by
    by_cases non : W.Nonempty
    · obtain ⟨p,hp⟩ := non
      have sw : W = {p} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, ?_⟩
        intro r hr
        exact uniqueParent m hm r (sub (Finset.mem_filter.mp hr).1) p (sub (Finset.mem_filter.mp hp).1)
          (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hp).2
      rw [sw, Finset.sum_singleton]
      have big : (B:ℚ)*m ≤ (p:ℚ)+1 := by
        have n := largeParent p (sub (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
        rw [Nat.add_comm 1] at n
        exact_mod_cast n
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos Bpos mpos) big
    · rw [Finset.not_nonempty_iff_eq_empty.mp non, Finset.sum_empty]
      positivity
  have vl : 0 ≤ v m := by dsimp only [v]; positivity
  have vu : v m ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℚ) < m+1)).mpr
    linarith
  have weights : 0 ≤ ∑ p ∈ L, w p := Finset.sum_nonneg fun p _ => by dsimp only [w]; positivity
  have applyTree := mul_le_mul_of_nonneg_left (tree.trans (add_le_add le_rfl parentCost)) vl
  have exactCost : 1-v m+v m*(2/((B:ℚ)*m))=(1+2/(B:ℚ))/(m+1) := by
    dsimp only [v]
    field_simp
    ring
  have oldCharge := mul_le_mul_of_nonneg_right vu weights
  change 1 - ∏ p ∈ T, v p ≤ _ + ∑ p ∈ L, w p
  rw [← Finset.mul_prod_erase T v hm]
  change 1 - v m * (∏ p ∈ R, v p) ≤ _ + ∑ p ∈ L, w p
  linarith only [applyTree, exactCost, oldCharge]

/-- Uniform bound for the reciprocal loss charges of distinct Mersenne leaves
when all their odd exponents are at least b. -/
private theorem tail_charge_from (L : Finset ℕ) (b : ℕ)
    (shape : ∀ p ∈ L, ∃ k : ℕ, b ≤ k ∧ Odd k ∧ 1+p = 2^k) :
    (∑ p ∈ L, 2/((p:ℚ)+1)) ≤ (8/3 : ℚ)*(1/2 : ℚ)^b := by
  classical
  choose! j jb jo js using shape
  have inj : Set.InjOn j L := by
    intro u hu v hv same
    have eq : 1+u = 1+v := (js u hu).trans ((congrArg ((2:ℕ)^·) same).trans (js v hv).symm)
    omega
  have indexes (k : ℕ) (hk : k ∈ L.image j) : b ≤ k ∧ Odd k := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨jb p hp, jo p hp⟩
  have cost := odd_geometric_tail (L.image j) b (fun k hk => (indexes k hk).1) (fun k hk => (indexes k hk).2)
  rw [Finset.sum_image inj] at cost
  have total : (∑ p ∈ L, 2/((p:ℚ)+1)) = 2*(∑ p ∈ L, (1/2 : ℚ)^(j p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have cast : 1+(p:ℚ) = 2^(j p) := by exact_mod_cast js p hp
    rw [add_comm (p:ℚ) 1,cast,div_pow,one_pow]
    ring
  linarith only [total,cost]

/-- The first fresh Mersenne leaf must have a parent with quotient two, four,
or six. A quotient at least eight leaves too large a gap to reach the target. -/
theorem short_parent_in_extension {d a : ℕ} (T : Finset ℕ)
    (hd : 5 ≤ d) (ha : 3*d ≤ a) (large : ∀ p ∈ T, 2^d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    let m := 2^(d+1)-1
    ∃ p ∈ T, m ∣ 1+p ∧ 1+p < 8*m := by
  classical
  intro m
  have hm := forced_mersenne_in_extension T (by omega : 2 ≤ d) ha large oddPrime closed uniqueParent ratio
  change m ∈ T at hm
  have mshape : 1+m = 2^(d+1) := by
    dsimp only [m]
    have h : 0 < (2:ℕ)^(d+1) := by positivity
    omega
  have modd : Odd (d+1) :=
    (Nat.Prime.of_mersenne (show (mersenne (d+1)).Prime from (oddPrime m hm).1)).odd_of_ne_two (by omega)
  by_contra! h
  have far := prune_one_terminal T hm (by decide : 0 < 8) oddPrime closed uniqueParent h
  let L := (T.erase m).filter (fun q => ∃ k : ℕ, 1+q = 2^k)
  have more (p : ℕ) (hp : p ∈ L) : ∃ k : ℕ, d+3 ≤ k ∧ Odd k ∧ 1+p=2^k := by
    obtain ⟨hr,k,pow⟩ := Finset.mem_filter.mp hp
    obtain ⟨ne,hpT⟩ := Finset.mem_erase.mp hr
    have dl : d < k := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [← pow]
      have := large p hpT
      omega
    have pk : k.Prime := Nat.Prime.of_mersenne (by
      have eq : mersenne k=p := by dsimp only [mersenne]; omega
      exact eq ▸ (oddPrime p hpT).1)
    have ko := pk.odd_of_ne_two (by omega)
    have nk : k ≠ d+1 := by rintro rfl; omega
    refine ⟨k,?_,ko,pow⟩
    obtain ⟨u,hu⟩ := modd
    obtain ⟨v,hv⟩ := ko
    omega
  have tail := tail_charge_from L (d+3) more
  let y := (1/2:ℚ)^d
  let z := (1/2:ℚ)^a
  have yi : 0 < y := by dsimp only [y]; positivity
  have ye : y ≤ 1/32 := by
    calc y ≤ (1/2:ℚ)^5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
         _ = 1/32 := by norm_num
  have cube : z ≤ y^3 := by
    dsimp only [z,y]
    rw [← pow_mul,Nat.mul_comm d]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have reform : ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) = (1+z)/(1+y) := by
    dsimp only [z,y]
    simp only [div_pow,one_pow]
    field_simp
  have gt : (23/24:ℚ)*y < 1 - (1+z)/(1+y) := by
    have base : (1+z)/(1+y) ≤ 1-y+y^2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1+y)).mpr
      nlinarith only [cube]
    nlinarith only [base,yi,mul_nonneg yi.le (sub_nonneg.mpr ye)]
  have charge : (1+2/(8:ℚ))/((m:ℚ)+1) = (5/8:ℚ)*y := by
    have cast : 1+(m:ℚ) = 2^(d+1) := by exact_mod_cast mshape
    rw [add_comm (m:ℚ) 1,cast,pow_succ]
    dsimp only [y]
    simp only [div_pow,one_pow]
    field_simp
    ring
  simp only [Nat.cast_ofNat] at far
  rw [ratio,reform,charge] at far
  rw [pow_add] at tail
  change 1-(1+z)/(1+y) ≤ (5/8)*y + ∑ p ∈ L, _ at far
  change (∑ p ∈ L, _) ≤ (8/3)*(y*(1/2:ℚ)^3) at tail
  linarith only [far,tail,gt]

end UnitaryDyadic

namespace UnitaryDyadic

/-- If every fresh shift avoids the old prime 3, the small parent of the
first Mersenne leaf has exactly twice that leaf as its successor. -/
theorem forced_second_prime {d a : ℕ} (T : Finset ℕ)
    (hd : 5 ≤ d) (ha : 3*d ≤ a) (large : ∀ p ∈ T, 2^d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (avoidThree : ∀ p ∈ T, ¬ 3 ∣ 1+p)
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    2^(d+2)-3 ∈ T := by
  let m := 2^(d+1)-1
  have hm : m ∈ T := forced_mersenne_in_extension T (by omega) ha large oddPrime closed uniqueParent ratio
  have mpos := (oddPrime m hm).1.pos
  have mprime := (oddPrime m hm).1
  have modd := mprime.odd_of_ne_two (oddPrime m hm).2
  have expOdd : Odd (d+1) :=
    (Nat.Prime.of_mersenne (show (mersenne (d+1)).Prime from mprime)).odd_of_ne_two (by omega)
  have mshape : 1+m = 2^(d+1) := by
    dsimp only [m]
    have h : 0 < (2:ℕ)^(d+1) := by positivity
    omega
  have twoMod : 2^(d+1) ≡ 2 [MOD 3] := by
    obtain ⟨j,hj⟩ := expOdd
    rw [hj,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using ((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j).mul_right 2
  have mres : m%3=1 := by change 2^(d+1)%3=2%3 at twoMod; omega
  obtain ⟨p,hp,dvd,small⟩ := short_parent_in_extension T hd ha large oddPrime closed uniqueParent ratio
  change m ∣ 1+p at dvd
  change 1+p < 8*m at small
  obtain ⟨k,hk⟩ := dvd
  have kbelow : k < 8 := by
    apply (Nat.mul_lt_mul_left mpos).mp
    simpa only [←hk,Nat.mul_comm m 8] using small
  have kpos : 0 < k := by
    by_contra! zero
    simp [show k=0 by omega] at hk
  have keven : Even k := by
    rcases Nat.even_or_odd k with he | ho
    · exact he
    · have prodOdd := modd.mul ho
      rw [←hk] at prodOdd
      have shiftEven : Even (1+p) := by simpa [Nat.add_comm 1] using ((oddPrime p hp).1.odd_of_ne_two (oddPrime p hp).2).add_one
      exact ((Nat.not_even_iff_odd.mpr prodOdd) shiftEven).elim
  have eq : k=2 ∨ k=4 ∨ k=6 := by obtain ⟨t,ht⟩ := keven; omega
  rcases eq with eq | eq | eq
  · rw [eq] at hk
    have power : (2:ℕ)^(d+2)= (2^(d+1))*2 := pow_succ 2 (d+1)
    have result : 2^(d+2)-3=p := by omega
    simpa only [result] using hp
  · rw [eq] at hk
    have divides3 : 3 ∣ p := by omega
    have deq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (oddPrime p hp).1).mp divides3
    have big := large p hp
    have pd : 2^2 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [eq] at hk
    exact (avoidThree p hp (show 3 ∣ 1+p by omega)).elim

/-- Every putative extension of an exponent congruent to six modulo ten forces
a multiple of eleven, larger than eleven, to be a prime. -/
theorem composite_second_of_six_mod_ten {d : ℕ} (res : d % 10 = 6) :
    ¬ (2^(d+2)-3).Prime := by
  have de : d+2 = 10*(d/10)+8 := by omega
  have cong : (2:ℕ)^(d+2) ≡ 3 [MOD 11] := by
    rw [de, pow_add, pow_mul]
    have one := ((show (2:ℕ)^10 ≡ 1 [MOD 11] by decide).pow (d/10)).mul_right ((2:ℕ)^8)
    apply (one.trans ?_)
    simpa only [one_pow,one_mul] using (show (2:ℕ)^8 ≡ 3 [MOD 11] by decide)
  have size : 2^8 ≤ (2:ℕ)^(d+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have dv : 11 ∣ 2^(d+2)-3 := by
    change 2^(d+2)%11 = 3%11 at cong
    omega
  intro prime
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) prime).mp dv
  omega

end UnitaryDyadic

/- Allocation of a factored source, following drdedge's merged
LeafArithmetic.partition_source, commit 3b18bad765339008102c06f8a7a18ac6f8b0dcf2. -/

namespace UnitaryDyadic
open Finset

theorem split_two_sources (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 2<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

/-- Partition a dyadic balance according to any factorization of its source.
The two resulting powers of two add to the full exponent. -/
theorem partition_binary (T : Finset ℕ) (F G k : ℕ)
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (balance : F*G*(∏ p ∈ T, (1+p)) = 2^k * (∏ p ∈ T,p)) :
    ∃ (L R : Finset ℕ) (s t : ℕ), Disjoint L R ∧ L∪R=T ∧ s+t=k ∧
      F*(∏ p ∈ L,(1+p)) = 2^s * (∏ p ∈ L,p) ∧
      G*(∏ p ∈ R,(1+p)) = 2^t * (∏ p ∈ R,p) := by
  have hpr (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 2 < p := by
    obtain ⟨pp,ne⟩ := prime p hp
    exact ⟨pp,lt_of_le_of_ne pp.two_le ne.symm⟩
  obtain ⟨L,R,dis,un,C,D,eq,first,last⟩ := split_two_sources T F G (2^k) hpr
    (by simpa only [Nat.add_comm 1] using balance)
  obtain ⟨s,_,cs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show C ∣ 2^k from eq ▸ dvd_mul_right C D)
  obtain ⟨t,_,dt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show D ∣ 2^k from eq ▸ dvd_mul_left D C)
  rw [cs,dt,← pow_add] at eq
  have sums := (Nat.pow_right_injective (by decide : 2 ≤ 2)) eq
  refine ⟨L,R,s,t,dis,un,sums,?_,?_⟩
  · simpa only [Nat.add_comm 1,cs] using first
  · simpa only [Nat.add_comm 1,dt] using last

end UnitaryDyadic
namespace UnitaryExtension
open scoped BigOperators

theorem fresh_closed {Q k : ℕ} {T : Finset ℕ} (primeT : ∀ q ∈ T, q.Prime)
    (bal : Q*(∏ p ∈ T, (1+p))=2^k*(∏ p ∈ T, p)) :
    ∀ p ∈ T, (∃ j : ℕ, 1+p=2^j) ∨ (∃ q ∈ T, q ∣ 1+p) := by
  intro p hp
  by_cases he : ordCompl[2] (1+p) = 1
  · left
    exact ⟨(1+p).factorization 2, by simpa [he] using (Nat.ordProj_mul_ordCompl_eq_self (1+p) 2).symm⟩
  · obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd he
    have q2 : q ≠ 2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hdiv
    have dq := hdiv.trans (Nat.ordCompl_dvd (1+p) 2)
    have dv := dvd_mul_of_dvd_right (dq.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1+t) hp)) Q
    rw [bal] at dv
    rcases hq.dvd_mul.mp dv with h | h
    · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)))
    · obtain ⟨t,ht,eq⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
      have et := (Nat.prime_dvd_prime_iff_eq hq (primeT t ht)).mp eq
      exact Or.inr ⟨q,et ▸ ht,dq⟩

theorem fresh_ratio {d a Q : ℕ} {T : Finset ℕ} (da : d ≤ a)
    (fac : 2^a+1=(2^d+1)*Q) (bal : Q*(∏ p ∈ T, (1+p)) = 2^(a-d)*(∏ p ∈ T, p)) :
    (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) := by
  have f : (2:ℚ)^a+1=(2^d+1)*Q := by exact_mod_cast fac
  have b : (Q:ℚ)*(∏ p ∈ T, (1+(p:ℚ)))=2^(a-d)*(∏ p ∈ T, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ℚ)) bal
  have split : (2:ℚ)^(a-d)*2^d=2^a := by rw [←pow_add,Nat.sub_add_cancel da]
  rw [Finset.prod_div_distrib]
  have pos : (0:ℚ) < ∏ p ∈ T, (1+(p:ℚ)) := Finset.prod_pos (by intros; positivity)
  simp_rw [add_comm (↑_ : ℚ) 1]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    _ = ((2:ℚ)^d+1)*2^d*(2^(a-d)*(∏ p ∈ T, (p:ℚ))) := by rw [←split]; ring
    _ = _ := by rw [←b, add_comm 1 ((2:ℚ)^a), f]; ring

theorem fresh_large {a d : ℕ} {T : Finset ℕ}
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    ∀ p ∈ T, 2^d < p := by
  intro p hp
  let f : ℕ → ℚ := fun q => q/(q+1)
  have e : (∏ q ∈ T.erase p, f q) ≤ 1 :=
    Finset.prod_le_one (by intros; dsimp [f]; positivity) (by intro q _; dsimp [f]; apply (div_le_one (by positivity)).mpr; linarith)
  have prodle : (∏ q ∈ T, f q) ≤ f p := by
    rw [←Finset.prod_erase_mul T f hp]; exact mul_le_of_le_one_left (by dsimp [f]; positivity) e
  change (∏ q ∈ T, (q:ℚ)/(q+1)) ≤ (p:ℚ)/(p+1) at prodle
  have lt : (2:ℚ)^d/(2^d+1) < ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [show 0 < (2:ℚ)^d*(2^d+1) by positivity]
  rw [ratio] at prodle
  have h := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (lt.trans_le prodle)
  have comp : (2:ℚ)^d < p := by linarith
  exact_mod_cast comp


end UnitaryExtension
namespace NeutralExtension
private theorem child_of_fresh {Q k p q : ℕ} {T : Finset ℕ} (pr : ∀ z ∈ T, z.Prime)
    (bal : Q*(∏ z ∈ T, (1+z))=2^k*(∏ z ∈ T, z))
    (hp : p ∈ T) (hq : q.Prime) (q2 : q ≠ 2) (dv : q ∣ 1+p) : q ∈ T := by
  have div := dvd_mul_of_dvd_right (dv.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1+z) hp)) Q
  rw [bal] at div
  rcases hq.dvd_mul.mp div with h|h
  · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)))
  · obtain ⟨t,ht,e⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    exact ((Nat.prime_dvd_prime_iff_eq hq (pr t ht)).mp e) ▸ ht


private theorem source_baseline {d a F s : ℕ} {T : Finset ℕ} (da : d≤a)
    (prime : ∀ q ∈ T, q.Prime) (factor : 2^a+1=(2^d+1)*F)
    (group : F*(∏ q ∈ T, (1+q)) = 2^s*(∏ q ∈ T, q)) : a-d ≤ s := by
  have pos : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q h => (prime q h).pos)
  have inc : ∏ q ∈ T, q ≤ ∏ q ∈ T, (1+q) := Finset.prod_le_prod' fun q _ => by omega
  have lim : F ≤ 2^s := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq group) pos
  by_contra! hs
  have small : s+1+d ≤ a := by omega
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) small
  change 2^(s+1+d) ≤ (2:ℕ)^a at powers
  rw [pow_add,pow_succ] at powers
  have enough := Nat.mul_le_mul_right (2^d+1) lim
  have one : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
  nlinarith only [factor,powers,enough, Nat.mul_le_mul_left (2^s) one]

end NeutralExtension
namespace NeutralExtension

theorem split {d a j k : ℕ} (_hd : 0 < d) (oj : Odd j) (ok : Odd k)
    (ha : a=(d*j)*k) (h : (fun (d a : ℕ) => ∃ (Q : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧ Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) d a) : (fun (d a : ℕ) => ∃ (Q : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧ Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) d (d*j) ∧ (fun (d a : ℕ) => ∃ (Q : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧ Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) (d*j) a := by
  obtain ⟨Q,T,pr,factor,bal⟩ := h
  have dm : d ≤ d*j := Nat.le_mul_of_pos_right _ oj.pos
  have ma : d*j ≤ a := ha ▸ Nat.le_mul_of_pos_right _ ok.pos
  obtain ⟨F,f⟩ : 2^d+1 ∣ (2^(d*j)+1:ℕ) := by
    simpa only [one_pow,←pow_mul] using oj.nat_add_dvd_pow_add_pow (2^d) 1
  obtain ⟨G,g⟩ : 2^(d*j)+1 ∣ (2^a+1:ℕ) := by
    rw [ha]; simpa only [one_pow,←pow_mul] using ok.nat_add_dvd_pow_add_pow (2^(d*j)) 1
  have qe : Q=F*G := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^d+1)
    rw [factor,g,f,Nat.mul_assoc]
  rw [qe] at bal
  obtain ⟨L,R,s,t,_,union,add,left,right⟩ := UnitaryDyadic.partition_binary T F G (a-d) pr bal
  have pl (p) (hp : p ∈ L) := pr p (union ▸ Finset.mem_union_left R hp)
  have rr (p) (hp : p ∈ R) := pr p (union ▸ Finset.mem_union_right L hp)
  have low := source_baseline dm (fun q h' => (pl q h').1) f left
  have high := source_baseline ma (fun q h' => (rr q h').1) g right
  exact ⟨⟨F,L,pl,f.symm,(show s=d*j-d by omega) ▸ left⟩,
         ⟨G,R,rr,g.symm,(show t=a-d*j by omega) ▸ right⟩⟩

private theorem one_parent {Q k : ℕ} {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime ∧ p≠2)
    (bal : Q*(∏ p ∈ T, (1+p))=2^k*(∏ p ∈ T, p)) (q : ℕ) (hq : q∈T)
    (p : ℕ) (hp : p∈T) (r : ℕ) (hr : r∈T) (dp : q∣1+p) (dr : q∣1+r) : p=r := by
  classical
  by_contra ne
  have hqr := (pr q hq).1
  have fs : ({p,r} : Finset ℕ) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have dd : q^2 ∣ ∏ p ∈ T, (1+p) := by
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset (f:=fun z : ℕ => 1+z) _ _ fs)
    simpa [ne,pow_two] using Nat.mul_dvd_mul dp dr
  have full := dvd_mul_of_dvd_right dd Q
  rw [bal] at full
  have cop := (Nat.coprime_primes hqr Nat.prime_two).mpr (pr q hq).2
  have inT : q^2 ∣ ∏ z ∈ T, z := ((cop.pow_left 2).pow_right k).dvd_of_dvd_mul_left full
  have nz : ∏ z ∈ T, z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z h => (pr z h).1.ne_zero
  have fac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hqr.ne_zero) nz).mpr inT q
  rw [hqr.factorization_pow,Finsupp.single_eq_same, Nat.factorization_prod (fun z h => (pr z h).1.ne_zero),Finsupp.finsetSum_apply] at fac
  have val : (∑ z ∈ T, z.factorization q) = ∑ z ∈ T, (if z=q then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [(pr z hz).1.factorization,Finsupp.single_apply]
  rw [val,Finset.sum_ite_eq'] at fac
  simp [hq] at fac

theorem forced_pair {d a : ℕ} (hd : 5≤d) (ha : 3*d≤a) (n : (fun (d a : ℕ) => ∃ (Q : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧ Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) d a) :
    (d+1).Prime ∧ (2^(d+2)-3 : ℕ).Prime := by
  obtain ⟨Q,T,pr,fac,bal⟩ := n
  have rat := UnitaryExtension.fresh_ratio (by omega) fac.symm bal
  have large := UnitaryExtension.fresh_large rat
  have closed := UnitaryExtension.fresh_closed (fun z hz => (pr z hz).1) bal
  have uniq := one_parent pr bal
  have no3 (p) (hp : p∈T) (dv : 3 ∣ 1+p) : False := by
    have small := child_of_fresh (fun z hz => (pr z hz).1) bal hp (by decide : Nat.Prime 3) (by decide) dv
    have := large 3 small
    have : 32 ≤ (2:ℕ)^d := (Nat.pow_le_pow_right (by decide) hd : 2^5 ≤ (2:ℕ)^d)
    omega
  have one := UnitaryDyadic.forced_mersenne_in_extension T (by omega) ha large pr closed uniq rat
  have two := UnitaryDyadic.forced_second_prime T hd ha large pr closed uniq no3 rat
  exact ⟨Nat.Prime.of_mersenne (pr _ one).1,(pr _ two).1⟩
end NeutralExtension

/- A two-factor refinement of Defant’s height sieve for arbitrary fixed odd cores. The cancellation and one-base lower bounds are due to @ubuwaits, fixed-core notes sections 5–6, commit 3956165ebd. -/


/-
# Additive dyadic height on positive integers

The successor recurrence specializes the terminal weights introduced by
Pixelstorm44 in upstream commit 0ce76ed93f. Here the prime 2 has weight one
and the first odd prime follows the same recurrence as every other odd prime.
-/

namespace UnitaryDyadic

/-- The weights are pinned by their values on 2 and on the successor of every odd
prime. The resulting height gives an exponential upper bound for each integer. -/
theorem exists_height : ∃ h : ℕ → ℕ, h 2 = 1 ∧
    (∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n) ∧
    (∀ p : ℕ, p.Prime → 2 < p → h (p+1) = h p) ∧
    (∀ n : ℕ, n ≠ 0 → n ≤ 2^(h n)) := by
  let step (p : ℕ) (prior : (q : ℕ) → q < p → ℕ) :=
    if hp : 2 < p then
      1 + (((p+1)/2).primeFactorsList.attach.map fun q =>
        prior q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega)).sum
    else 1
  let w : ℕ → ℕ := fun p => Nat.strongRecOn p step
  let h : ℕ → ℕ := fun n => (n.primeFactorsList.map w).sum
  have unroll (p : ℕ) : w p = step p (fun q _ => w q) := Nat.strongRecOn_eq step p
  have hprime {p : ℕ} (hp : p.Prime) : h p = w p := by
    simp [h, Nat.primeFactorsList_prime hp]
  have htwo : h 2 = 1 := by
    rw [hprime Nat.prime_two, unroll]
    simp [step]
  have hadd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : h (m*n) = h m + h n := by
    simpa [h] using ((Nat.perm_primeFactorsList_mul hm hn).map w).sum_eq
  have wstep {p : ℕ} (hp : 2 < p) : w p = 1 + h ((p+1)/2) := by
    rw [unroll]
    simp [step, hp, h]
  refine ⟨h, htwo, fun _ _ => hadd, ?_, ?_⟩
  · intro p hp hl
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    have he : p + 1 = 2 * ((p + 1)/2) := by omega
    calc
      h (p+1) = h (2*((p+1)/2)) := congrArg h he
      _ = 1 + h ((p+1)/2) := by rw [hadd (by decide) (by omega), htwo]
      _ = h p := by rw [hprime hp, wstep hl]
  · have bound (l : List ℕ) (hb : ∀ q ∈ l, q ≤ 2^w q) : l.prod ≤ 2^(l.map w).sum := by
      induction l with
      | nil => simp
      | cons q l ih =>
        have hl := ih (fun t ht => hb t (List.mem_cons_of_mem q ht))
        simpa [pow_add] using Nat.mul_le_mul (hb q List.mem_cons_self) hl
    have primeBound (p : ℕ) (hp : p.Prime) : p ≤ 2^w p := by
      induction p using Nat.strong_induction_on with
      | h p ih =>
        by_cases hl : 2 < p
        · have hb := bound ((p+1)/2).primeFactorsList fun q hq =>
            ih q (by have := Nat.le_of_mem_primeFactorsList hq; omega) (Nat.prime_of_mem_primeFactorsList hq)
          rw [Nat.prod_primeFactorsList (by omega)] at hb
          change (p+1)/2 ≤ 2 ^ h ((p+1)/2) at hb
          rw [wstep hl, Nat.pow_add]
          omega
        · have eqtwo : p = 2 := by have := hp.two_le; omega
          subst p
          rw [← hprime Nat.prime_two, htwo]
          decide
    intro n hn
    have hb := bound n.primeFactorsList fun q hq => primeBound q (Nat.prime_of_mem_primeFactorsList hq)
    rwa [Nat.prod_primeFactorsList hn] at hb

end UnitaryDyadic


namespace UnitaryDyadic

/- The factorization through pair_identity is from @Rexarrior, reduction R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.R2. -/
/- Divisor-product lemmas adapted from @wtho704's Erdos1052Mersenne,
commit 420bc34fd939a27ce9b3a7270a2b36f474537ee4, note 211040. -/
private theorem divisors_double {m : ℕ} (hm : Odd m) :
    (2 * m).divisors = m.divisors ∪ m.divisors.image (fun d => 2 * d) := by
  ext d
  have hm0 := hm.pos.ne'
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors, mul_ne_zero (by decide : 2 ≠ 0) hm0,
    hm0, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro h
    by_cases hd : 2 ∣ d
    · obtain ⟨c, rfl⟩ := hd
      exact Or.inr ⟨c, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h, rfl⟩
    · exact Or.inl ((Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h)
  · rintro (hd | ⟨j, hj, rfl⟩)
    · exact hd.mul_left _
    · exact Nat.mul_dvd_mul_left 2 hj

private theorem disjoint_divisors_double {m : ℕ} (hm : Odd m) :
    Disjoint m.divisors (m.divisors.image (fun d => 2 * d)) := by
  rw [Finset.disjoint_left]
  intro d hd hm'
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hm'
  exact hm.not_two_dvd_nat ((dvd_mul_right 2 e).trans (Nat.dvd_of_mem_divisors hd))

/-- A positive integer factor in the cyclotomic decomposition. -/

private theorem cyc_product {x n : ℕ} (hx : 0 < x) (hn : 0 < n) :
    ∏ d ∈ n.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x d = x ^ n - 1 := by
  have h := congrArg (Polynomial.eval (x : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h
  have hp : 1 ≤ x ^ n := Nat.pow_pos hx
  calc
    ∏ d ∈ n.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x d =
        (∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs :=
      (map_prod Int.natAbsHom _ _).symm
    _ = ((x : ℤ) ^ n - 1).natAbs := congrArg Int.natAbs h
    _ = x ^ n - 1 := by
      rw [← Nat.cast_pow, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, ← Int.ofNat_sub hp]
      rfl

theorem odd_cyc_product {x m : ℕ} (hx : 1 < x) (hm : Odd m) :
    ∏ d ∈ m.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2 * d) = x ^ m + 1 := by
  have h := cyc_product (x := x) (n := 2*m) (by omega) (Nat.mul_pos (by decide) hm.pos)
  rw [divisors_double hm, Finset.prod_union (disjoint_divisors_double hm),
    Finset.prod_image (by intro d _ e _ h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h),
    cyc_product (by omega) hm.pos] at h
  have hx' : 1 < x ^ m := Nat.one_lt_pow hm.pos.ne' hx
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x ^ m - 1)
  rw [h, mul_comm 2 m, pow_mul]
  simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two (x^m) 1


private theorem prime_pair_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).divisors = {1,p,q,p*q} := by
  ext d
  simp only [Nat.divisors_mul, Finset.mem_mul, hp.divisors, hq.divisors,
    Finset.mem_insert, Finset.mem_singleton]
  aesop (add simp [mul_one, one_mul])

theorem pair_identity {x p q : ℕ} (hx : 1 < x)
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hd : p ≠ q) :
    (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)) * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1) := by
  have h1 := odd_cyc_product hx (show Odd 1 by decide)
  have h2 := odd_cyc_product hx hop
  have h3 := odd_cyc_product hx hoq
  have h4 := odd_cyc_product hx (hop.mul hoq)
  have hn : 1 ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  have hpq : p ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  have hqp : q ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  simp at h1
  rw [hp.divisors] at h2
  rw [hq.divisors] at h3
  rw [prime_pair_divisors hp hq] at h4
  simp [hp.ne_one.symm, hq.ne_one.symm, hn, hpq, hqp, hd] at h2 h3 h4
  rw [← h2, ← h3, ← h4, ← h1]
  ring

/-- The pair factor strictly exceeds its leading power for every integer base at least two. -/
theorem pair_above {x p q f : ℕ} (hx : 2 ≤ x) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (eqn : f * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1)) :
    x^((p-1)*(q-1)) < f := by
  let l := (p-1)*(q-1)
  let k := p+q-1
  have pp : p-1+1=p := by omega
  have qq : q-1+1=q := by omega
  have lk : l+k = p*q := by
    dsimp [l,k]
    have z := congrArg₂ Nat.mul pp qq
    nlinarith [show p+q-1+1=p+q by omega]
  have h4 (j : ℕ) (hj : 3 ≤ j) : 4 ≤ x^(j-1) := by
    calc 4 = 2^2 := by decide
         _ ≤ x^2 := Nat.pow_le_pow_left hx _
         _ ≤ x^(j-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hP : 4*x^p ≤ x^k := by
    rw [show k=q-1+p by dsimp [k]; omega, pow_add]
    exact Nat.mul_le_mul_right _ (h4 q hq)
  have hQ : 4*x^q ≤ x^k := by
    rw [show k=p-1+q by dsimp [k]; omega, pow_add]
    exact Nat.mul_le_mul_right _ (h4 p hp)
  have hpos : 0 < x^p := pow_pos (by omega) _
  have small : x^p+x^q+1 < x^k := by omega
  have mulsmall := Nat.mul_lt_mul_of_pos_left small (pow_pos (by omega : 0<x) l)
  have hv : x^l*(x^p*x^q)=x^(p*q)*x := by
    rw [←pow_add, ←pow_add, ←pow_succ]
    congr 1
    have : k+1=p+q := by dsimp [k]; omega
    omega
  rw [←pow_add, lk] at mulsmall
  by_contra! bad
  have le := Nat.mul_le_mul_right ((x^p+1)*(x^q+1)) bad
  rw [eqn] at le
  change f ≤ x^l at bad
  nlinarith only [le, mulsmall, hv]

/-- Excess height is monotone along odd multiples of the exponent. -/
theorem excess_mono (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    {d m : ℕ} (_hd : 0 < d) (hm : Odd m) :
    h (2^d+1) - d ≤ h (2^(d*m)+1) - d*m := by
  have dv : 2^d+1 ∣ (2^(d*m)+1 : ℕ) := by
    simpa only [one_pow, ←pow_mul] using hm.nat_add_dvd_pow_add_pow (2^d) 1
  obtain ⟨t, ht⟩ := dv
  have htpos : 0 < t := by by_contra! hz; simp [show t=0 by omega] at ht
  have md : d ≤ d*m := Nat.le_mul_of_pos_right _ hm.pos
  have powid : (2:ℕ)^(d*m) = 2^d * 2^(d*m-d) := by rw [←pow_add]; congr 1; omega
  have lb : d*m-d ≤ h t := by
    by_contra! hh
    have powle := Nat.pow_le_pow_right (n:=2) (by decide) (show h t+1 ≤ d*m-d by omega)
    rw [pow_succ] at powle
    have bt := bound t htpos.ne'
    have pd : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
    rw [powid] at ht
    nlinarith only [ht, bt, Nat.mul_le_mul_left (2^d) powle, Nat.mul_le_mul_left (2^d) bt, Nat.mul_le_mul_right t pd]
  rw [ht, add _ _ (by positivity) htpos.ne']
  omega

/-- Introducing two distinct odd prime factors costs one additional unit even after
the two separate one-prime contributions have been charged. -/
theorem excess_mixed (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    {d p q : ℕ} (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (ne : p ≠ q) :
    (h (2^(d*p)+1)-d*p) + (h (2^(d*q)+1)-d*q) + 1 ≤
      (h (2^(d*p*q)+1)-d*p*q) + (h (2^d+1)-d) := by
  let x : ℕ := 2^d
  let f := ((Polynomial.cyclotomic (2*(p*q)) ℤ).eval (x : ℤ)).natAbs
  have hx : 2 ≤ x := Nat.one_lt_pow hd.ne' (by decide)
  have ep := pair_identity (x:=x) hx hp hq op oq ne
  change f * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1) at ep
  have pp : 3 ≤ p := by have := hp.two_le; rcases op with ⟨i,hi⟩; omega
  have qq : 3 ≤ q := by have := hq.two_le; rcases oq with ⟨i,hi⟩; omega
  have below := pair_above hx pp qq ep
  have hf : f ≠ 0 := by omega
  have high : d*((p-1)*(q-1)) < h f := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]; exact below.trans_le (bound f hf)
  have e := congrArg h ep
  rw [add _ _ hf (by positivity), add _ _ (by positivity) (by positivity),
    add _ _ (by positivity) (by positivity)] at e
  dsimp [x] at e
  simp only [←pow_mul, ←Nat.mul_assoc] at e
  have each (t : ℕ) : t < h (2^t+1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    exact (Nat.lt_succ_self _).trans_le (bound _ (by positivity))
  have algebra : d*((p-1)*(q-1)) + (d*p+d*q) = d*p*q+d := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  have A := each (d*p)
  have B := each (d*q)
  have C := each (d*p*q)
  have D := each d
  omega

end UnitaryDyadic

namespace NeutralHeight

/-- A plateau of dyadic excess over an odd multiplication admits at most
one prime in the multiplier, and cannot cross a distinct odd prime in the base. -/
theorem prime_labels (E : ℕ → ℕ)
    (mono : ∀ u n : ℕ, 0<u → Odd n → E u ≤ E (u*n))
    (mixed : ∀ u p q : ℕ, 0<u → p.Prime → Odd p → q.Prime → Odd q → p≠q →
      E (u*p)+E (u*q)+1 ≤ E (u*p*q)+E u)
    {b m : ℕ} (hb : 0<b) (hm : Odd m) (flat : E (b*m)=E b) :
    (∀ p q : ℕ, p.Prime → q.Prime → p∣m → q∣m → p=q) ∧
    (∀ s q : ℕ, s.Prime → Odd s → q.Prime → s∣b → q∣m → s=q) := by
  have stay (n : ℕ) (div : n∣m) : E (b*n) = E b := by
    have oddn := hm.of_dvd_nat div
    obtain ⟨t, eqn⟩ := div
    have oddt := hm.of_dvd_nat (eqn ▸ dvd_mul_left t n)
    have ub := mono (b*n) t (Nat.mul_pos hb oddn.pos) oddt
    rw [Nat.mul_assoc,←eqn,flat] at ub
    exact le_antisymm ub (mono b n hb oddn)
  constructor
  · intro p q pp pq pd qd
    by_contra ne
    have both := ((Nat.coprime_primes pp pq).mpr ne).mul_dvd_of_dvd_of_dvd pd qd
    have step := mixed b p q hb pp (hm.of_dvd_nat pd) pq (hm.of_dvd_nat qd) ne
    rw [stay p pd,stay q qd,Nat.mul_assoc,stay _ both] at step
    omega
  · intro s q ps os pq sb qd
    by_contra ne
    obtain ⟨u,eqn⟩ := sb
    have hu : 0<u := by by_contra! hz; simp [show u=0 by omega] at eqn; omega
    have ub : u*s=b := by rw [eqn,Nat.mul_comm]
    have step := mixed u s q hu ps os pq (hm.of_dvd_nat qd) ne
    rw [ub,stay q qd] at step
    have base := mono u q hu (hm.of_dvd_nat qd)
    omega

theorem plateau (h : ℕ→ℕ) (two : h 2=1)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y)=h x+h y)
    (shift : ∀ p, p.Prime → 2<p → h (p+1)=h p)
    (bound : ∀ n, n≠0 → n ≤ 2^h n) {b m Q : ℕ} {T : Finset ℕ}
    (hm : Odd m) (prime : ∀ p ∈ T, p.Prime ∧ p≠2)
    (quotient : (2^b+1)*Q=2^(b*m)+1)
    (balance : Q*(∏ p ∈ T, (1+p))=2^(b*m-b)*(∏ p ∈ T,p)) :
    h (2^(b*m)+1)-b*m=h (2^b+1)-b := by
  have posQ : Q≠0 := by rintro rfl; simp at quotient
  have one : h 1=0 := by have eqn := add 1 1 (by decide) (by decide); simp at eqn; omega
  have twopow (j : ℕ) : h (2^j)=j := by
    induction j with
    | zero => simpa using one
    | succ j ih => rw [pow_succ, add _ _ (by positivity) (by decide),ih,two]
  have sprod (S : Finset ℕ) (f : ℕ→ℕ) (nz : ∀ p∈ S, f p ≠ 0) :
      h (∏ p∈S,f p)=∑ p∈S,h (f p) := by
    induction S using Finset.induction_on with
    | empty => simpa using one
    | @insert p S hn ih =>
      have rest : ∀ q∈S, f q ≠ 0 := fun q mem => nz q (Finset.mem_insert_of_mem mem)
      rw [Finset.prod_insert hn,Finset.sum_insert hn,add _ _ (nz p (Finset.mem_insert_self ..))
        (Finset.prod_ne_zero_iff.mpr rest), ih rest]
  have np : ∀ p∈T, p ≠ 0 := fun p mem => (prime p mem).1.ne_zero
  have ns : ∀ p∈T, 1+p ≠ 0 := fun _ _ => by omega
  have hb := congrArg h balance
  rw [add _ _ posQ (Finset.prod_ne_zero_iff.mpr ns),
    add _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr np),
    sprod T (fun p=>1+p) ns,sprod T (fun p=>p) np,twopow] at hb
  have se : (∑ p∈T,h (1+p))=∑ p∈T,h p := by
    apply Finset.sum_congr rfl
    intro p mem
    obtain ⟨pp,n2⟩ := prime p mem
    rw [Nat.add_comm 1 p,shift p pp (by have := pp.two_le; omega)]
  rw [se] at hb
  have hq := congrArg h quotient
  rw [add _ _ (by positivity) posQ] at hq
  have low : b<h (2^b+1) := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.lt_succ_self _).trans_le (bound _ (by positivity)))
  have bm := Nat.le_mul_of_pos_right b hm.pos
  omega

/-- Every nontrivial pure neutral tail has a single prime direction; the same
prime contains the entire odd part of its starting exponent. -/
theorem exponent_shape {b m Q : ℕ} {T : Finset ℕ}
    (hb : 0<b) (hm : 1 < m) (odd : Odd m)
    (prime : ∀ p∈T, p.Prime ∧ p≠2)
    (quotient : (2^b+1)*Q=2^(b*m)+1)
    (balance : Q*(∏ p∈T,(1+p))=2^(b*m-b)*(∏ p∈T,p)) :
    ∃ q e j k : ℕ, q.Prime ∧ Odd q ∧ 0<e ∧ m=q^e ∧ b=2^j*q^k := by
  obtain ⟨h,two,add,shift,bound⟩ := UnitaryDyadic.exists_height
  let E := fun n => h (2^n+1)-n
  have mon : ∀ d n : ℕ, 0<d → Odd n → E d ≤ E (d*n) :=
    fun _ _ hd hn => UnitaryDyadic.excess_mono h add bound hd hn
  have mix : ∀ d p q : ℕ, 0<d → p.Prime → Odd p → q.Prime → Odd q → p≠q →
      E (d*p)+E (d*q)+1 ≤ E (d*p*q)+E d :=
    fun _ _ _ hd pp op pq oq ne => UnitaryDyadic.excess_mixed h add bound hd pp pq op oq ne
  have labels := prime_labels E mon mix hb odd (plateau h two add shift bound odd prime quotient balance)
  obtain ⟨q,pq,qd⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have mpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : m≠0)
    (fun {r} pr rd => labels.1 r q pr pq rd qd)
  let v := ordCompl[2] b
  have vp : v ≠ 0 := (Nat.ordCompl_pos 2 hb.ne').ne'
  have bv := Nat.ordCompl_dvd b 2
  have vpow : v=q^v.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd vp
    (fun {r} pr rd => labels.2 r q pr (pr.odd_of_ne_two (by
      rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two hb.ne' rd)) pq (rd.trans bv) qd)
  refine ⟨q,m.primeFactorsList.length,b.factorization 2,v.primeFactorsList.length,
    pq,odd.of_dvd_nat qd,?_,mpow,?_⟩
  · by_contra! hz
    rw [show m.primeFactorsList.length=0 by omega,pow_zero] at mpow
    omega
  · calc
      b = ordProj[2] b * v := (Nat.ordProj_mul_ordCompl_eq_self b 2).symm
      _ = 2^b.factorization 2*q^v.primeFactorsList.length := congrArg (_*·) vpow

end NeutralHeight
namespace UnitaryDyadic

/-- The base of an extension cannot be 2 modulo 3, or 1 or 4 modulo 5.
The first and last residues kill the Mersenne index and the middle
residue kills the next forced prime modulo 11 at an even base. -/
private theorem power_residues_closed :
    ∀ (q r : Fin 15), r.val ∈ (fun q : ℕ => (Finset.range 5).image (fun j => q^j % 15)) q.val →
      (r.val * q.val) % 15 ∈ (fun q : ℕ => (Finset.range 5).image (fun j => q^j % 15)) q.val := by decide

private theorem power_residue_mem (q i : ℕ) : q^i % 15 ∈ (fun q : ℕ => (Finset.range 5).image (fun j => q^j % 15)) (q%15) := by
  induction i with
  | zero => exact Finset.mem_image.mpr ⟨0,by decide,by simp⟩
  | succ i ih =>
    let b : Fin 15 := ⟨q%15,Nat.mod_lt _ (by decide)⟩
    let r : Fin 15 := ⟨q^i%15,Nat.mod_lt _ (by decide)⟩
    have step := power_residues_closed b r ih
    rw [pow_succ,Nat.mul_mod]
    exact step

set_option maxRecDepth 8000 in
private theorem consecutive_residue_table :
    ∀ (q h t : Fin 15), q.val%3 ≠ 0 → (q.val%5 ≠ 0 ∨ q.val%3=2) →
      h.val ∈ (fun q : ℕ => (Finset.range 5).image (fun j => q^j % 15)) 2 → t.val ∈ (fun q : ℕ => (Finset.range 5).image (fun j => q^j % 15)) q.val →
      (fun x : ℕ => x%3=2 ∨ x%5=1 ∨ x%5=4) (h.val*t.val) ∨ (fun x : ℕ => x%3=2 ∨ x%5=1 ∨ x%5=4) (h.val*t.val*q.val) := by decide

private theorem forbidden_of_mod_eq {x y : ℕ} (eq : x ≡ y [MOD 15])
    (bad : (fun x : ℕ => x%3=2 ∨ x%5=1 ∨ x%5=4) x) : (fun x : ℕ => x%3=2 ∨ x%5=1 ∨ x%5=4) y := by
  have three := eq.of_dvd (by decide : 3 ∣ 15)
  have five := eq.of_dvd (by decide : 5 ∣ 15)
  dsimp only at bad ⊢
  change x%3=y%3 at three
  change x%5=y%5 at five
  omega

private theorem prime_failure {x : ℕ} (bound : 5 ≤ x) (evenX : Even x)
    (bad : (fun x : ℕ => x%3=2 ∨ x%5=1 ∨ x%5=4) x) :
    ¬ ((x+1).Prime ∧ (2^(x+2)-3).Prime) := by
  intro both
  rcases bad with res | res | res
  · have divisor : 3 ∣ x+1 := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three both.1).mp divisor
    omega
  · have six : x%10=6 := by obtain ⟨k,hk⟩ := evenX; omega
    exact composite_second_of_six_mod_ten six both.2
  · have divisor : 5 ∣ x+1 := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) both.1).mp divisor
    omega

/-- No power of two from eight upwards can be a base. -/
theorem binary_base_impossible (s : ℕ) (bound : 5 ≤ 2^s) :
    ¬ (((2^s:ℕ)+1).Prime ∧ (2^(2^s+2)-3).Prime) := by
  have nonzero : s≠0 := by rintro rfl; norm_num at bound
  have evenX : Even ((2:ℕ)^s) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) nonzero
  have table : ∀ r : Fin 15, r.val ∈ (fun q : ℕ => (Finset.range 5).image (fun j => q^j % 15)) 2 → (fun x : ℕ => x%3=2 ∨ x%5=1 ∨ x%5=4) r.val := by decide
  have mem := power_residue_mem 2 s
  have h := table ⟨2^s%15,Nat.mod_lt _ (by decide)⟩ mem
  exact prime_failure bound evenX (forbidden_of_mod_eq (Nat.mod_modEq _ _) h)

/-- Two consecutive bases differing by one factor q cannot both pass the
first two forced-prime tests. Here q is any prime other than three. -/
theorem consecutive_bases_impossible (s t q : ℕ) (pq : q.Prime) (q3 : q ≠ 3)
    (bound : 5 ≤ 2^s*q^t) (evenX : Even (2^s*q^t)) :
    let x := 2^s*q^t
    ¬ (((x+1).Prime ∧ (2^(x+2)-3).Prime) ∧
      ((x*q+1).Prime ∧ (2^(x*q+2)-3).Prime)) := by
  let h : Fin 15 := ⟨2^s%15,Nat.mod_lt _ (by decide)⟩
  let b : Fin 15 := ⟨q%15,Nat.mod_lt _ (by decide)⟩
  let t' : Fin 15 := ⟨q^t%15,Nat.mod_lt _ (by decide)⟩
  have ne3 : q%3 ≠ 0 := fun hh =>
    q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp (Nat.dvd_of_mod_eq_zero hh)).symm
  have type5 : q%5 ≠ 0 ∨ q%3=2 := by
    by_cases h5 : q%5=0
    · have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pq).mp (Nat.dvd_of_mod_eq_zero h5)
      exact Or.inr (by rw [←e])
    · exact Or.inl h5
  have h3 : b.val%3=q%3 := Nat.mod_mod_of_dvd q (by decide)
  have h5 : b.val%5=q%5 := Nat.mod_mod_of_dvd q (by decide)
  have either := consecutive_residue_table b h t' (h3 ▸ ne3)
    (by rwa [h3,h5]) (power_residue_mem 2 s) (power_residue_mem q t)
  have eq : h.val*t'.val ≡ 2^s*q^t [MOD 15] :=
    (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
  intro x both
  rcases either with failure | failure
  · exact prime_failure bound evenX (forbidden_of_mod_eq eq failure) both.1
  · have pos := Nat.le_mul_of_pos_right (2^s*q^t) pq.pos
    exact prime_failure (bound.trans pos) (evenX.mul_right q)
      (forbidden_of_mod_eq (eq.mul (Nat.mod_modEq q 15)) failure) both.2

end UnitaryDyadic
namespace UnitaryDyadic

/-- The multiplier is the unique odd prime divisor of the base. -/
theorem unique_multiplier {N : ℕ → ℕ → Prop}
    (split_interval : ∀ {d a j k : ℕ}, 0 < d → Odd j → Odd k →
      a=(d*j)*k → N d a → N d (d*j) ∧ N (d*j) a)
    (pair_at : ∀ {d a : ℕ}, 5≤d → 3*d≤a → N d a →
      (d+1).Prime ∧ (2^(d+2)-3 : ℕ).Prime)
    {b m : ℕ} (start : 5≤b) (no3 : ¬ 3∣m) (n : N b (b*m))
    (shape : ∃ q e s t : ℕ, q.Prime ∧ Odd q ∧ 0<e ∧ m=q^e ∧ b=2^s*q^t) :
    m.Prime ∧ Odd m ∧ m∣b ∧
      ∀ r : ℕ, r.Prime → Odd r → r∣b → r=m := by
  obtain ⟨q,e,s,t,pq,oq,ep,rfl,base⟩ := shape
  cases e with
  | zero => omega
  | succ f =>
    have three : 3≤q := by
      have lo := pq.two_le
      obtain ⟨r,eqn⟩ := oq
      omega
    have divides : q ∣ q^(f+1) := dvd_pow_self q (by omega)
    have q3 : q≠3 := fun eqn => no3 (eqn ▸ divides)
    have lo := three.trans (Nat.le_of_dvd (pow_pos pq.pos _) divides)
    have gap : 3*b ≤ b*q^(f+1) := by
      rw [Nat.mul_comm 3 b]
      exact Nat.mul_le_mul_left _ lo
    have first := pair_at start gap n
    have evenB : Even b := by
      obtain ⟨r,eqn⟩ := first.1.odd_of_ne_two (by omega)
      exact ⟨r,by omega⟩
    have one : f=0 := by
      by_contra nz
      have htop : b*q^(f+1)=(b*q)*q^f := by rw [pow_succ]; ring
      have next := (split_interval (by omega : 0<b) oq (oq.pow (n:=f)) htop n).2
      have further := three.trans (Nat.le_of_dvd (pow_pos pq.pos _) (dvd_pow_self q nz))
      have gap' : 3*(b*q) ≤ b*q^(f+1) := by
        rw [htop,Nat.mul_comm 3 (b*q)]
        exact Nat.mul_le_mul_left _ further
      have second := pair_at (start.trans (Nat.le_mul_of_pos_right _ pq.pos)) gap' next
      have excluded := consecutive_bases_impossible s t q pq q3 (base ▸ start) (base ▸ evenB)
      rw [←base] at excluded
      exact excluded ⟨first,second⟩
    subst f
    rw [pow_one]
    by_cases z : t=0
    · subst t
      simp only [pow_zero,mul_one] at base
      exact False.elim (binary_base_impossible s (base ▸ start) (base ▸ first))
    · have qb : q∣b := base ▸ dvd_mul_of_dvd_right (dvd_pow_self q z) (2^s)
      refine ⟨pq,oq,qb,?_⟩
      intro r pr oddr rb
      rw [base] at rb
      rcases pr.dvd_mul.mp rb with two | qpow
      · have rt := pr.dvd_of_dvd_pow two
        have eqn := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp rt
        exact False.elim ((by decide : ¬Odd (2:ℕ)) (eqn ▸ oddr))
      · exact (Nat.prime_dvd_prime_iff_eq pr pq).mp (pr.dvd_of_dvd_pow qpow)

end UnitaryDyadic
/-- A proper neutral extension picks out the unique odd prime dividing its base. -/
theorem NeutralExtension.unique_extension_multiplier {b m : ℕ} (hb : 5 ≤ b)
    (large : 1 < m) (odd : Odd m) (no3 : ¬ 3 ∣ m) (ext : (fun (d a : ℕ) => ∃ (Q : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧ Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) b (b*m)) :
    m.Prime ∧ Odd m ∧ m ∣ b ∧ ∀ r : ℕ, r.Prime → Odd r → r ∣ b → r=m := by
  obtain ⟨Q,D,pr,seed,bal⟩ := ext
  exact UnitaryDyadic.unique_multiplier @NeutralExtension.split @NeutralExtension.forced_pair
    hb no3 ⟨Q,D,pr,seed,bal⟩ (NeutralHeight.exponent_shape (by omega) large odd pr seed bal)

namespace NeutralExtension

/-- Pixelstorm44's cubic subquotient obstruction applies to every pure neutral
balance. The retention ratio places every fresh vertex above the cutoff. -/
theorem no_three_multiplier {b m : ℕ} (hb : 5≤b) (odd : Odd m)
    (ext : (fun (d a : ℕ) => ∃ (Q : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧ Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) b (b*m)) : ¬3∣m := by
  obtain ⟨Q,T,pr,seed,bal⟩ := ext
  have cut := UnitaryExtension.fresh_large
    (UnitaryExtension.fresh_ratio (Nat.le_mul_of_pos_right b odd.pos) seed.symm bal)
  rintro ⟨t,mt⟩
  have ot := (Nat.odd_mul.mp (mt ▸ odd : Odd (3*t))).2
  apply OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4.no_cubic_chain hb
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4.cubic_chain
    hb pr cut bal seed.symm ot (by rw [mt,Nat.mul_assoc])

/-- Every proper pure neutral interval from a base at least five multiplies
by the unique odd prime divisor of that base. -/
theorem unconditional_unique_multiplier {b m : ℕ} (hb : 5 ≤ b) (hm : 1 < m)
    (odd : Odd m) (ext : (fun (d a : ℕ) => ∃ (Q : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧ Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) b (b*m)) :
    m.Prime ∧ Odd m ∧ m ∣ b ∧ ∀ r : ℕ, r.Prime → Odd r → r ∣ b → r=m :=
  unique_extension_multiplier hb hm odd (no_three_multiplier hb odd ext) ext

end NeutralExtension


namespace CorePlateau
open scoped BigOperators

theorem height_one {h : ℕ → ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) : h 1 = 0 := by
  have e := H.2.1 1 1 (by decide) (by decide)
  simp at e
  omega

theorem height_pow_two {h : ℕ → ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) (j : ℕ) : h (2^j) = j := by
  induction j with
  | zero => simpa using (height_one H)
  | succ j ih => rw [pow_succ,H.2.1 _ _ (by positivity) (by decide),ih,H.1]

theorem height_prod' {h : ℕ → ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) (P : Finset ℕ) (f : ℕ→ℕ)
    (nz : ∀p∈P,f p ≠ 0) : h (∏ p∈P,f p) = ∑ p∈P,h (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [(height_one H)]
  | @insert p P notin ih =>
    have nn : ∀q∈P,f q≠0 := fun q hq => nz q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert notin, Finset.sum_insert notin,
      H.2.1 _ _ (nz p (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr nn), ih nn]

theorem height_compare {h : ℕ → ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {F D : ℕ} {P : Finset ℕ}
    (posF : 0 < F) (posD : 0 < D) (pr : ∀p∈P,p.Prime ∧ 2<p)
    (ledger : F*(∏p∈P,(p+1))=D*(∏p∈P,p)) : h F = h D ∧ F ≤ D := by
  have nz : ∀p∈P,p≠0 := fun p hp => (pr p hp).1.ne_zero
  have pp := Finset.prod_ne_zero_iff.mpr nz
  have pn : ∀p∈P,(p+1)≠0 := by intros; omega
  have E := congrArg h ledger
  rw [H.2.1 _ _ posF.ne' (Finset.prod_ne_zero_iff.mpr pn), H.2.1 _ _ posD.ne' pp,
    (height_prod' H) P (fun p=>p+1) pn,(height_prod' H) P (fun p=>p) nz] at E
  have sums : (∑p∈P,h (p+1)) = ∑p∈P,h p :=
    Finset.sum_congr rfl fun p hp=> H.2.2.1 p (pr p hp).1 (pr p hp).2
  have scale : (∏p∈P,p) ≤ (∏p∈P,(p+1)) := Finset.prod_le_prod' (fun _ _=>by omega)
  exact ⟨by omega,
    Nat.le_of_mul_le_mul_right (ledger ▸ Nat.mul_le_mul_left F scale) (Nat.pos_of_ne_zero pp)⟩

theorem height_flat_quotient {h : ℕ → ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {d a Q : ℕ}
    (dle : d≤a) (fac : (2^d+1)*Q = 2^a+1)
    (eq : (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h a = (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h d) : h Q = a-d := by
  have positive (n : ℕ) : n < h (2^n+1) := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.lt_succ_self _).trans_le (H.2.2.2 _ (by positivity)))
  have Qnz : Q ≠ 0 := by rintro rfl; simp at fac
  have step := congrArg h fac
  rw [H.2.1 _ _ (by positivity) Qnz] at step
  have := positive a
  have := positive d
  dsimp only at eq
  omega

/-- A seed quotient at baseline cannot allocate any odd prime at most 2^d
to its target. This detects all possible core charges by inspecting only the
height of that quotient, even when the original larger support varies. -/
theorem any_odd_charge_is_large {h : ℕ → ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {d a Q D : ℕ} {T : Finset ℕ}
    (le : d≤a) (fac : (2^d+1)*Q = 2^a+1) (flat : (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h a=(fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h d)
    (posD : 0<D) (pr : ∀p∈T,p.Prime ∧ 2<p)
    (ledger : Q*(∏p∈T,(p+1))=D*(∏p∈T,p)) {p : ℕ} (prime : p.Prime) (oddp : 2<p)
    (dv : p∣D) : 2^d < p := by
  have Qnz : Q ≠ 0 := by rintro rfl; simp at fac
  have ⟨cost,qt⟩ := (height_compare H) (Nat.pos_of_ne_zero Qnz) posD pr ledger
  have flatQ := (height_flat_quotient H) le fac flat
  have dH : h D = a-d := by omega
  obtain ⟨s,rfl⟩ := dv
  have snz : s≠0 := by rintro rfl; simp at posD
  have charged : (p+1)*s ≤ (2:ℕ)^(a-d) := by
    rw [← dH,H.2.1 _ _ prime.ne_zero snz,pow_add,← H.2.2.1 p prime oddp]
    exact Nat.mul_le_mul (H.2.2.2 _ (by omega)) (H.2.2.2 _ snz)
  have mark : Q*(p+1) ≤ 2^(a-d)*p := calc
    _ ≤ (p*s)*(p+1) := Nat.mul_le_mul_right _ qt
    _ = ((p+1)*s)*p := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ charged
  have powid : (2:ℕ)^d * 2^(a-d) = 2^a := by rw [←pow_add]; congr 1; omega
  have diff : Q ≤ 2^(a-d) := qt.trans ((Nat.mul_le_mul_right s (by omega : p ≤ p+1)).trans charged)
  by_contra! small
  have slope := Nat.mul_le_mul_right (2^(a-d)-Q) small
  have repl : (2^(a-d)-Q)+Q=2^(a-d) := Nat.sub_add_cancel diff
  nlinarith only [fac,powid,mark,slope,congrArg (· * p) repl,congrArg (· * 2^d) repl]

end CorePlateau


namespace CorePlateau
open scoped BigOperators

/-- Any flat quotient inside a divisible source has a purely dyadic allocation
when every prime of its denominator is at most 2^b. The source need not
come from a completed smaller exponent. -/
theorem flat_allocation {h : ℕ→ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {b v c Q G N : ℕ} {S : Finset ℕ}
    (bv : b≤v) (fac : (2^b+1)*Q=2^v+1) (flat : (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h v=(fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h b)
    (hc : Odd c) (cut : ∀p∈c.primeFactors,p≤2^b) (pr : ∀p∈S,p.Prime ∧ 2<p)
    (bal : G*Q*(∏p∈S,(p+1))=(2^N*c)*(∏p∈S,p)) :
    ∃ L R : Finset ℕ, L∪R=S ∧
      Q*(∏p∈R,(1+p))=2^(v-b)*(∏p∈R,p) ∧
      ∃ B : ℕ, B*2^(v-b)=2^N*c ∧ G*(∏p∈L,(1+p))=B*(∏p∈L,p) := by
  obtain ⟨L,R,_,un,B,D,total,left,right⟩ :=
    UnitaryDyadic.split_two_sources S G Q (2^N*c) pr bal
  have prR (p) (hp:p∈R) := pr p (un ▸ Finset.mem_union_right L hp)
  have dp : 0<D := by
    by_contra! z
    rw [show D=0 by omega, mul_zero] at total
    have := Nat.mul_pos (by positivity : 0<(2:ℕ)^N) hc.pos
    omega
  have dyadic : D=2^D.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd dp.ne'
    intro p pp pd
    by_contra ne
    have large := any_odd_charge_is_large H bv fac flat dp prR right pp
      (lt_of_le_of_ne pp.two_le (Ne.symm ne)) pd
    have divides : p∣2^N*c := total ▸ dvd_mul_of_dvd_right pd B
    rcases pp.dvd_mul.mp divides with power | core
    · exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow power))
    · exact large.not_ge (cut p (Nat.mem_primeFactors.mpr ⟨pp,core,hc.pos.ne'⟩))
  have Qnz : Q≠0 := by rintro rfl; simp at fac
  have cost := ((height_compare H) (Nat.pos_of_ne_zero Qnz) dp prR right).1
  have flatQ := (height_flat_quotient H) bv fac flat
  have costD := congrArg h dyadic
  rw [(height_pow_two H)] at costD
  have powD : D=2^(v-b) := by rwa [show D.primeFactorsList.length = v-b by omega] at dyadic
  rw [powD] at right total
  exact ⟨L,R,un,by simpa only [Nat.add_comm 1] using right,
    B,total,by simpa only [Nat.add_comm 1] using left⟩

private theorem seed_div {b v m : ℕ} (eq : v=b*m) (om : Odd m) : 2^b+1 ∣ (2^v+1:ℕ) := by
  rw [eq]
  simpa only [one_pow,←pow_mul] using om.nat_add_dvd_pow_add_pow (2^b) 1

/-- Two consecutive proper odd steps above the core cutoff consume a unit
of the excess. The intermediate exponents are arbitrary divisors of a
completed top exponent, with odd residual quotient. -/
theorem pair_growth {h : ℕ→ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {b q r w a c N : ℕ} {S : Finset ℕ}
    (hb : 5≤b) (hq : 1<q) (hr : 1<r) (oq : Odd q) (orr : Odd r) (ow : Odd w)
    (top : a=b*(q*r)*w) (hc : Odd c) (cut : ∀p∈c.primeFactors,p≤2^b)
    (pr : ∀p∈S,p.Prime ∧ 2<p)
    (bal : (2^a+1)*(∏p∈S,(1+p))=(2^N*c)*(∏p∈S,p)) :
    (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h b + 1 ≤ (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h (b*(q*r)) := by
  let v := b*(q*r)
  have om := oq.mul orr
  have bv : b≤v := Nat.le_mul_of_pos_right b om.pos
  have move := UnitaryDyadic.excess_mono h H.2.1 H.2.2.2 (by omega : 0<b) om
  by_contra! no
  have flat : (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h v = (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h b := le_antisymm (Nat.le_of_lt_succ no) move
  obtain ⟨Q,fac⟩ := seed_div (show v=b*(q*r) from rfl) om
  obtain ⟨G,whole⟩ := seed_div (show a=v*w from top) ow
  have ledger : ((2^b+1)*G)*Q*(∏p∈S,(p+1))=(2^N*c)*(∏p∈S,p) := by
    rw [whole,fac] at bal; simp only [Nat.add_comm 1] at bal
    linear_combination bal
  obtain ⟨L,R,un,price,_⟩ := flat_allocation H bv fac.symm flat hc cut pr ledger
  have neutral : (fun (d a : ℕ) => ∃ (Q : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧ Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) b v :=
    ⟨Q,R,fun p hp => ⟨(pr p (un ▸ Finset.mem_union_right L hp)).1,
      (pr p (un ▸ Finset.mem_union_right L hp)).2.ne'⟩,fac.symm,price⟩
  have qm : 1<q*r := by nlinarith
  have prime := (NeutralExtension.unconditional_unique_multiplier hb qm om neutral).1
  exact ((Nat.dvd_prime prime).mp (dvd_mul_right q r)).elim (by omega)
    (fun eq => by have := Nat.mul_lt_mul_of_pos_left hr (by omega : 0<q); omega)

/-- Descent in the stripped balance uses only the fixed denominator d.
For b≥k and d<2^k every possible odd charge is already below 2^b. -/
theorem stripped_descent {h : ℕ→ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {d k b a m : ℕ} {S : Finset ℕ}
    (odd : Odd d) (small : d<2^k) (lo : k≤b) (om : Odd m) (top : a=b*m)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p))
    (flat : (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h a=(fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h b) :
    ∃ L ⊆ S, (2^b+1)*(∏p∈L,(1+p))=2^(b+1-k)*d*(∏p∈L,p) := by
  have ba := top ▸ Nat.le_mul_of_pos_right b om.pos
  have cut (p) (hp:p∈d.primeFactors) : p≤2^b :=
    (Nat.le_of_dvd odd.pos (Nat.dvd_of_mem_primeFactors hp)).trans
      (small.le.trans (Nat.pow_le_pow_right (by decide) lo))
  obtain ⟨Q,fac⟩ := seed_div top om
  obtain ⟨L,R,un,_,B,total,left⟩ := flat_allocation (G:=2^b+1) (N:=a+1-k) H ba fac.symm flat odd cut
    (fun p hp => ⟨(pr p hp).1,lt_of_le_of_ne (pr p hp).1.two_le (pr p hp).2.1.symm⟩)
    (by simpa only [fac,Nat.add_comm 1] using bal)
  have lowB : B = 2^(b+1-k)*d := by
    apply Nat.eq_of_mul_eq_mul_right (m:=2^(a-b)) (by positivity)
    rw [total,Nat.mul_right_comm,←pow_add]
    congr 2; omega
  exact ⟨L,un ▸ Finset.subset_union_left,lowB ▸ left⟩

end CorePlateau

namespace CorePlateau

private theorem prod_odd (l : List ℕ) (elig : ∀q∈l,Odd q) : Odd l.prod := by
  induction l with
  | nil => exact odd_one
  | cons x xs ih =>
    exact (elig x List.mem_cons_self).mul (ih fun q hq=>elig q (List.mem_cons_of_mem _ hq))

/-- If each pair of proper odd factors after the cutoff raises E, then their
total number is bounded by twice the unused height plus an initial segment. -/
theorem chain_length (E : ℕ→ℕ) (top C : ℕ)
    (mono : ∀ b m, 0<b → Odd m → E b ≤ E (b*m))
    (paid : ∀ b q r w, C≤b → 1<q → 1<r → Odd q → Odd r → Odd w →
      top=b*(q*r)*w → E b+1 ≤ E (b*(q*r))) :
    ∀ (l : List ℕ) (b : ℕ), 0<b → (∀q∈l,1<q ∧ Odd q) → top=b*l.prod →
      l.length ≤ 2*(C-b)+2*(E top-E b)+1 := by
  intro l
  induction l using List.twoStepInduction with
  | nil => intros; simp
  | singleton q => intros; simp
  | cons_cons q r l ih _ =>
    intro b hb elig eqn
    have hq := elig q List.mem_cons_self
    have hr := elig r (List.mem_cons_of_mem _ List.mem_cons_self)
    have tail : ∀x∈l,1<x ∧ Odd x := fun x hx => elig x (by simp [hx])
    have ot := prod_odd l (fun x hx => (tail x hx).2)
    let v := b*(q*r)
    have step : 1<q*r := by nlinarith [hq.1,hr.1]
    have big : b<v := by simpa only [v,Nat.mul_one] using Nat.mul_lt_mul_of_pos_left step hb
    have fac : top=v*l.prod := by simpa [v,Nat.mul_assoc] using eqn
    have rest := ih v (hb.trans big) tail fac
    have m1 : E b≤E v := mono b _ hb (hq.2.mul hr.2)
    have m2 : E v≤E top := fac ▸ mono v _ (hb.trans big) ot
    change l.length+1+1 ≤ _
    by_cases can : C≤b
    · have h := paid b q r l.prod can hq.1 hr.1 hq.2 hr.2 ot fac
      change E b+1 ≤ E v at h
      omega
    · omega

/-- The stripped seed excess is fixed, independent of exponent and support. -/
theorem stripped_excess {h : ℕ→ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {d k a : ℕ} {S : Finset ℕ}
    (odd : Odd d) (ka : k≤a) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p)) :
    (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h a + k = 1 + h d := by
  have prS p (hp:p∈S) := (lt_of_le_of_ne (pr p hp).1.two_le (pr p hp).2.1.symm)
  obtain ⟨price,_⟩ := (height_compare H) (by positivity : 0<2^a+1)
    (Nat.mul_pos (by positivity : 0<(2:ℕ)^(a+1-k)) odd.pos)
    (fun p hp=>⟨(pr p hp).1,prS p hp⟩) (by simpa only [Nat.add_comm 1] using bal)
  rw [H.2.1 _ _ (by positivity) odd.pos.ne',(height_pow_two H)] at price
  have low : a < h (2^a+1) := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.lt_succ_self _).trans_le (H.2.2.2 _ (by positivity)))
  dsimp only; omega

/-- No condition of minimality is used: all stripped completions satisfy
this uniform multiplicity bound for the odd part of the exponent. -/
theorem stripped_length {h : ℕ→ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {d k a : ℕ} {S : Finset ℕ}
    (odd : Odd d) (small : d<2^k) (ha : max 5 k ≤ a)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p)) :
    (ordCompl[2] a).primeFactorsList.length ≤ 2*(max 5 k)+2*(1+h d)+1 := by
  let l := (ordCompl[2] a).primeFactorsList
  let b := ordProj[2] a
  have pos : 0<a := (show 0 < max 5 k by omega).trans_le ha
  have bpos : 0<b := pow_pos (by decide : 0<2) _
  have o : Odd (ordCompl[2] a) := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have factors (q : ℕ) (hq : q∈l) : 1<q ∧ Odd q :=
    ⟨(Nat.prime_of_mem_primeFactorsList hq).one_lt,o.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hq)⟩
  have fac : a=b*l.prod := by
    dsimp only [l,b]; rw [Nat.prod_primeFactorsList o.pos.ne',Nat.ordProj_mul_ordCompl_eq_self]
  have paid (b q r w : ℕ) (hb : max 5 k≤b) (hq : 1<q) (hr : 1<r)
      (oq : Odd q) (orr : Odd r) (ow : Odd w) (eq : a=b*(q*r)*w) :
      (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h b+1 ≤ (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h (b*(q*r)) :=
    pair_growth H ((le_max_left ..).trans hb) hq hr oq orr ow eq odd
      (fun p hp => (Nat.le_of_dvd odd.pos (Nat.dvd_of_mem_primeFactors hp)).trans
        (small.le.trans (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans hb))))
      (fun p hp=>⟨(pr p hp).1,lt_of_le_of_ne (pr p hp).1.two_le (pr p hp).2.1.symm⟩) bal
  have n := chain_length ((fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h) a (max 5 k) (fun u m hu om=>UnitaryDyadic.excess_mono
    h H.2.1 H.2.2.2 hu om) paid l b bpos factors fac
  have price := stripped_excess H odd ((le_max_right ..).trans ha) pr bal
  change l.length ≤ _
  omega

end CorePlateau

namespace CorePlateau

/-- For an exponent which balances the stripped equation, minimality among
all permitted odd divisors is equivalent to strictly larger excess than
every smaller permitted odd divisor. -/
theorem minimal_iff {h : ℕ→ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {d k a : ℕ} {S : Finset ℕ}
    (odd : Odd d) (small : d<2^k) (ha : max 5 k ≤ a)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p)) :
    (∀ b<a, (∃ m : ℕ, Odd m ∧ a=b*m) →
      ¬(max 5 k≤b ∧ ∃ L : Finset ℕ, (∀ p∈L,p.Prime ∧ p≠2 ∧ ¬p∣d) ∧
        (2^b+1)*(∏p∈L,(1+p))=2^(b+1-k)*d*(∏p∈L,p))) ↔
      (∀ b m : ℕ, max 5 k≤b → Odd m → 1 < m → a=b*m → (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h b < (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h a) := by
  constructor
  · intro minimal b m hb om big eqn
    have pos : 0<b := by omega
    have below : b<a := eqn ▸ (by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left big pos)
    have mono : (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h b≤(fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h a := eqn ▸ UnitaryDyadic.excess_mono h H.2.1 H.2.2.2 pos om
    by_contra! non
    obtain ⟨L,sub,price⟩ := stripped_descent H odd small ((le_max_right ..).trans hb) om eqn
      pr bal (le_antisymm non mono)
    exact minimal b below ⟨m,om,eqn⟩ ⟨hb,L,fun p hp=>pr p (sub hp),price⟩
  · rintro strict b below ⟨m,om,eqn⟩ ⟨hb,L,prL,balL⟩
    have big : 1 < m := by
      by_contra! small
      have := Nat.mul_le_mul_left b small
      rw [Nat.mul_one,←eqn] at this
      omega
    have lh := stripped_excess H odd ((le_max_right ..).trans hb) prL balL
    have rh := stripped_excess H odd ((le_max_right ..).trans ha) pr bal
    have := strict b m hb om big eqn
    omega

theorem prod_le_pow (l : List ℕ) (P : ℕ) (bd : ∀q∈l,q≤P) : l.prod ≤ P^l.length := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (bd q List.mem_cons_self) (ih (fun x hx=>bd x (List.mem_cons_of_mem _ hx)))

end CorePlateau

namespace CorePlateau
open scoped BigOperators

/-- A flat proper step inside a stripped completion forces a unique odd
prime in the whole exponent, and that prime divides it at least twice. -/
theorem flat_stripped_shape {h : ℕ→ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {d k a b m : ℕ} {S : Finset ℕ}
    (odd : Odd d) (small : d<2^k) (hb : max 5 k≤b) (om : Odd m) (hm : 1 < m)
    (eqn : a=b*m) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p))
    (flat : (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h a=(fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h b) :
    m.Prime ∧ m^2∣a ∧ ∀p : ℕ,p.Prime → Odd p → p∣a → p=m := by
  subst a
  have fac' : 2^b+1 ∣ (2^(b*m)+1:ℕ) := by
    simpa only [one_pow,←pow_mul] using om.nat_add_dvd_pow_add_pow (2^b) 1
  obtain ⟨Q,fac⟩ := fac'
  have cut (p) (hp:p∈d.primeFactors) : p≤2^b :=
    (Nat.le_of_dvd odd.pos (Nat.dvd_of_mem_primeFactors hp)).trans
      (small.le.trans (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans hb)))
  obtain ⟨L,R,un,price,_⟩ := flat_allocation (G:=2^b+1) (N:=b*m+1-k) H
    (Nat.le_mul_of_pos_right _ om.pos) fac.symm flat odd cut
    (fun p hp => ⟨(pr p hp).1,lt_of_le_of_ne (pr p hp).1.two_le (pr p hp).2.1.symm⟩)
    (by simpa only [fac,Nat.add_comm 1] using bal)
  have ext : (fun (d a : ℕ) => ∃ (Q : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧ Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T,p)) b (b*m) :=
    ⟨Q,R,fun p hp => ⟨(pr p (un ▸ Finset.mem_union_right L hp)).1,
      (pr p (un ▸ Finset.mem_union_right L hp)).2.1⟩,fac.symm,price⟩
  have shape := NeutralExtension.unconditional_unique_multiplier ((le_max_left ..).trans hb) hm om ext
  refine ⟨shape.1,?_,?_⟩
  · obtain ⟨j,eq⟩ := shape.2.2.1
    exact ⟨j,by rw [eq,pow_two]; ring⟩
  · intro p pp op dv
    exact (pp.dvd_mul.mp dv).elim (shape.2.2.2 p pp op)
      (fun h => (Nat.prime_dvd_prime_iff_eq pp shape.1).mp h)

/-- All proper odd lower divisors collapse to at most one candidate: if
the odd part of a is a prime power p^t with t≥2, only a/p must be tested.
Any other factorization is automatically minimal. -/
theorem minimal_iff_single_prime_test {h : ℕ→ℕ} (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) {d k a : ℕ} {S : Finset ℕ}
    (odd : Odd d) (small : d<2^k) (ha : max 5 k≤a)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p)) :
    (∀ b<a, (∃ m : ℕ, Odd m ∧ a=b*m) →
      ¬(max 5 k≤b ∧ ∃ L : Finset ℕ, (∀ p∈L,p.Prime ∧ p≠2 ∧ ¬p∣d) ∧
        (2^b+1)*(∏p∈L,(1+p))=2^(b+1-k)*d*(∏p∈L,p))) ↔
    (∀p : ℕ,p.Prime → Odd p → p^2∣a → (∀r : ℕ,r.Prime → Odd r → r∣a → r=p) →
      max 5 k ≤ a/p → (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h (a/p) < (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h a) := by
  rw [minimal_iff H odd small ha pr bal]
  constructor
  · intro all p pp op sq _ hb
    have pd : p∣a := (dvd_mul_right p p).trans (by simpa only [pow_two] using sq)
    exact all (a/p) p hb op pp.one_lt (Nat.div_mul_cancel pd).symm
  · intro test b m hb om hm eqn
    have mono : (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h b ≤ (fun (u : ℕ → ℕ) (t : ℕ) => u (2^t+1)-t) h a :=
      eqn ▸ UnitaryDyadic.excess_mono h H.2.1 H.2.2.2 (by omega : 0<b) om
    by_contra! non
    obtain ⟨pp,sq,only⟩ := flat_stripped_shape H odd small hb om hm eqn pr bal (le_antisymm non mono)
    have div : a/m=b := by rw [eqn,Nat.mul_div_cancel _ pp.pos]
    have strict := test m pp om sq only (div ▸ hb)
    rw [div] at strict
    exact (not_lt_of_ge non) strict

end CorePlateau

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4_H1_R1

/-- Bound the dyadic valuation of exponents passing the single-predecessor
height test. -/
def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2^k → 2^k < 2*d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2^k*(∏ q ∈ A,q) = d*(∏ q ∈ A,(q+1))) →
    ∀ h : ℕ → ℕ, h 2 = 1 →
      (∀ x y : ℕ, x≠0 → y≠0 → h (x*y) = h x+h y) →
      (∀ p : ℕ, p.Prime → 2<p → h (p+1) = h p) → (∀ n : ℕ, n≠0 → n≤2^(h n)) →
      ∃ J : ℕ, ∀ (a : ℕ) (S : Finset ℕ), max 5 k ≤ a →
        (∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d) →
        (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p) →
        (∀ p : ℕ, p.Prime → Odd p → p^2 ∣ a →
          (∀ r : ℕ, r.Prime → Odd r → r ∣ a → r=p) → max 5 k ≤ a/p →
          h (2^(a/p)+1)-a/p < h (2^a+1)-a) → a.factorization 2 ≤ J

/-- At each fixed dyadic valuation, bound the odd primes occurring in
exponents passing the same single-predecessor height test. -/
def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2^k → 2^k < 2*d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2^k*(∏ q ∈ A,q) = d*(∏ q ∈ A,(q+1))) →
    ∀ h : ℕ → ℕ, h 2 = 1 →
      (∀ x y : ℕ, x≠0 → y≠0 → h (x*y) = h x+h y) →
      (∀ p : ℕ, p.Prime → 2<p → h (p+1) = h p) → (∀ n : ℕ, n≠0 → n≤2^(h n)) →
      ∀ s : ℕ, ∃ P : ℕ, ∀ (a : ℕ) (S : Finset ℕ), max 5 k ≤ a →
        (∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d) →
        (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p) →
        (∀ p : ℕ, p.Prime → Odd p → p^2 ∣ a →
          (∀ r : ℕ, r.Prime → Odd r → r ∣ a → r=p) → max 5 k ≤ a/p →
          h (2^(a/p)+1)-a/p < h (2^a+1)-a) → a.factorization 2=s →
          ∀ p : ℕ, p.Prime → Odd p → p∣a → p≤P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4.H1 := by
  classical
  intro dyadic primes d k odd dh small approach single no
  obtain ⟨h,two,add,shift,bound⟩ := UnitaryDyadic.exists_height
  have H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n))) := ⟨two,add,shift,bound⟩
  obtain ⟨J,lim⟩ := dyadic d k odd dh small approach single no h two add shift bound
  choose P pbound using primes d k odd dh small approach single no h two add shift bound
  let U := max 1 ((Finset.range (J+1)).sup P)
  let M := 2*(max 5 k)+2*(1+h d)+1
  apply (Set.finite_Iic (2^J*U^M)).subset
  intro a mem
  obtain ⟨⟨ha,S,pr,bal⟩,minimal⟩ := mem
  have strict := (CorePlateau.minimal_iff_single_prime_test H odd small ha pr bal).mp minimal
  have js := lim a S ha pr bal strict
  have ps := pbound (a.factorization 2) a S ha pr bal strict rfl
  have len := CorePlateau.stripped_length H odd small ha pr bal
  let l := (ordCompl[2] a).primeFactorsList
  have pos : 0<a := by omega
  have o : Odd (ordCompl[2] a) := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have each (q : ℕ) (hq : q∈l) : q≤U :=
    (ps q (Nat.prime_of_mem_primeFactorsList hq) (o.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hq))
      ((Nat.dvd_of_mem_primeFactorsList hq).trans (Nat.ordCompl_dvd ..))).trans
      ((Finset.le_sup (f:=P) (Finset.mem_range.mpr (show a.factorization 2 < J+1 by omega))).trans (le_max_right ..))
  have oddbound := (CorePlateau.prod_le_pow l U each).trans
    (Nat.pow_le_pow_right (show 0<U by dsimp [U]; omega) len)
  change a ≤ _
  rw [← Nat.ordProj_mul_ordCompl_eq_self a 2, ← Nat.prod_primeFactorsList o.pos.ne']
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) js) oddbound

/-- Both reduced statements follow from the exact original hypothesis.
This also verifies the independent quantifier on the per-valuation prime bound. -/
theorem converse (orig : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4.H1) : H1 ∧ H2 := by
  classical
  have block (d k : ℕ) (odd : Odd d) (dh : 1<d) (small : d<2^k)
      (approach : 2^k<2*d) (single : d.primeFactors.card=1)
      (no : ¬ ∃ A : Finset ℕ, A⊆d.primeFactors ∧ 2^k*(∏q∈A,q)=d*(∏q∈A,(q+1)))
      (h : ℕ → ℕ) (H : (h 2 = 1 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y) ∧ (∀ p : ℕ, p.Prime → 2<p → h (p+1)=h p) ∧ (∀ n : ℕ, n ≠ 0 → n≤2^(h n)))) :
      ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ), max 5 k ≤ a →
        (∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d) →
        (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p) →
        (∀ p : ℕ, p.Prime → Odd p → p^2 ∣ a →
          (∀ r : ℕ, r.Prime → Odd r → r ∣ a → r=p) → max 5 k ≤ a/p →
          h (2^(a/p)+1)-a/p < h (2^a+1)-a) →
        a≤B := by
    have finite := orig d k odd dh small approach single no
    obtain ⟨B,upper⟩ := finite.bddAbove
    refine ⟨B,?_⟩
    intro a S ha pr bal strict
    exact upper ⟨⟨ha,S,pr,bal⟩,(CorePlateau.minimal_iff_single_prime_test H odd small ha pr bal).mpr strict⟩
  constructor
  · intro d k odd dh small approach single no h two add shift bound
    obtain ⟨B,upper⟩ := block d k odd dh small approach single no h ⟨two,add,shift,bound⟩
    refine ⟨B,?_⟩
    intro a S ha pr bal strict
    exact (Nat.factorization_lt 2 (by omega : a≠0)).le.trans (upper a S ha pr bal strict)
  · intro d k odd dh small approach single no h two add shift bound s
    obtain ⟨B,upper⟩ := block d k odd dh small approach single no h ⟨two,add,shift,bound⟩
    refine ⟨B,?_⟩
    intro a S ha pr bal strict _ p _ _ dv
    exact (Nat.le_of_dvd (by omega : 0<a) dv).trans (upper a S ha pr bal strict)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4_H1_R1
