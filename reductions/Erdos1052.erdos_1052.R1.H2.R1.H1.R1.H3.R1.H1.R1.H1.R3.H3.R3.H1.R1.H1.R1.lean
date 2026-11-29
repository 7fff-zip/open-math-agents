import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1
import Mathlib

/-!
# Primitive divisors in the recurrent ternary branch

Write the exponent of 3 as d*u, where d comes from the parent's residue list
and u is odd. For each nontrivial divisor j of u the ternary component supplies
a prime at which 3^d has order 2*j. The primes supplied to simple vertices
by all nonsimple components together cost at most the number of simple leaves.
Thus the number of divisors of u is bounded. Since every occurrence of 3 in the
chain multipliers consumes a separate factor of 3, arbitrarily long prefixes
force both u and its largest prime divisor to grow.

Choose a primitive prime where 3 has exact order twice its exponent in n. If it repeats in n, either a
square occurs in the ternary component (giving a Wieferich prime in base 3),
or a second source outside the occupied chain provides it. If it is simple,
it is an external root and differs from all occupied interior chain primes.
The three open estimates bound the prime factors of u in these respective cases.
With exactly two repeated odd primes, the binary and second repeated components
consume two distinct simple roots. The seed primes of 3^d+1 outside 2,q and
a further set of large primes indexed by the divisors of each odd factor of d
consume additional distinct roots. For this case we refine the ancestor's
ternary closure table by checking secondary supply collisions: only 42 pairs
of residue index d and second repeated prime q remain.

There must also be five terminal simple primes at most 10000*(W+1). To see this,
factor each simple prime's contribution into 1+1/p² and p(p+1)/(p²+1).
A rational potential bounds the product of the latter factors along each tree
by the potentials of its leaves. At most six small leaves forces 5 among them,
and at most five forces 7 as well. The leaves 5 and 19 cannot coexist, nor can
7 and 13. With at most four small leaves, the resulting product, including
the tail and the repeated prime powers, is strictly below the required 2.
-/

/- Repeated prime divisors of the multipliers force simultaneous growth
of valuations whenever the chain prefix belongs to the simple support. -/

namespace PrimePrefixValuations
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem cofinal_samples {m : ℕ → ℕ} {p : ℕ} (often : ∀ N : ℕ, ∃ j ≥ N, p ∣ m j)
    (v : ℕ) : ∃ t : Finset ℕ, t.card = v ∧ ∀ j ∈ t, p ∣ m j := by
  classical
  induction v with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ v ih =>
    obtain ⟨t, card, all⟩ := ih
    obtain ⟨j, hj,div⟩ := often (t.sup id + 1)
    have fresh : j ∉ t := fun h => by have := Finset.le_sup (f:=id) h; simp at this; omega
    refine ⟨insert j t,by simp [fresh,card],?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact div
    · exact all i hi

theorem samples_force {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (prime : p.Prime)
    (odd : p ≠ 2) (f m : ℕ → ℕ) (inc : StrictMono f)
    (edge : ∀ j, f (j+1)+1 = m j*f j) (t : Finset ℕ)
    (div : ∀ j ∈ t, p ∣ m j)
    (simple : ∀ j ∈ t, f (j+1) ∈ n.primeFactors ∧ n.factorization (f (j+1)) = 1) :
    t.card ≤ n.factorization p := by
  classical
  let g (j : ℕ) := f (j+1)
  let U := t.image g
  have inj : Function.Injective g := fun i j eq => by have := inc.injective eq; omega
  have card : U.card = t.card := Finset.card_image_of_injective _ inj
  have sub : U ⊆ n.primeFactors := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact (simple j hj).1
  have d : ∀ x ∈ U, p ∣ 1+x^n.factorization x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    change p ∣ 1+(f (j+1))^n.factorization (f (j+1))
    rw [(simple j hj).2,pow_one,add_comm,edge]
    exact dvd_mul_of_dvd_left (div j hj) _
  have ds : p^U.card ∣ ∏ x ∈ U, (1+x^n.factorization x) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ d
  have dn : p^U.card ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact ds.trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have h := (prime.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n ≠ 0)).mp dn
  rwa [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne odd,zero_add,card] at h

theorem simultaneous (f m : ℕ → ℕ) (inc : StrictMono f)
    (edge : ∀ j, f (j+1)+1 = m j*f j) (R : Finset ℕ) (v : ℕ → ℕ)
    (prime : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (often : ∀ p ∈ R, ∀ N : ℕ, ∃ j ≥ N, p ∣ m j) :
    ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ j ≤ k, f j ∈ n.primeFactors ∧ n.factorization (f j) = 1) →
      ∀ p ∈ R, v p ≤ n.factorization p := by
  classical
  choose sets size div using fun p hp => cofinal_samples (often p hp) (v p)
  let bound (p : ℕ) := if hp : p ∈ R then (sets p hp).sup id + 1 else 0
  refine ⟨R.sup bound,fun n hn hpref p hp => ?_⟩
  have hb : (sets p hp).sup id + 1 ≤ R.sup bound := by
    simpa only [bound,dif_pos hp] using (Finset.le_sup (f:=bound) hp)
  rw [← size p hp]
  apply samples_force hn (prime p hp).1 (prime p hp).2 f m inc edge _ (div p hp)
  intro j hj
  have lo := Finset.le_sup (f:=id) hj
  apply hpref
  change j ≤ (sets p hp).sup id at lo
  omega

end PrimePrefixValuations

/- Distinct prime divisors supplied by nonsimple components of a unitary perfect number. -/
namespace PrimePrefixForest
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem unique_component {n p r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hep : n.factorization p = 1)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
    (hdr : p ∣ 1+r^n.factorization r) (hds : p ∣ 1+s^n.factorization s) :
    r = s := by
  by_contra hne
  let f (q : ℕ) := 1 + q^n.factorization q
  have hf : ∏ q ∈ n.primeFactors, f q = 2*n := prod_eq_two_mul hn
  have hmem : r ∈ n.primeFactors.erase s := Finset.mem_erase.mpr ⟨hne,hr⟩
  rw [← Finset.mul_prod_erase _ _ hs, ← Finset.mul_prod_erase _ _ hmem] at hf
  have dd : p^2 ∣ 2*n := by
    rw [← hf, ← mul_assoc, pow_two]
    exact dvd_trans (Nat.mul_dvd_mul hds hdr) (dvd_mul_right _ _)
  have v := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
    (by have := hn.2; omega : 2*n ≠ 0)).mp dd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, hep,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2] at v
  omega

theorem charge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T Q : Finset ℕ}
    (ht : T ⊆ n.primeFactors)
    (hq : ∀ p ∈ Q, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1)
    (hdiv : ∀ r ∈ T, ∃ p ∈ Q, p ∣ 1+r^n.factorization r) : T.card ≤ Q.card := by
  classical
  choose g hmem hd using hdiv
  apply Finset.card_le_card_of_injOn (fun r => if hr : r ∈ T then g r hr else 0)
  · intro r hr
    change r ∈ T at hr
    simpa [hr] using hmem r hr
  · intro r hr s hs he
    change r ∈ T at hr
    change s ∈ T at hs
    simp only [dif_pos hr,dif_pos hs] at he
    obtain ⟨hp,hp2,hep⟩ := hq _ (hmem r hr)
    exact unique_component hn hp hp2 hep (ht hr) (ht hs) (hd r hr) (by rw [he]; exact hd s hs)


/-- Targets of all components outside P together are bounded by the number of leaves.
This counts the chosen child of each non-leaf in the complement of the targets.
Each non-leaf selects one child, and the selected children are pairwise distinct. -/
theorem external_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    (P.filter (fun c => ∃ r ∈ n.primeFactors \ P, c ∣ 1+r^n.factorization r)).card ≤
      (P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)).card := by
  classical
  let X := P.filter (fun c => ∃ r ∈ n.primeFactors \ P, c ∣ 1+r^n.factorization r)
  let L := P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)
  change X.card ≤ L.card
  have h : (P \ L).card ≤ (P \ X).card := by
    apply charge hn (fun p h => (hp p (mem_sdiff.mp h).1).1)
      (fun p h => hp p (mem_sdiff.mp h).1)
    intro r hr
    obtain ⟨hrP,hrL⟩ := mem_sdiff.mp hr
    have hex : ∃ c ∈ P, c ∣ r+1 := by
      by_contra! he
      exact hrL (mem_filter.mpr ⟨hrP,he⟩)
    obtain ⟨c,hc,hd⟩ := hex
    have hd' : c ∣ 1+r^n.factorization r := by simpa [(hp r hrP).2.2,add_comm] using hd
    refine ⟨c,mem_sdiff.mpr ⟨hc,?_⟩,hd'⟩
    intro hm
    obtain ⟨s,hs,hsd⟩ := (mem_filter.mp hm).2
    have eq := unique_component hn (hp c hc).1 (hp c hc).2.1 (hp c hc).2.2
      (hp r hrP).1 (mem_sdiff.mp hs).1 hd' hsd
    exact (mem_sdiff.mp hs).2 (eq ▸ hrP)
  have x : X ⊆ P := filter_subset _ _
  have l : L ⊆ P := filter_subset _ _
  rw [card_sdiff_of_subset l,card_sdiff_of_subset x] at h
  have := card_le_card x
  have := card_le_card l
  omega

theorem external_union {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ((n.primeFactors \ P).biUnion (fun r => (1+r^n.factorization r).primeFactors)).card ≤
      S.card + (P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)).card + 1 := by
  classical
  intro P S
  let X := P.filter (fun c => ∃ r ∈ n.primeFactors \ P, c ∣ 1+r^n.factorization r)
  have hx := external_simple hn P (fun p h => mem_filter.mp h)
  change X.card ≤ _ at hx
  have incl : (n.primeFactors \ P).biUnion (fun r => (1+r^n.factorization r).primeFactors)
      ⊆ insert 2 (S ∪ X) := by
    intro p hp
    obtain ⟨r,hr,hp⟩ := mem_biUnion.mp hp
    by_cases h2 : p=2
    · simp [h2]
    have pr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hdn : p ∣ 2*n := by
      rw [← prod_eq_two_mul hn]
      exact hd.trans (dvd_prod_of_mem _ (mem_sdiff.mp hr).1)
    have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨pr,(pr.dvd_mul.mp hdn).resolve_left (fun h => h2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left pr.ne_one)),hn.2.ne'⟩
    apply mem_insert_of_mem
    by_cases h1 : n.factorization p = 1
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hpn,h2,h1⟩,r,hr,hd⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hpn,h2,h1⟩)
  have bound := (card_le_card incl).trans (card_insert_le 2 (S ∪ X))
  have := card_union_le S X
  omega

theorem three_factor_bound {n B W : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    3 ∈ S → S.card ≤ B → (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
    (1 + 3^n.factorization 3).primeFactors.card ≤ B+W+1 := by
  classical
  intro S P h3 hB hW
  obtain ⟨hm,_,he⟩ := mem_filter.mp h3
  have h3' : 3 ∈ n.primeFactors \ P := mem_sdiff.mpr
    ⟨hm,fun hh => he (mem_filter.mp hh).2.2⟩
  have inc : (1+3^n.factorization 3).primeFactors ⊆
      (n.primeFactors \ P).biUnion (fun r => (1+r^n.factorization r).primeFactors) :=
    fun p hp => mem_biUnion.mpr ⟨3,h3',hp⟩
  exact (card_le_card inc).trans ((external_union hn).trans
    (Nat.add_le_add_right (Nat.add_le_add hB hW) 1))

/-- A prime supplied by a component outside P receives no contribution from P. -/
theorem external_not_child {n r t p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    r ∈ P → t ∈ n.primeFactors \ P → r ∣ 1+t^n.factorization t → p ∈ P → ¬r ∣ p+1 := by
  intro P hr ht hd hp hdp
  obtain ⟨hrn,hr2,hr1⟩ := mem_filter.mp hr
  obtain ⟨hpn,_,hp1⟩ := mem_filter.mp hp
  have e := unique_component hn hrn hr2 hr1 (mem_sdiff.mp ht).1 hpn hd
    (by simpa [hp1,add_comm] using hdp)
  exact (mem_sdiff.mp ht).2 (e.symm ▸ hp)

theorem three_not_child {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    3 ∈ S → r ∈ P → r ∣ 1+3^n.factorization 3 → ∀ p ∈ P, ¬r ∣ p+1 := by
  intro S P h3 hr hd p hp
  obtain ⟨hm,_,he⟩ := mem_filter.mp h3
  exact external_not_child hn hr (mem_sdiff.mpr
    ⟨hm,fun h => he (mem_filter.mp h).2.2⟩) hd hp

theorem three_not_chain {n r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {f m : ℕ → ℕ} (hedge : ∀ j, f (j+1)+1 = m j * f j) :
    let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    3 ∈ S → r ∈ P → r ∣ 1+3^n.factorization 3 → (∀ i ≤ k, f i ∈ P) →
    ∀ j < k, r ≠ f j := by
  intro S P h3 hr hd hf j hj eq
  apply three_not_child hn h3 hr hd (f (j+1)) (hf _ (by omega))
  rw [eq,hedge]
  exact dvd_mul_left _ _


end PrimePrefixForest

/- Full cyclotomic divisor bound on the ternary component. The nonprimitive
prime multiplicity lemma below is from the merged proof of Erdős 977 by
@sebastianbachmaier, also used by @JamesSlash (MO 383878) and @Hankyone
(Erdős 1052 R5.H1). The even-index ternary argument and divisor injection
are specialized here to the odd cofactor in the current problem. -/
namespace ThreeSourcePrimitive
open Polynomial

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  haveI := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  haveI : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith


/-- Every odd j>1 has a primitive divisor at index 2j for any base x≥3. -/
theorem even_order {x j : ℕ} (hx : 3≤x) (big : 1<j) (odd : Odd j) :
    ∃ r, r.Prime ∧ orderOf (x : ZMod r)=2*j := by
  let n := 2*j
  let N := (eval (x:ℤ) (cyclotomic n ℤ)).natAbs
  have hn : 1<n := by dsimp [n]; omega
  have grow : (x-1)^n.totient < N := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn (by omega)
  have bigN : 1<N := by
    have := Nat.one_le_pow n.totient (x-1) (by omega)
    omega
  by_contra fail
  push Not at fail
  have hall {r : ℕ} (pr : r.Prime) (dvd : r∣N) : r∣n := by
    by_contra no
    apply fail r pr
    let : Fact r.Prime := ⟨pr⟩
    let : NeZero (n:ZMod r) := ⟨fun h => no ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
    have rt : IsRoot (cyclotomic n (ZMod r)) (x:ZMod r) := by
      rw [IsRoot.def]
      have cast := cyclotomic.eval_apply (x:ℤ) n (Int.castRingHom (ZMod r))
      simp only [eq_intCast,Int.cast_natCast] at cast
      rw [cast,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.mpr dvd
    exact ((isRoot_cyclotomic_iff).mp rt).eq_orderOf.symm
  have two : ¬2∣N := by
    intro hd
    let : NeZero (j:ZMod 2) := ⟨fun h => (Nat.not_even_iff_odd.mpr odd)
      (even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp h))⟩
    have rt : IsRoot (cyclotomic (2^1*j) (ZMod 2)) (x:ZMod 2) := by
      rw [pow_one,IsRoot.def]
      have cast := cyclotomic.eval_apply (x:ℤ) n (Int.castRingHom (ZMod 2))
      simp only [eq_intCast,Int.cast_natCast] at cast
      change eval (x:ZMod 2) (cyclotomic n _) = _
      rw [cast,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.mpr hd
    have prim : IsPrimitiveRoot (x:ZMod 2) j := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp rt
    have dv : j∣2-1 := prim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one (prim.ne_zero (by omega))
    have := Nat.le_of_dvd (by decide : 0<2-1) dv
    omega
  have limits {r : ℕ} (pr : r.Prime) (hd : r∣N) :
      (∀ t, t.Prime → t∣n → t≤r) ∧ ¬ r^2∣N := by
    have d := Int.natCast_dvd.mpr hd
    obtain ⟨maxi,h2⟩ := P_lemma (x:ℤ) (by simp; omega) n r (by omega) pr
      (fun h => two (h ▸ hd)) (hall pr hd) d
    exact ⟨maxi,fun h => h2 (Int.natCast_dvd.mpr (by exact_mod_cast h))⟩
  obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd bigN.ne'
  have uniq : ∀ {p}, p.Prime → p∣N → p=r := fun hp hpN =>
    le_antisymm ((limits pr dr).1 _ hp (hall hp hpN)) ((limits hp hpN).1 _ pr (hall pr dr))
  obtain ⟨k,hk⟩ := dr
  have dr : r∣N := ⟨k,hk⟩
  have kr : k=1 := by
    by_contra no
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd no
    have same := uniq pp (hk ▸ dvd_mul_of_dvd_right pd r)
    subst p
    exact (limits pr dr).2 (by rw [hk,pow_two]; exact Nat.mul_dvd_mul_left r pd)
  have nr : N=r := by simp [hk,kr]
  have ph : r-1≤n.totient := by
    rw [←Nat.totient_prime pr]
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd (hall pr dr))
  have low : r ≤ 2^(r-1) := by
    have := (r-1).lt_two_pow_self
    have := pr.two_le
    omega
  have bound := (Nat.pow_le_pow_left (by omega : 2≤x-1) (r-1)).trans
    (Nat.pow_le_pow_right (by omega : 0<x-1) ph)
  omega



theorem carrier {x j u : ℕ} (hx : 3≤x) (hu : Odd u) (hj : j∈u.divisors.erase 1) :
    ∃ r, r∈(x^u+1).primeFactors\(x+1).primeFactors ∧ orderOf (x:ZMod r) = 2*j := by
  obtain ⟨j1,jmem⟩ := Finset.mem_erase.mp hj
  have jp := Nat.pos_of_mem_divisors jmem
  have div := Nat.dvd_of_mem_divisors jmem
  have odd := hu.of_dvd_nat div
  obtain ⟨r,pr,ord⟩ := even_order hx (by omega) odd
  let : Fact r.Prime := ⟨pr⟩
  have neg : (x:ZMod r)^j = -1 := by
    have sq : (x:ZMod r)^j * (x:ZMod r)^j = 1 := by
      rw [←pow_add,←two_mul,←ord]
      exact pow_orderOf_eq_one _
    rcases mul_self_eq_one_iff.mp sq with h|h
    · have le := Nat.le_of_dvd jp (orderOf_dvd_of_pow_eq_one h)
      rw [ord] at le
      omega
    · exact h
  obtain ⟨k,hk⟩ := div
  have ko := (Nat.odd_mul.mp (hk ▸ hu)).2
  have dvd : r ∣ x^u+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hk,pow_mul,neg,ko.neg_one_pow,neg_add_cancel]
  refine ⟨r,Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dvd,Nat.succ_ne_zero _⟩,?_⟩,ord⟩
  intro old
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors old)
  push_cast at h
  have minus : (x:ZMod r) = -1 := by linear_combination h
  have sq : (x:ZMod r)^2=1 := by rw [minus]; norm_num
  have le := Nat.le_of_dvd (by decide : 0<2) (orderOf_dvd_of_pow_eq_one sq)
  rw [ord] at le
  omega

/-- Every nontrivial divisor of the odd cofactor supplies a different prime
outside the fixed component x+1. -/
theorem divisor_growth {x u : ℕ} (hx : 3≤x) (hu : Odd u) :
    (u.divisors.erase 1).card+(x+1).primeFactors.card ≤ (x^u+1).primeFactors.card := by
  classical
  let D := u.divisors.erase 1
  let T := (x^u+1).primeFactors\(x+1).primeFactors
  have exist (j : D) : ∃ r∈T, orderOf (x:ZMod r)=2*(j:ℕ) := carrier hx hu j.property
  choose g prop using exist
  let f (j : D) : T := ⟨g j,(prop j).1⟩
  have inj : Function.Injective f := by
    intro i j eq
    have val : g i=g j := congrArg Subtype.val eq
    have orders := congrArg (fun r : ℕ => orderOf (x:ZMod r)) val
    rw [(prop i).2,(prop j).2] at orders
    apply Subtype.ext
    omega
  have card : D.card≤T.card := by simpa using Fintype.card_le_of_injective f inj
  have sub : (x+1).primeFactors ⊆ (x^u+1).primeFactors := Nat.primeFactors_mono
    (by simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow x 1) (Nat.succ_ne_zero _)
  have total := Finset.card_sdiff_add_card_eq_card sub
  change T.card+(x+1).primeFactors.card = _ at total
  change D.card+_≤_
  omega

end ThreeSourcePrimitive

/- A prime dividing x^a+1 eventually exceeds any fixed threshold. -/
namespace ShiftedPowerEscape

private theorem square_le_pow {a : ℕ} (ha : 4≤a) : a^2≤2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    rw [pow_succ 2 a]
    nlinarith [Nat.mul_le_mul h h,Nat.zero_le ((a-4)^2),Nat.sub_add_cancel h]

private theorem component_dvd {x a : ℕ} (hx : 2≤x) (ha : 0<a) (L : ℕ) (hL : 0<L) :
    x^a+1 ∣ (x^L)^(2*a)-1 := by
  let N := x^a+1
  have hxa : 1≤(x^L)^(2*a) := Nat.one_le_pow _ _ (by positivity)
  have hxmod : (x:ZMod N)^a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ N).mpr (dvd_refl N)
    change ((x^a+1:ℕ):ZMod N)=0 at h
    push_cast at h
    linear_combination h
  apply (ZMod.natCast_eq_zero_iff _ N).mp
  rw [Nat.cast_sub hxa,Nat.cast_pow,Nat.cast_pow,Nat.cast_one]
  rw [←pow_mul,show L*(2*a)=a*(2*L) by ring,pow_mul,hxmod,pow_mul]
  norm_num

/-- If the shifted power is T-smooth, its whole value divides a constant
depending only on x,T times a. -/
theorem smooth_divides_linear {x a T : ℕ} (hx : 2≤x) (ha : 0<a)
    (smooth : ∀ p∈(x^a+1).primeFactors, p≤T) :
    x^a+1 ∣ ((x^T.factorial+1)*(x^T.factorial-1))*(2*a) := by
  let L := T.factorial
  let y := x^L
  have hL : 0<L := Nat.factorial_pos _
  have hy : 1<y := one_lt_pow₀ (by omega) hL.ne'
  have va : 0<2*a := by omega
  have yd : y-1≠0 := Nat.sub_ne_zero_of_lt hy
  have yu : y+1≠0 := Nat.succ_ne_zero _
  have cap : (y+1)*(y-1)*(2*a) ≠ 0 := mul_ne_zero (mul_ne_zero yu yd) va.ne'
  have nz : y^(2*a)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hy va.ne')
  have bigger := component_dvd hx ha L hL
  apply (Nat.factorization_prime_le_iff_dvd (Nat.succ_ne_zero _) cap).mp
  intro p pp
  by_cases hpf : p∈(x^a+1).primeFactors
  · let : Fact p.Prime := ⟨pp⟩
    have hpx : ¬p∣x := by
      intro h
      have hd := Nat.dvd_of_mem_primeFactors hpf
      exact pp.not_dvd_one ((Nat.dvd_add_iff_right (h.trans (dvd_pow_self x ha.ne'))).mpr hd)
    have xp : (x:ZMod p)≠0 := fun h => hpx ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have mod : (y:ZMod p)=1 := by
      obtain ⟨k,hk⟩ : p-1∣L := Nat.dvd_factorial (by have := pp.two_le; omega) (by have := smooth p hpf; omega)
      simp only [y,Nat.cast_pow,hk,pow_mul,ZMod.pow_card_sub_one_eq_one xp,one_pow]
    have hd : p∣y-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hy.le,Nat.cast_one,mod,sub_self]
    have ny : ¬p∣y := fun h => one_ne_zero (mod ▸ (ZMod.natCast_eq_zero_iff _ _).mpr h)
    have mono : padicValNat p (x^a+1) ≤ padicValNat p (y^(2*a)-1) := by
      rw [← Nat.factorization_def _ pp, ← Nat.factorization_def _ pp]
      exact (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) nz).mpr bigger p
    rw [Nat.factorization_def _ pp,Nat.factorization_def _ pp]
    change padicValNat p (x^a+1) ≤ padicValNat p ((y+1)*(y-1)*(2*a))
    rw [padicValNat.mul (mul_ne_zero yu yd) va.ne',
      padicValNat.mul yu yd]
    by_cases p2 : p=2
    · subst p
      have lte := padicValNat.pow_two_sub_one hy ny va.ne' (even_two_mul a)
      omega
    · have lte := padicValNat.pow_sub_pow (p:=p) (y:=1) (pp.odd_of_ne_two p2) hy hd ny va.ne'
      rw [one_pow] at lte
      omega
  · have h := Nat.factorization_eq_zero_of_not_dvd (fun hd => hpf (Nat.mem_primeFactors.mpr ⟨pp,hd,Nat.succ_ne_zero _⟩))
    rw [h]
    exact Nat.zero_le _

/-- Uniform escape, with an explicit threshold and no parity conditions. -/
theorem eventual_large_prime (x T : ℕ) (hx : 2≤x) :
    ∃ A : ℕ, ∀ a>A, ∃ p : ℕ, p.Prime ∧ T<p ∧ p∣x^a+1 := by
  let C := 2*((x^T.factorial+1)*(x^T.factorial-1))
  refine ⟨max 4 C,?_⟩
  intro a ha
  have high : C<a := lt_of_le_of_lt (le_max_right _ _) ha
  have floor : 4≤a := (le_max_left _ _).trans ha.le
  by_contra! none
  have smooth (p : ℕ) (hp : p∈(x^a+1).primeFactors) : p≤T := by
    by_contra! hs
    exact none p (Nat.prime_of_mem_primeFactors hp) hs (Nat.dvd_of_mem_primeFactors hp)
  have ha0 : 0<a := by omega
  have d := smooth_divides_linear hx ha0 smooth
  have hy : 1<x^T.factorial := one_lt_pow₀ (by omega) (Nat.factorial_pos _).ne'
  have pos : 0 < ((x^T.factorial+1)*(x^T.factorial-1))*(2*a) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hy)) (by omega)
  have upper := Nat.le_of_dvd pos d
  have bad : C*a<a^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right high ha0
  have lower := (square_le_pow floor).trans (Nat.pow_le_pow_left hx a)
  dsimp [C] at bad
  nlinarith

end ShiftedPowerEscape

/- A prime divisor beyond 2 and 3 for the unitary sum of a repeated prime at least five. -/
namespace PrimePrefixForest

theorem odd_target {q e : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (he : 2 ≤ e) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ q ∧ r ∣ 1+q^e := by
  have noSelf : ¬q ∣ 1+q^e := by
    have hqpow : q ∣ q^e := dvd_pow_self q (by omega)
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_iff_left hqpow).mpr h)
  by_cases parity : Even e
  · obtain ⟨k,hk⟩ := parity
    have sq4 : q^2 % 4 = 1 := by
      have := hq.odd_of_ne_two (by omega)
      rw [Nat.odd_iff] at this
      have mod4 : q%4=1 ∨ q%4=3 := by omega
      rw [Nat.pow_mod]
      rcases mod4 with h|h <;> rw [h]
    have sq3 : q^2 % 3 = 1 := by
      have h3 : ¬3 ∣ q := fun h => by
        have := (Nat.dvd_prime hq).mp h
        omega
      have mod3 : q%3=1 ∨ q%3=2 := by omega
      rw [Nat.pow_mod]
      rcases mod3 with h|h <;> rw [h]
    have mod_ (d : ℕ) (hd : 2 ≤ d) (sq : q^2 % d = 1) : q^e % d = 1 := by
      rw [hk,←two_mul,pow_mul,Nat.pow_mod,sq,one_pow,Nat.mod_eq_of_lt (by omega)]
    let b := (1+q^e)/2
    have m4 := mod_ 4 (by decide) sq4
    have m3 := mod_ 3 (by decide) sq3
    have val : 2*b = 1+q^e := by dsimp [b]; omega
    have large : 1 < b := by
      have := (Nat.le_self_pow (by omega : e≠0) q)
      omega
    have pr := Nat.minFac_prime (by omega : b≠1)
    have dvd := Nat.minFac_dvd b
    have dv : b.minFac ∣ 1+q^e := dvd.trans ⟨2,by omega⟩
    refine ⟨_,pr,?_,?_,fun h => noSelf (h ▸ dv),dv⟩
    · intro h; rw [h] at dvd; omega
    · intro h; rw [h] at dvd; omega
  · have ho : Odd e := Nat.not_even_iff_odd.mp parity
    obtain ⟨r,pr,ord⟩ := ThreeSourcePrimitive.even_order (x:=q) (by omega) (by omega : 1<e) ho
    let : Fact r.Prime := ⟨pr⟩
    have sq : (q:ZMod r)^e * (q:ZMod r)^e = 1 := by
      rw [←pow_add,←two_mul,←ord]; exact pow_orderOf_eq_one _
    have neg : (q:ZMod r)^e = -1 := by
      rcases mul_self_eq_one_iff.mp sq with one|h
      · have le := Nat.le_of_dvd (by omega : 0<e) (orderOf_dvd_of_pow_eq_one one)
        omega
      · exact h
    have dv : r ∣ 1+q^e := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [neg,add_neg_cancel]
    have nz : (q:ZMod r) ≠ 0 := by
      intro hz
      rw [hz,zero_pow (by omega : e ≠ 0),zero_mul] at sq
      exact zero_ne_one sq
    have pow := ZMod.pow_card_sub_one_eq_one nz
    have le := Nat.le_of_dvd (by have := pr.two_le; omega : 0<r-1) (orderOf_dvd_of_pow_eq_one pow)
    exact ⟨r,pr,by omega,by omega,fun h => noSelf (h ▸ dv),dv⟩

end PrimePrefixForest

/- Each divisor of the complementary odd exponent determines a distinct large
prime of the shifted power. -/
namespace LargeCohort
open Finset

theorem numerous {x u p T : ℕ} (hx : 3≤x) (odd : Odd u) (big : T<p)
    (nontriv : 1<p) (dv : p∣u) :
    (u/p).divisors.card ≤ ((x^u+1).primeFactors.filter (fun r => T<r ∧ 2*p∣r-1)).card := by
  classical
  let D := (u/p).divisors
  let R := (x^u+1).primeFactors.filter (fun r => T<r ∧ 2*p∣r-1)
  have exist (h : D) : ∃ r∈R, orderOf (x:ZMod r)=2*(p*(h:ℕ)) := by
    have hpos := Nat.pos_of_mem_divisors h.property
    have hd := Nat.dvd_of_mem_divisors h.property
    have jdv : p*(h:ℕ)∣u := by
      simpa [Nat.mul_div_cancel' dv] using Nat.mul_dvd_mul_left p hd
    have hj : 1<p*(h:ℕ) := lt_of_lt_of_le nontriv (Nat.le_mul_of_pos_right _ hpos)
    have mem := mem_erase.mpr ⟨hj.ne',Nat.mem_divisors.mpr ⟨jdv,odd.pos.ne'⟩⟩
    obtain ⟨r,rm,ord⟩ := ThreeSourcePrimitive.carrier hx odd mem
    have rp := (mem_sdiff.mp rm).1
    have pr := Nat.prime_of_mem_primeFactors rp
    let : Fact r.Prime := ⟨pr⟩
    have nz : (x:ZMod r)≠0 := by
      intro no
      rw [no,orderOf_zero] at ord
      omega
    have divis := ZMod.orderOf_dvd_card_sub_one nz
    rw [ord,←mul_assoc] at divis
    have rank : 2*p∣r-1 := (dvd_mul_right (2*p) (h:ℕ)).trans divis
    have le := Nat.le_of_dvd (show 0<r-1 by have := pr.two_le; omega) rank
    exact ⟨r,mem_filter.mpr ⟨rp,by omega,rank⟩,ord⟩
  choose g prop using exist
  let f (h : D) : R := ⟨g h,(prop h).1⟩
  have inj : Function.Injective f := by
    intro i j eq
    have val : g i=g j := congrArg Subtype.val eq
    have orders := congrArg (fun r : ℕ => orderOf (x:ZMod r)) val
    rw [(prop i).2,(prop j).2] at orders
    apply Subtype.ext
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<p) (by omega)
  simpa [D,R] using Fintype.card_le_of_injective f inj

end LargeCohort

/- Leaf capacity after charging the binary component and the other repeated
odd prime. The support classification adapts PrimePrefixSmall.small_case. -/
namespace TernaryBudget
open Finset

theorem sharp (q : ℕ) : ∃ A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
      let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 → S.card ≤ 2 →
      A < n.factorization 2 →
      (((1+3^n.factorization 3).primeFactors.erase 2).erase q).card+2 ≤
        (P.filter (fun z => ∀ c∈P, ¬c∣z+1)).card := by
  classical
  obtain ⟨a,ha⟩ := ShiftedPowerEscape.eventual_large_prime 2 (q+3) (by decide)
  refine ⟨a,?_⟩
  intro n S P hn h3 hq ne sz big
  obtain ⟨qmem,q2,qe⟩ := mem_filter.mp hq
  have qp := Nat.prime_of_mem_primeFactors qmem
  have qfive : 5≤q := by
    have low := qp.two_le
    by_contra! h
    have : q=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (this ▸ qp)
  have qpos : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp qmem
  have all : S = {3,q} := by
    symm
    apply eq_of_subset_of_card_le (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro h3 hq)
    simpa [Ne.symm ne] using sz
  have two : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  let E : Finset ℕ := {2,3,q}
  have sub : E ⊆ n.primeFactors \ P := by
    intro p hp
    simp only [E,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact mem_sdiff.mpr ⟨two,fun h => (mem_filter.mp h).2.1 rfl⟩
    · obtain ⟨mem,_,not⟩ := mem_filter.mp h3
      exact mem_sdiff.mpr ⟨mem,fun h => not (mem_filter.mp h).2.2⟩
    · exact mem_sdiff.mpr ⟨qmem,fun h => qe (mem_filter.mp h).2.2⟩
  let X := P.filter (fun r => ∃ c ∈ n.primeFactors \ P, r ∣ 1+c^n.factorization c)
  have mk {s r : ℕ} (hs : s∈E) (pr : r.Prime) (r2 : r≠2) (r3 : r≠3) (rq : r≠q)
      (div : r∣1+s^n.factorization s) : r∈X := by
    have comp : 1+s^n.factorization s∣2*n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact dvd_prod_of_mem _ (mem_sdiff.mp (sub hs)).1
    have rn := (pr.dvd_mul.mp (div.trans comp)).resolve_left
      (fun hit => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hit))
    have rf := Nat.mem_primeFactors.mpr ⟨pr,rn,hn.2.ne'⟩
    have simple : n.factorization r=1 := by
      by_contra no
      have rep : r∈S := mem_filter.mpr ⟨rf,r2,no⟩
      rw [all] at rep
      simp [r3,rq] at rep
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨rf,r2,simple⟩,s,sub hs,div⟩
  let Y := ((1+3^n.factorization 3).primeFactors.erase 2).erase q
  have ym {r : ℕ} (h : r∈Y) : r≠q ∧ r≠2 ∧ r∈(1+3^n.factorization 3).primeFactors := by
    simpa [Y,and_assoc] using h
  have yt {r : ℕ} (h : r∈Y) : r∣1+3^n.factorization 3 := Nat.dvd_of_mem_primeFactors (ym h).2.2
  have subY : Y⊆X := by
    intro r h
    obtain ⟨rq,r2,hm⟩ := ym h
    have r3 : r≠3 := by
      rintro rfl
      have c := yt h
      have pp : 3∣3^n.factorization 3 := dvd_pow_self _ (Finsupp.mem_support_iff.mp (mem_filter.mp h3).1)
      exact (by decide : ¬(3:ℕ)∣1) ((Nat.dvd_add_iff_left pp).mpr c)
    exact mk (s:=3) (by simp [E]) (Nat.prime_of_mem_primeFactors hm) r2 r3 rq (yt h)
  obtain ⟨b,bp,bgt,bd⟩ := ha _ big
  have bd' : b∣1+2^n.factorization 2 := by simpa [add_comm] using bd
  have bx := mk (s:=2) (by simp [E]) bp (by omega) (by omega) (by omega) bd'
  obtain ⟨c,cp,c2,c3,cq,cd⟩ := PrimePrefixForest.odd_target qp qfive (show 2≤n.factorization q by omega)
  have cx := mk (s:=q) (by simp [E]) cp c2 c3 cq cd
  have uniq {r s t : ℕ} (hr : r∈X) (hs : s∈E) (ht : t∈E)
      (d : r∣1+s^n.factorization s) (f : r∣1+t^n.factorization t) : s=t := by
    obtain ⟨rmem,r2,r1⟩ := mem_filter.mp (mem_filter.mp hr).1
    exact PrimePrefixForest.unique_component hn rmem r2 r1
      (mem_sdiff.mp (sub hs)).1 (mem_sdiff.mp (sub ht)).1 d f
  have bs : b∉Y := by
    intro h; have := uniq bx (by simp [E] : 2∈E) (by simp [E] : 3∈E) bd' (yt h); omega
  have cs : c∉Y := fun h => ne (uniq cx (by simp [E]) (by simp [E]) cd (yt h))
  have bc : b≠c := by
    rintro rfl
    exact q2 (uniq cx (by simp [E]) (by simp [E]) cd bd')
  have contain : insert b (insert c Y) ⊆ X := insert_subset bx (insert_subset cx subY)
  have card := (card_le_card contain).trans (PrimePrefixForest.external_simple hn P (fun p h => mem_filter.mp h))
  rw [card_insert_of_notMem (by simp [bc,bs]),card_insert_of_notMem cs] at card
  exact card

/-- Each divisor of the odd factor D of d forces another large ternary target,
in addition to every odd prime of the fixed seed 3^d+1. -/
theorem capacity {d t D q u n : ℕ} (tpos : 0<t) (oddD : Odd D) (split : d=t*D)
    (vodd : Odd u) (e : n.factorization 3=d*u) (large : 3^d+1+q+3<u)
    (cap : (((1+3^n.factorization 3).primeFactors.erase 2).erase q).card+2 ≤
       ((n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)).filter
       (fun z => ∀ c ∈ n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1), ¬c∣z+1)).card) :
      (((3^d+1).primeFactors.erase 2).erase q).card + D.divisors.card + 2 ≤
       ((n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)).filter
       (fun z => ∀ c ∈ n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1), ¬c∣z+1)).card := by
  classical
  let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let T := 3^d+1+q
  have vt : T+3<u := large
  have xbig : 3 ≤ (3:ℕ)^t := by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤t by omega)
  have many := LargeCohort.numerous (x:=3^t) (u:=D*u) (p:=u) (T:=T)
    xbig (oddD.mul vodd) ((Nat.le_add_right T 3).trans_lt vt) (((by decide : 1≤3).trans (Nat.le_add_left 3 T)).trans_lt vt) (dvd_mul_left _ _)
  have product : (3^t)^(D*u)=(3:ℕ)^n.factorization 3 := by rw [←pow_mul,e,split,mul_assoc]
  rw [Nat.mul_div_cancel _ vodd.pos,product] at many
  let Y := (((3^n.factorization 3+1).primeFactors.erase 2).erase q)
  let C := (((3^d+1).primeFactors.erase 2).erase q)
  let R := ((3^n.factorization 3+1).primeFactors.filter (fun r => T<r ∧ 2*u∣r-1))
  have sb : 2≤T := by dsimp [T]; have := Nat.one_le_pow d 3 (by decide); omega
  have csub : C⊆Y := by
    intro r hr
    obtain ⟨rq,hr⟩ := mem_erase.mp hr
    apply mem_erase.mpr ⟨rq,?_⟩
    obtain ⟨r2,rp⟩ := mem_erase.mp hr
    apply mem_erase.mpr ⟨r2,?_⟩
    apply Nat.primeFactors_mono _ (Nat.succ_ne_zero _) rp
    rw [e,pow_mul]
    simpa only [one_pow,Nat.succ_eq_add_one] using vodd.nat_add_dvd_pow_add_pow ((3:ℕ)^d) 1
  have rsub : R⊆Y := by
    intro r hr
    obtain ⟨hm,gt,_⟩ := mem_filter.mp hr
    have tq : q≤T := Nat.le_add_left _ _
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hm⟩⟩
  have dis : Disjoint C R := by
    apply disjoint_left.mpr
    intro r rc rr
    have base : r≤3^d+1 := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_erase.mp rc).2).2)
    have upper : r≤T := base.trans (Nat.le_add_right _ q)
    exact (not_lt_of_ge upper) (mem_filter.mp rr).2.1
  have total := card_le_card (union_subset csub rsub)
  rw [card_union_of_disjoint dis] at total
  have upper := cap
  rw [Nat.add_comm 1] at upper
  change Y.card+2≤(P.filter (fun z => ∀ c∈P, ¬c∣z+1)).card at upper
  change D.divisors.card≤R.card at many
  change C.card+D.divisors.card+2≤(P.filter (fun z => ∀ c∈P, ¬c∣z+1)).card
  omega

end TernaryBudget

/- Secondary collisions after the first ternary supply obstruction. The
initial candidate lists are those of the upstream table3. The refinements
use its kernel-balance facts with the two repeated odd primes 3 and q. -/
namespace Equipo2FiberRefinement
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row14 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^14 ∣ K') (prior : q ∈ ([29, 5] : List ℕ)) : q ∈ ([5] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl
  · have h16493 := S7 16493 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 16493 ∣ 1+3^14).trans hd)
    have h2749 := S1 2749 (by norm_num) (by decide) (by decide +kernel) 16493 h16493 (by decide +kernel)
    exact (S8 5 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 5 ∣ 1+3^14).trans hd) 2749 h2749 (by decide +kernel)).elim
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row17 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^17 ∣ K') (prior : q ∈ ([103, 13, 307, 7] : List ℕ)) : q ∈ ([7] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl
  · have h307 := S7 307 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 307 ∣ 1+3^17).trans hd)
    have h1021 := S7 1021 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 1021 ∣ 1+3^17).trans hd)
    exact ((by decide : 307 ≠ 1021) (S3 7 (by norm_num) (by decide) (by decide +kernel) 307 h307 1021 h1021 (by decide +kernel) (by decide +kernel))).elim
  · have h307 := S7 307 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 307 ∣ 1+3^17).trans hd)
    have h1021 := S7 1021 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 1021 ∣ 1+3^17).trans hd)
    exact ((by decide : 307 ≠ 1021) (S3 7 (by norm_num) (by decide) (by decide +kernel) 307 h307 1021 h1021 (by decide +kernel) (by decide +kernel))).elim
  · have h103 := S7 103 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 103 ∣ 1+3^17).trans hd)
    have h1021 := S7 1021 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 1021 ∣ 1+3^17).trans hd)
    have h13 := S1 13 (by norm_num) (by decide) (by decide +kernel) 103 h103 (by decide +kernel)
    exact ((by decide : 1021 ≠ 13) (S3 7 (by norm_num) (by decide) (by decide +kernel) 1021 h1021 13 h13 (by decide +kernel) (by decide +kernel))).elim
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row20 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^20 ∣ K') (prior : q ∈ ([41, 42521761, 21260881, 10630441, 139, 7] : List ℕ)) : q ∈ ([10630441, 21260881, 42521761] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl | rfl | rfl
  · have h42521761 := S7 42521761 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 42521761 ∣ 1+3^20).trans hd)
    have h21260881 := S1 21260881 (by norm_num) (by decide) (by decide +kernel) 42521761 h42521761 (by decide +kernel)
    have h10630441 := S1 10630441 (by norm_num) (by decide) (by decide +kernel) 21260881 h21260881 (by decide +kernel)
    have h139 := S1 139 (by norm_num) (by decide) (by decide +kernel) 10630441 h10630441 (by decide +kernel)
    have h38239 := S1 38239 (by norm_num) (by decide) (by decide +kernel) 10630441 h10630441 (by decide +kernel)
    exact ((by decide : 139 ≠ 38239) (S3 5 (by norm_num) (by decide) (by decide +kernel) 139 h139 38239 h38239 (by decide +kernel) (by decide +kernel))).elim
  · decide
  · decide
  · decide
  · have h42521761 := S7 42521761 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 42521761 ∣ 1+3^20).trans hd)
    have h21260881 := S1 21260881 (by norm_num) (by decide) (by decide +kernel) 42521761 h42521761 (by decide +kernel)
    have h10630441 := S1 10630441 (by norm_num) (by decide) (by decide +kernel) 21260881 h21260881 (by decide +kernel)
    have h38239 := S1 38239 (by norm_num) (by decide) (by decide +kernel) 10630441 h10630441 (by decide +kernel)
    have h239 := S1 239 (by norm_num) (by decide) (by decide +kernel) 38239 h38239 (by decide +kernel)
    exact ((by decide : 38239 ≠ 239) (S3 5 (by norm_num) (by decide) (by decide +kernel) 38239 h38239 239 h239 (by decide +kernel) (by decide +kernel))).elim
  · have h42521761 := S7 42521761 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 42521761 ∣ 1+3^20).trans hd)
    have h21260881 := S1 21260881 (by norm_num) (by decide) (by decide +kernel) 42521761 h42521761 (by decide +kernel)
    have h10630441 := S1 10630441 (by norm_num) (by decide) (by decide +kernel) 21260881 h21260881 (by decide +kernel)
    have h139 := S1 139 (by norm_num) (by decide) (by decide +kernel) 10630441 h10630441 (by decide +kernel)
    have h38239 := S1 38239 (by norm_num) (by decide) (by decide +kernel) 10630441 h10630441 (by decide +kernel)
    exact ((by decide : 139 ≠ 38239) (S3 5 (by norm_num) (by decide) (by decide +kernel) 139 h139 38239 h38239 (by decide +kernel) (by decide +kernel))).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row21 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^21 ∣ K') (prior : q ∈ ([7] : List ℕ)) : q ∈ ([] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl
  · have h2269 := S7 2269 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 2269 ∣ 1+3^21).trans hd)
    have h227 := S1 227 (by norm_num) (by decide) (by decide +kernel) 2269 h2269 (by decide +kernel)
    have h19 := S1 19 (by norm_num) (by decide) (by decide +kernel) 227 h227 (by decide +kernel)
    exact ((by decide : 2269 ≠ 19) (S3 5 (by norm_num) (by decide) (by decide +kernel) 2269 h2269 19 h19 (by decide +kernel) (by decide +kernel))).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row22 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^22 ∣ K') (prior : q ∈ ([5501, 570461, 3067, 13, 7] : List ℕ)) : q ∈ ([3067, 570461] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl | rfl
  · have h570461 := S7 570461 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 570461 ∣ 1+3^22).trans hd)
    have h3067 := S1 3067 (by norm_num) (by decide) (by decide +kernel) 570461 h570461 (by decide +kernel)
    have h59 := S1 59 (by norm_num) (by decide) (by decide +kernel) 3067 h3067 (by decide +kernel)
    exact (S8 5 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 5 ∣ 1+3^22).trans hd) 59 h59 (by decide +kernel)).elim
  · decide
  · decide
  · have h570461 := S7 570461 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 570461 ∣ 1+3^22).trans hd)
    have h3067 := S1 3067 (by norm_num) (by decide) (by decide +kernel) 570461 h570461 (by decide +kernel)
    have h59 := S1 59 (by norm_num) (by decide) (by decide +kernel) 3067 h3067 (by decide +kernel)
    exact (S8 5 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 5 ∣ 1+3^22).trans hd) 59 h59 (by decide +kernel)).elim
  · have h570461 := S7 570461 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 570461 ∣ 1+3^22).trans hd)
    have h3067 := S1 3067 (by norm_num) (by decide) (by decide +kernel) 570461 h570461 (by decide +kernel)
    have h59 := S1 59 (by norm_num) (by decide) (by decide +kernel) 3067 h3067 (by decide +kernel)
    exact (S8 5 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 5 ∣ 1+3^22).trans hd) 59 h59 (by decide +kernel)).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row25 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^25 ∣ K') (prior : q ∈ ([151, 19, 22996651, 29, 5] : List ℕ)) : q ∈ ([22996651] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl | rfl
  · have h22996651 := S7 22996651 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 22996651 ∣ 1+3^25).trans hd)
    have h223 := S1 223 (by norm_num) (by decide) (by decide +kernel) 22996651 h22996651 (by decide +kernel)
    exact ((by decide : 22996651 ≠ 223) (S3 7 (by norm_num) (by decide) (by decide +kernel) 22996651 h22996651 223 h223 (by decide +kernel) (by decide +kernel))).elim
  · have h22996651 := S7 22996651 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 22996651 ∣ 1+3^25).trans hd)
    have h223 := S1 223 (by norm_num) (by decide) (by decide +kernel) 22996651 h22996651 (by decide +kernel)
    exact ((by decide : 22996651 ≠ 223) (S3 7 (by norm_num) (by decide) (by decide +kernel) 22996651 h22996651 223 h223 (by decide +kernel) (by decide +kernel))).elim
  · decide
  · have h22996651 := S7 22996651 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 22996651 ∣ 1+3^25).trans hd)
    have h223 := S1 223 (by norm_num) (by decide) (by decide +kernel) 22996651 h22996651 (by decide +kernel)
    exact ((by decide : 22996651 ≠ 223) (S3 7 (by norm_num) (by decide) (by decide +kernel) 22996651 h22996651 223 h223 (by decide +kernel) (by decide +kernel))).elim
  · have h22996651 := S7 22996651 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 22996651 ∣ 1+3^25).trans hd)
    have h223 := S1 223 (by norm_num) (by decide) (by decide +kernel) 22996651 h22996651 (by decide +kernel)
    exact ((by decide : 22996651 ≠ 223) (S3 7 (by norm_num) (by decide) (by decide +kernel) 22996651 h22996651 223 h223 (by decide +kernel) (by decide +kernel))).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row28 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^28 ∣ K') (prior : q ∈ ([41, 430697, 3121, 7] : List ℕ)) : q ∈ ([7, 3121, 430697] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl
  · have h430697 := S7 430697 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 430697 ∣ 1+3^28).trans hd)
    have h3121 := S1 3121 (by norm_num) (by decide) (by decide +kernel) 430697 h430697 (by decide +kernel)
    have h223 := S1 223 (by norm_num) (by decide) (by decide +kernel) 3121 h3121 (by decide +kernel)
    exact ((by decide : 3121 ≠ 223) (S3 7 (by norm_num) (by decide) (by decide +kernel) 3121 h3121 223 h223 (by decide +kernel) (by decide +kernel))).elim
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row31 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^31 ∣ K') (prior : q ∈ ([6883, 1721, 41, 7] : List ℕ)) : q ∈ ([] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl
  · have h22434744889 := S7 22434744889 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 22434744889 ∣ 1+3^31).trans hd)
    have h2243474489 := S1 2243474489 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 (by decide +kernel)
    exact ((by decide : 22434744889 ≠ 2243474489) (S3 5 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 2243474489 h2243474489 (by decide +kernel) (by decide +kernel))).elim
  · have h22434744889 := S7 22434744889 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 22434744889 ∣ 1+3^31).trans hd)
    have h2243474489 := S1 2243474489 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 (by decide +kernel)
    exact ((by decide : 22434744889 ≠ 2243474489) (S3 5 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 2243474489 h2243474489 (by decide +kernel) (by decide +kernel))).elim
  · have h22434744889 := S7 22434744889 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 22434744889 ∣ 1+3^31).trans hd)
    have h2243474489 := S1 2243474489 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 (by decide +kernel)
    exact ((by decide : 22434744889 ≠ 2243474489) (S3 5 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 2243474489 h2243474489 (by decide +kernel) (by decide +kernel))).elim
  · have h22434744889 := S7 22434744889 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 22434744889 ∣ 1+3^31).trans hd)
    have h2243474489 := S1 2243474489 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 (by decide +kernel)
    exact ((by decide : 22434744889 ≠ 2243474489) (S3 5 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 2243474489 h2243474489 (by decide +kernel) (by decide +kernel))).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row32 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^32 ∣ K') (prior : q ∈ ([926510094425921, 6883, 1721, 41, 7] : List ℕ)) : q ∈ ([926510094425921] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl | rfl
  · decide
  · have h926510094425921 := S7 926510094425921 prime_926510094425921 (by decide) (by decide +kernel) ((by decide +kernel : 926510094425921 ∣ 1+3^32).trans hd)
    have h22434744889 := S1 22434744889 (by norm_num) (by decide) (by decide +kernel) 926510094425921 h926510094425921 (by decide +kernel)
    have h2243474489 := S1 2243474489 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 (by decide +kernel)
    exact ((by decide : 22434744889 ≠ 2243474489) (S3 5 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 2243474489 h2243474489 (by decide +kernel) (by decide +kernel))).elim
  · have h926510094425921 := S7 926510094425921 prime_926510094425921 (by decide) (by decide +kernel) ((by decide +kernel : 926510094425921 ∣ 1+3^32).trans hd)
    have h22434744889 := S1 22434744889 (by norm_num) (by decide) (by decide +kernel) 926510094425921 h926510094425921 (by decide +kernel)
    have h2243474489 := S1 2243474489 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 (by decide +kernel)
    exact ((by decide : 22434744889 ≠ 2243474489) (S3 5 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 2243474489 h2243474489 (by decide +kernel) (by decide +kernel))).elim
  · have h926510094425921 := S7 926510094425921 prime_926510094425921 (by decide) (by decide +kernel) ((by decide +kernel : 926510094425921 ∣ 1+3^32).trans hd)
    have h22434744889 := S1 22434744889 (by norm_num) (by decide) (by decide +kernel) 926510094425921 h926510094425921 (by decide +kernel)
    have h2243474489 := S1 2243474489 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 (by decide +kernel)
    exact ((by decide : 22434744889 ≠ 2243474489) (S3 5 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 2243474489 h2243474489 (by decide +kernel) (by decide +kernel))).elim
  · have h926510094425921 := S7 926510094425921 prime_926510094425921 (by decide) (by decide +kernel) ((by decide +kernel : 926510094425921 ∣ 1+3^32).trans hd)
    have h22434744889 := S1 22434744889 (by norm_num) (by decide) (by decide +kernel) 926510094425921 h926510094425921 (by decide +kernel)
    have h2243474489 := S1 2243474489 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 (by decide +kernel)
    exact ((by decide : 22434744889 ≠ 2243474489) (S3 5 (by norm_num) (by decide) (by decide +kernel) 22434744889 h22434744889 2243474489 h2243474489 (by decide +kernel) (by decide +kernel))).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row33 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^33 ∣ K') (prior : q ∈ ([661, 331, 83, 7] : List ℕ)) : q ∈ ([] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl
  · have h176419 := S7 176419 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 176419 ∣ 1+3^33).trans hd)
    have h8821 := S1 8821 (by norm_num) (by decide) (by decide +kernel) 176419 h176419 (by decide +kernel)
    have h401 := S1 401 (by norm_num) (by decide) (by decide +kernel) 8821 h8821 (by decide +kernel)
    exact (S8 67 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 67 ∣ 1+3^33).trans hd) 401 h401 (by decide +kernel)).elim
  · have h176419 := S7 176419 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 176419 ∣ 1+3^33).trans hd)
    have h8821 := S1 8821 (by norm_num) (by decide) (by decide +kernel) 176419 h176419 (by decide +kernel)
    have h401 := S1 401 (by norm_num) (by decide) (by decide +kernel) 8821 h8821 (by decide +kernel)
    exact (S8 67 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 67 ∣ 1+3^33).trans hd) 401 h401 (by decide +kernel)).elim
  · have h176419 := S7 176419 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 176419 ∣ 1+3^33).trans hd)
    have h8821 := S1 8821 (by norm_num) (by decide) (by decide +kernel) 176419 h176419 (by decide +kernel)
    have h401 := S1 401 (by norm_num) (by decide) (by decide +kernel) 8821 h8821 (by decide +kernel)
    exact (S8 67 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 67 ∣ 1+3^33).trans hd) 401 h401 (by decide +kernel)).elim
  · have h176419 := S7 176419 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 176419 ∣ 1+3^33).trans hd)
    have h8821 := S1 8821 (by norm_num) (by decide) (by decide +kernel) 176419 h176419 (by decide +kernel)
    have h401 := S1 401 (by norm_num) (by decide) (by decide +kernel) 8821 h8821 (by decide +kernel)
    exact (S8 67 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 67 ∣ 1+3^33).trans hd) 401 h401 (by decide +kernel)).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row34 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^34 ∣ K') (prior : q ∈ ([956353, 68311, 8539, 5] : List ℕ)) : q ∈ ([] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl
  · have h1743831169 := S7 1743831169 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 1743831169 ∣ 1+3^34).trans hd)
    exact (S8 5 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 5 ∣ 1+3^34).trans hd) 1743831169 h1743831169 (by decide +kernel)).elim
  · have h1743831169 := S7 1743831169 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 1743831169 ∣ 1+3^34).trans hd)
    exact (S8 5 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 5 ∣ 1+3^34).trans hd) 1743831169 h1743831169 (by decide +kernel)).elim
  · have h1743831169 := S7 1743831169 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 1743831169 ∣ 1+3^34).trans hd)
    exact (S8 5 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 5 ∣ 1+3^34).trans hd) 1743831169 h1743831169 (by decide +kernel)).elim
  · have h956353 := S7 956353 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 956353 ∣ 1+3^34).trans hd)
    have h68311 := S1 68311 (by norm_num) (by decide) (by decide +kernel) 956353 h956353 (by decide +kernel)
    have h8539 := S1 8539 (by norm_num) (by decide) (by decide +kernel) 68311 h68311 (by decide +kernel)
    exact ((by decide : 956353 ≠ 8539) (S3 7 (by norm_num) (by decide) (by decide +kernel) 956353 h956353 8539 h8539 (by decide +kernel) (by decide +kernel))).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row35 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^35 ∣ K') (prior : q ∈ ([547, 137, 374857981681, 2851, 23] : List ℕ)) : q ∈ ([374857981681] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl | rfl
  · have h374857981681 := S7 374857981681 prime_374857981681 (by decide) (by decide +kernel) ((by decide +kernel : 374857981681 ∣ 1+3^35).trans hd)
    have h6709 := S1 6709 (by norm_num) (by decide) (by decide +kernel) 374857981681 h374857981681 (by decide +kernel)
    exact (S8 61 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 61 ∣ 1+3^35).trans hd) 6709 h6709 (by decide +kernel)).elim
  · have h374857981681 := S7 374857981681 prime_374857981681 (by decide) (by decide +kernel) ((by decide +kernel : 374857981681 ∣ 1+3^35).trans hd)
    have h6709 := S1 6709 (by norm_num) (by decide) (by decide +kernel) 374857981681 h374857981681 (by decide +kernel)
    exact (S8 61 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 61 ∣ 1+3^35).trans hd) 6709 h6709 (by decide +kernel)).elim
  · decide
  · have h374857981681 := S7 374857981681 prime_374857981681 (by decide) (by decide +kernel) ((by decide +kernel : 374857981681 ∣ 1+3^35).trans hd)
    have h6709 := S1 6709 (by norm_num) (by decide) (by decide +kernel) 374857981681 h374857981681 (by decide +kernel)
    exact (S8 61 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 61 ∣ 1+3^35).trans hd) 6709 h6709 (by decide +kernel)).elim
  · have h374857981681 := S7 374857981681 prime_374857981681 (by decide) (by decide +kernel) ((by decide +kernel : 374857981681 ∣ 1+3^35).trans hd)
    have h6709 := S1 6709 (by norm_num) (by decide) (by decide +kernel) 374857981681 h374857981681 (by decide +kernel)
    exact (S8 61 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 61 ∣ 1+3^35).trans hd) 6709 h6709 (by decide +kernel)).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row37 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^37 ∣ K') (prior : q ∈ ([18427, 271, 17] : List ℕ)) : q ∈ ([] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl
  · have h56737873 := S7 56737873 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 56737873 ∣ 1+3^37).trans hd)
    have h53831 := S1 53831 (by norm_num) (by decide) (by decide +kernel) 56737873 h56737873 (by decide +kernel)
    have h2243 := S1 2243 (by norm_num) (by decide) (by decide +kernel) 53831 h53831 (by decide +kernel)
    exact ((by decide : 56737873 ≠ 2243) (S3 17 (by norm_num) (by decide) (by decide +kernel) 56737873 h56737873 2243 h2243 (by decide +kernel) (by decide +kernel))).elim
  · have h18427 := S7 18427 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 18427 ∣ 1+3^37).trans hd)
    have h56737873 := S7 56737873 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 56737873 ∣ 1+3^37).trans hd)
    exact ((by decide : 18427 ≠ 56737873) (S3 17 (by norm_num) (by decide) (by decide +kernel) 18427 h18427 56737873 h56737873 (by decide +kernel) (by decide +kernel))).elim
  · have h107671 := S7 107671 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 107671 ∣ 1+3^37).trans hd)
    have h56737873 := S7 56737873 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 56737873 ∣ 1+3^37).trans hd)
    have h43 := S1 43 (by norm_num) (by decide) (by decide +kernel) 107671 h107671 (by decide +kernel)
    have h53831 := S1 53831 (by norm_num) (by decide) (by decide +kernel) 56737873 h56737873 (by decide +kernel)
    have h2243 := S1 2243 (by norm_num) (by decide) (by decide +kernel) 53831 h53831 (by decide +kernel)
    exact ((by decide : 43 ≠ 2243) (S3 11 (by norm_num) (by decide) (by decide +kernel) 43 h43 2243 h2243 (by decide +kernel) (by decide +kernel))).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row38 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^38 ∣ K') (prior : q ∈ ([5301533, 126227, 157, 79, 5] : List ℕ)) : q ∈ ([] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl | rfl | rfl | rfl
  · have h25480398173 := S7 25480398173 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 25480398173 ∣ 1+3^38).trans hd)
    exact (S6 7 (by norm_num) (by decide) (by decide +kernel) 25480398173 h25480398173 (by decide +kernel)).elim
  · have h25480398173 := S7 25480398173 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 25480398173 ∣ 1+3^38).trans hd)
    exact (S6 7 (by norm_num) (by decide) (by decide +kernel) 25480398173 h25480398173 (by decide +kernel)).elim
  · have h25480398173 := S7 25480398173 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 25480398173 ∣ 1+3^38).trans hd)
    exact (S6 7 (by norm_num) (by decide) (by decide +kernel) 25480398173 h25480398173 (by decide +kernel)).elim
  · have h25480398173 := S7 25480398173 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 25480398173 ∣ 1+3^38).trans hd)
    exact (S6 7 (by norm_num) (by decide) (by decide +kernel) 25480398173 h25480398173 (by decide +kernel)).elim
  · have h25480398173 := S7 25480398173 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 25480398173 ∣ 1+3^38).trans hd)
    exact (S6 7 (by norm_num) (by decide) (by decide +kernel) 25480398173 h25480398173 (by decide +kernel)).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem row39 {m K K' q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3,q} : Finset ℕ))
    (E : (2^m+1)*K' * ∏ p ∈ P, (p+1) = 2^(m+1)*K * ∏ p ∈ P, p)
    (hd : 1+3^39 ∣ K') (prior : q ∈ ([157, 79] : List ℕ)) : q ∈ ([] : List ℕ) := by
  obtain ⟨S1,_,S3,_,_,S6,S7,S8⟩ := facts hP hK E
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
  rcases prior with rfl | rfl
  · have h2887 := S7 2887 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 2887 ∣ 1+3^39).trans hd)
    exact (S6 19 (by norm_num) (by decide) (by decide +kernel) 2887 h2887 (by decide +kernel)).elim
  · have h2887 := S7 2887 (by norm_num) (by decide) (by decide +kernel) ((by decide +kernel : 2887 ∣ 1+3^39).trans hd)
    exact (S6 19 (by norm_num) (by decide) (by decide +kernel) 2887 h2887 (by decide +kernel)).elim

/- All allowable ternary residues and second repeated primes, after pruning
the first candidate lists by independent supply collisions. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem sharp {n q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∈ n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1))
    (hq : q ∈ n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1))
    (ne : q≠3) (count : (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)).card ≤ 2)
    (ds : d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ))
    (res : n.factorization 3 % (2*d)=d) :
    (d,q) ∈ ([(6, 5), (6, 19), (6, 37), (6, 73), (8, 7), (8, 97), (8, 193), (9, 19), (9, 37), (10, 5), (12, 7), (12, 41), (12, 6481), (14, 5), (15, 31), (15, 61), (16, 31), (16, 61), (16, 21523361), (17, 7), (20, 10630441), (20, 21260881), (20, 42521761), (22, 3067), (22, 570461), (23, 5), (23, 79), (23, 98519), (23, 74480363), (23, 23535794707), (25, 22996651), (26, 5), (26, 266442959), (26, 4795973261), (28, 7), (28, 3121), (28, 430697), (29, 5), (29, 2692999), (29, 5385997), (32, 926510094425921), (35, 374857981681)] : List (ℕ × ℕ)) := by
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
  have eq : S={3,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h3 hq)
    simpa [Ne.symm ne] using count
  have spec (p : ℕ) : p ∈ ({3,q} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n := by
    rw [←eq]
    change p ∈ n.primeFactors.filter _ ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp,odd,repeated⟩
      have prime := Nat.prime_of_mem_primeFactors hp
      have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨prime,odd,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    · rintro ⟨prime,odd,sq⟩
      have bound := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      refine ⟨Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩,odd,?_⟩
      omega
  have ht := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1.table3 hn spec (by simp)
  obtain ⟨m,K,K',P,hP,hK,E,seed⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1.setup hn spec (z:=3) (by simp)
  have prior {l : List ℕ} (avoid : 3 ∉ l)
      (hit : ∃ c ∈ l, c ∈ ({3,q} : Finset ℕ)) : q∈l := by
    obtain ⟨c,hc,mem⟩ := hit
    rcases Finset.mem_insert.mp mem with ce | cq
    · subst c
      exact (avoid hc).elim
    · simpa [Finset.mem_singleton.mp cq] using hc
  have hd := (one_add_pow_dvd_of_odd_mul (z:=3) res).trans seed
  simp only [Finset.mem_insert,Finset.mem_singleton] at ds
  rcases ds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := prior (l:=[73, 37, 19, 5]) (by decide +kernel) (ht (6,[73, 37, 19, 5]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl | rfl <;> decide +kernel
  · have h := prior (l:=[193, 97, 7]) (by decide +kernel) (ht (8,[193, 97, 7]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl <;> decide +kernel
  · have h := prior (l:=[37, 19]) (by decide +kernel) (ht (9,[37, 19]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl <;> decide +kernel
  · have h := prior (l:=[5]) (by decide +kernel) (ht (10,[5]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl
    decide +kernel
  · have h := prior (l:=[41, 6481, 7]) (by decide +kernel) (ht (12,[41, 6481, 7]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl <;> decide +kernel
  · have h := prior (l:=[29, 5]) (by decide +kernel) (ht (14,[29, 5]) (by decide +kernel) res)
    have out := row14 hP hK E hd h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl
    decide +kernel
  · have h := prior (l:=[61, 31]) (by decide +kernel) (ht (15,[61, 31]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl <;> decide +kernel
  · have h := prior (l:=[21523361, 61, 31]) (by decide +kernel) (ht (16,[21523361, 61, 31]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl <;> decide +kernel
  · have h := prior (l:=[103, 13, 307, 7]) (by decide +kernel) (ht (17,[103, 13, 307, 7]) (by decide +kernel) res)
    have out := row17 hP hK E hd h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl
    decide +kernel
  · have h := prior (l:=[41, 42521761, 21260881, 10630441, 139, 7]) (by decide +kernel) (ht (20,[41, 42521761, 21260881, 10630441, 139, 7]) (by decide +kernel) res)
    have out := row20 hP hK E hd h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl <;> decide +kernel
  · have h := prior (l:=[7]) (by decide +kernel) (ht (21,[7]) (by decide +kernel) res)
    have out := row21 hP hK E hd h
    exact False.elim (List.not_mem_nil out)
  · have h := prior (l:=[5501, 570461, 3067, 13, 7]) (by decide +kernel) (ht (22,[5501, 570461, 3067, 13, 7]) (by decide +kernel) res)
    have out := row22 hP hK E hd h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl <;> decide +kernel
  · have h := prior (l:=[23535794707, 79, 74480363, 98519, 5]) (by decide +kernel) (ht (23,[23535794707, 79, 74480363, 98519, 5]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have h := prior (l:=[151, 19, 22996651, 29, 5]) (by decide +kernel) (ht (25,[151, 19, 22996651, 29, 5]) (by decide +kernel) res)
    have out := row25 hP hK E hd h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl
    decide +kernel
  · have h := prior (l:=[4795973261, 266442959, 5]) (by decide +kernel) (ht (26,[4795973261, 266442959, 5]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl <;> decide +kernel
  · have h := prior (l:=[41, 430697, 3121, 7]) (by decide +kernel) (ht (28,[41, 430697, 3121, 7]) (by decide +kernel) res)
    have out := row28 hP hK E hd h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl <;> decide +kernel
  · have h := prior (l:=[5385997, 2692999, 5]) (by decide +kernel) (ht (29,[5385997, 2692999, 5]) (by decide +kernel) res)
    have out := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl | rfl | rfl <;> decide +kernel
  · have h := prior (l:=[6883, 1721, 41, 7]) (by decide +kernel) (ht (31,[6883, 1721, 41, 7]) (by decide +kernel) res)
    have out := row31 hP hK E hd h
    exact False.elim (List.not_mem_nil out)
  · have h := prior (l:=[926510094425921, 6883, 1721, 41, 7]) (by decide +kernel) (ht (32,[926510094425921, 6883, 1721, 41, 7]) (by decide +kernel) res)
    have out := row32 hP hK E hd h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl
    decide +kernel
  · have h := prior (l:=[661, 331, 83, 7]) (by decide +kernel) (ht (33,[661, 331, 83, 7]) (by decide +kernel) res)
    have out := row33 hP hK E hd h
    exact False.elim (List.not_mem_nil out)
  · have h := prior (l:=[956353, 68311, 8539, 5]) (by decide +kernel) (ht (34,[956353, 68311, 8539, 5]) (by decide +kernel) res)
    have out := row34 hP hK E hd h
    exact False.elim (List.not_mem_nil out)
  · have h := prior (l:=[547, 137, 374857981681, 2851, 23]) (by decide +kernel) (ht (35,[547, 137, 374857981681, 2851, 23]) (by decide +kernel) res)
    have out := row35 hP hK E hd h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at out
    rcases out with rfl
    decide +kernel
  · have h := prior (l:=[18427, 271, 17]) (by decide +kernel) (ht (37,[18427, 271, 17]) (by decide +kernel) res)
    have out := row37 hP hK E hd h
    exact False.elim (List.not_mem_nil out)
  · have h := prior (l:=[5301533, 126227, 157, 79, 5]) (by decide +kernel) (ht (38,[5301533, 126227, 157, 79, 5]) (by decide +kernel) res)
    have out := row38 hP hK E hd h
    exact False.elim (List.not_mem_nil out)
  · have h := prior (l:=[157, 79]) (by decide +kernel) (ht (39,[157, 79]) (by decide +kernel) res)
    have out := row39 hP hK E hd h
    exact False.elim (List.not_mem_nil out)

end Equipo2FiberRefinement

/- A long prefix containing recurrent ternary multipliers forces a prime divisor
of exact order twice the entire odd cofactor of the ternary exponent. -/
namespace PrimePrefixPrimitive
open Finset

private theorem lift_order {G : Type*} [Monoid G] (x : G) (s U : ℕ)
    (h : orderOf (x^(2^s)) = 2*U) : orderOf x = 2*(2^s*U) := by
  induction s generalizing U with
  | zero => simpa using h
  | succ s ih =>
    rw [pow_succ, pow_mul] at h
    have dvd : 2 ∣ orderOf (x^(2^s)) := by
      refine dvd_trans ?_ (orderOf_pow_dvd (x:=x^(2^s)) 2)
      rw [h]
      exact dvd_mul_right _ _
    rw [orderOf_pow_of_dvd (by decide : (2:ℕ)≠0) dvd] at h
    have z := Nat.div_mul_cancel dvd
    rw [h] at z
    have a := ih (2*U) (by omega)
    rw [a,pow_succ]
    ring

theorem large_cofactor (f m : ℕ → ℕ) (inc : StrictMono f)
    (edge : ∀ j, f (j+1)+1=m j*f j) (often : ∀ N : ℕ, ∃ j≥N, 3 ∣ m j)
    (T : ℕ) :
    ∃ k : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n →
      (∀ j≤k, f j ∈ n.primeFactors ∧ n.factorization (f j)=1) →
      ∀ d : ℕ, 2≤d → d≤39 → n.factorization 3%(2*d)=d →
      ∃ u r : ℕ, Odd u ∧ T<u ∧ n.factorization 3=d*u ∧ r.Prime ∧
        orderOf (3:ZMod r)=2*n.factorization 3 ∧ T<r ∧ r≠2 ∧ r∣1+3^n.factorization 3 := by
  obtain ⟨k,hk⟩ := PrimePrefixValuations.simultaneous f m inc edge {3}
    (fun _ => 39*(T+2)+1) (by simp; decide) (by simpa using often)
  refine ⟨k,?_⟩
  intro n hn pref d dmin dmax mod
  have lower := hk n hn pref 3 (by simp)
  let u := 2*(n.factorization 3/(2*d))+1
  have odd : Odd u := ⟨_,rfl⟩
  have e : n.factorization 3=d*u := by
    have a := Nat.mod_add_div (n.factorization 3) (2*d)
    rw [mod] at a
    dsimp [u]
    nlinarith
  have grow : T+2<u := by
    by_contra! fail
    have upper := Nat.mul_le_mul dmax fail
    omega
  obtain ⟨s,D,oddD,hd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d≠0)
  let U := D*u
  have hu : u≤U := Nat.le_mul_of_pos_left u oddD.pos
  have oU : Odd U := oddD.mul odd
  have mem : U∈U.divisors.erase 1 := mem_erase.mpr ⟨by omega,Nat.mem_divisors_self (n:=U) oU.pos.ne'⟩
  have b : 3≤(3:ℕ)^(2^s) := by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤(2:ℕ)^s from Nat.one_le_pow _ _ (by decide))
  obtain ⟨r,memr,ord⟩ := ThreeSourcePrimitive.carrier b oU mem
  have eq : n.factorization 3=2^s*U := by rw [e,hd,Nat.mul_assoc]
  have ord' : orderOf ((3:ZMod r)^(2^s))=2*U := by simpa using ord
  have order : orderOf (3:ZMod r)=2*n.factorization 3 := by rw [eq]; exact lift_order _ _ _ ord'
  have mr := (mem_sdiff.mp memr).1
  have pr := Nat.prime_of_mem_primeFactors mr
  have ee : u≤n.factorization 3 := e ▸ Nat.le_mul_of_pos_left u (by omega)
  let : Fact r.Prime := ⟨pr⟩
  have nz : (3:ZMod r)≠0 := by
    intro no
    rw [no,orderOf_zero] at order
    omega
  have le := Nat.le_of_dvd (by have := pr.two_le; omega : 0<r-1)
    (ZMod.orderOf_dvd_card_sub_one nz)
  rw [order] at le
  refine ⟨u,r,odd,by omega,e,pr,order,by omega,by omega,?_⟩
  simpa [eq,pow_mul,Nat.add_comm] using Nat.dvd_of_mem_primeFactors mr
end PrimePrefixPrimitive

/- Primitive ternary carriers: exponent coprimality, square criterion, and second suppliers.
The lemma exponent_or_wieferich is from @cbastean's merged reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R1. -/
namespace PrimePrefixSupplier
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem exponent_or_wieferich {p r e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : e ≠ 0)
    (h : p^2 ∣ 1+r^e) : p ∣ e ∨ r^(p-1) ≡ 1 [MOD p^2] := by
  by_cases hpe : p ∣ e
  · exact Or.inl hpe
  right
  let _ : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hzero := (ZMod.natCast_eq_zero_iff (1+r^e) (p^2)).mpr h
  push_cast at hzero
  have hneg : (r : ZMod (p^2))^e = -1 := by linear_combination hzero
  have hr := (isUnit_pow_iff he).mp (show IsUnit ((r : ZMod (p^2))^e) by rw [hneg]; exact isUnit_one.neg)
  obtain ⟨u,hu⟩ := hr
  have ho : orderOf u ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    push_cast
    rw [hu, Nat.mul_comm 2 e, pow_mul, hneg]
    norm_num
  have hoc : (orderOf u).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp (hd.trans ho) with hd | hd
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    · exact hpe hd
  have hcard := orderOf_dvd_card (x := u)
  have ht : (p^2).totient = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
  rw [ZMod.card_units_eq_totient, ht] at hcard
  have hpow := orderOf_dvd_iff_pow_eq_one.mp (hoc.dvd_of_dvd_mul_left hcard)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [← hu]
  exact congrArg Units.val hpow

theorem carrier_coprime {r d u : ℕ} (pr : r.Prime) (big : 39 < r) (small : d ≤ 39)
    (ord : orderOf ((3:ZMod r)^d) = 2*u) : r.Coprime (d*u) := by
  let : Fact r.Prime := ⟨pr⟩
  have nz : (3 : ZMod r) ≠ 0 := by
    change ((3 : ℕ) : ZMod r) ≠ 0
    exact fun z => by have := Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_eq_zero_iff _ _).mp z); omega
  have od := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero d nz))
  rw [ord] at od
  have hdu : 2*u ≤ r-1 := Nat.le_of_dvd (by omega) od
  have hu : 0 < u := by
    have := Nat.pos_of_dvd_of_pos od (by omega)
    omega
  have hd : 0 < d := by
    by_contra! z
    have eq : d=0 := by omega
    simp [eq] at ord
    omega
  apply pr.coprime_iff_not_dvd.mpr
  rintro h
  rcases pr.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd hd h; omega
  · have := Nat.le_of_dvd hu h; omega

theorem carrier_square {r d u e : ℕ} (pr : r.Prime) (big : 39 < r) (small : d ≤ 39)
    (decomp : e=d*u) (ord : orderOf ((3:ZMod r)^d) = 2*u)
    (sq : r^2 ∣ 1+3^e) : r^2 ∣ 3^(r-1)-1 := by
  have nd := pr.coprime_iff_not_dvd.mp (carrier_coprime pr big small ord)
  rw [←decomp] at nd
  have he : e ≠ 0 := fun h => nd (h ▸ dvd_zero r)
  have cong := (exponent_or_wieferich pr (by omega) he sq).resolve_left nd
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 3))).mp cong.symm

theorem other_supplier {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (rep : r^2 ∣ n) (h3 : 3 ∈ n.primeFactors)
    (single : ¬ r^2 ∣ 1+3^n.factorization 3) :
    ∃ s ∈ n.primeFactors, s ≠ 3 ∧ r ∣ 1+s^n.factorization s := by
  classical
  let g (p : ℕ) := 1+p^n.factorization p
  have hprod : r^2 ∣ ∏ s ∈ n.primeFactors, g s := by
    change r^2 ∣ ∏ s ∈ n.primeFactors, (1+s^n.factorization s)
    rw [prod_eq_two_mul hn]
    exact rep.trans (dvd_mul_left _ _)
  rw [←mul_prod_erase _ _ h3] at hprod
  have hd : r ∣ ∏ s ∈ n.primeFactors.erase 3, g s := by
    by_contra nh
    exact single (((pr.coprime_iff_not_dvd.mpr nh).pow_left 2).dvd_of_dvd_mul_right hprod)
  obtain ⟨s,hs,hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp hd
  exact ⟨s,(mem_erase.mp hs).2,(mem_erase.mp hs).1,hd⟩

theorem prefix_not_supplier {n r M k : ℕ} {m f : ℕ → ℕ} (pr : r.Prime)
    (many : n.factorization r ≠ 1) (big : M < r)
    (bounded : ∀ j < k, m j ≤ M)
    (edge : ∀ j, f (j+1)+1=m j*f j)
    (simplicity : ∀ i ≤ k, (f i).Prime ∧ n.factorization (f i)=1) :
    ∀ j < k, ¬r ∣ 1+(f (j+1))^n.factorization (f (j+1)) := by
  intro j hj hd
  rw [(simplicity _ (by omega : j+1≤k)).2,pow_one,add_comm,edge] at hd
  rcases pr.dvd_mul.mp hd with hm|hf
  · have pos : 0 < m j := by
      by_contra! h
      have eq : m j = 0 := by omega
      simpa [eq] using edge j
    have := Nat.le_of_dvd pos hm
    have := bounded j hj
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (simplicity j (by omega)).1).mp hf
    exact many (eq ▸ (simplicity j (by omega)).2)
theorem other_supplier_outside_prefix {n r M k : ℕ} {m f : ℕ → ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (rep : r^2 ∣ n)
    (h3 : 3 ∈ n.primeFactors) (single : ¬r^2 ∣ 1+3^n.factorization 3) (big : M < r)
    (bounded : ∀ j < k, m j ≤ M) (edge : ∀ j, f (j+1)+1=m j*f j)
    (simplicity : ∀ i ≤ k, (f i).Prime ∧ n.factorization (f i)=1) :
    ∃ s ∈ n.primeFactors, s ≠ 3 ∧ r ∣ 1+s^n.factorization s ∧ ∀ j < k, s ≠ f (j+1) := by
  obtain ⟨s,hs,ne,hd⟩ := other_supplier hn pr rep h3 single
  refine ⟨s,hs,ne,hd,?_⟩
  intro j hj eq
  have val := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp rep
  exact prefix_not_supplier pr (by omega) big bounded edge simplicity j hj (eq ▸ hd)

end PrimePrefixSupplier

/- A bounded number of divisors prevents smooth integers from growing freely. -/
namespace PrimePrefixRough
open Finset
private theorem list_depth (l : List ℕ) (all : ∀ p∈l, Nat.Prime p) :
    l.length < l.prod.divisors.card := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have prime : p.Prime := all p (by simp)
    have rest : ∀ x∈l, Nat.Prime x := fun x h => all x (by simp [h])
    have pos : 0<l.prod := List.prod_pos (fun x h => (rest x h).pos)
    have product := Nat.mul_pos prime.pos pos
    have sub : l.prod.divisors ⊆ (p*l.prod).divisors := by
      intro j hj
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hj).trans (dvd_mul_left _ _),product.ne'⟩
    have ne : l.prod.divisors ≠ (p*l.prod).divisors := by
      intro eq
      have top := Nat.mem_divisors_self (n:=p*l.prod) product.ne'
      rw [←eq] at top
      have le := Nat.le_of_dvd pos (Nat.dvd_of_mem_divisors top)
      nlinarith [prime.two_le]
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    simpa using (show l.length+1 < (p*l.prod).divisors.card by have := ih rest; omega)

theorem rough {u C T : ℕ} (pos : u≠0) (tp : 1≤T) (cap : (u.divisors.erase 1).card≤C)
    (big : T^C < u) : ∃ p∈u.primeFactors, T<p := by
  by_contra! smooth
  have depth := list_depth u.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h)
  rw [Nat.prod_primeFactorsList pos] at depth
  have one : 1∈u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,pos⟩
  have card := card_erase_of_mem one
  have len : u.primeFactorsList.length≤C := by omega
  have prod := List.prod_le_pow_card u.primeFactorsList T (fun p hp =>
    smooth p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))
  rw [Nat.prod_primeFactorsList pos] at prod
  exact (not_lt_of_ge (prod.trans (Nat.pow_le_pow_right tp len))) big
end PrimePrefixRough

/- Products along a graph with unique incoming edges. -/
namespace Equipo2Forest
open Finset

theorem forest_product (P : Finset ℕ) (w G : ℕ → ℚ)
    (pos : ∀ p ∈ P, 0 < w p) (base : ∀ p ∈ P, w p ≤ G p)
    (unique : ∀ c ∈ P, ∀ r ∈ P, ∀ s ∈ P, c ∣ r+1 → c ∣ s+1 → r=s)
    (step : ∀ c ∈ P, ∀ r ∈ P, c ∣ r+1 → w c * G r ≤ G c) :
    (∏ p ∈ P, w p) ≤ ∏ p ∈ P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1), G p := by
  classical
  let L := P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)
  let A := P \ L
  have aP : A ⊆ P := sdiff_subset
  have lP : L ⊆ P := filter_subset _ _
  have next (r : ℕ) (hr : r ∈ A) : ∃ c ∈ P, c ∣ r+1 := by
    by_contra! h
    exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨aP hr,h⟩)
  choose child cm cd using next
  let g (r : ℕ) := if hr : r ∈ A then child r hr else 0
  have gm (r : ℕ) (h : r ∈ A) : g r ∈ P := by simpa [g,h] using cm r h
  have gd (r : ℕ) (h : r ∈ A) : g r ∣ r+1 := by simpa [g,h] using cd r h
  have inj : Set.InjOn g (A : Set ℕ) := by
    intro r hr s hs eq
    apply unique (g r) (gm r hr) r (aP hr) s (aP hs) (gd r hr)
    simpa [eq] using gd s hs
  let I := A.image g
  have iP : I ⊆ P := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact gm _ hr
  have selected : (∏ c ∈ I, w c)*(∏ r ∈ A, G r) ≤ ∏ c ∈ I, G c := by
    dsimp only [I]
    rw [prod_image inj,prod_image inj,←prod_mul_distrib]
    apply prod_le_prod
    · intro r hr
      exact mul_nonneg (pos _ (gm _ hr)).le ((pos _ (aP hr)).trans_le (base _ (aP hr))).le
    · intro r hr
      exact step _ (gm _ hr) _ (aP hr) (gd _ hr)
  have rem : (∏ c ∈ P \ I, w c) ≤ ∏ c ∈ P \ I, G c :=
    prod_le_prod (fun c h => (pos _ (mem_sdiff.mp h).1).le) (fun c h => base _ (mem_sdiff.mp h).1)
  have all : (∏ c ∈ P, w c)*(∏ r ∈ A, G r) ≤ ∏ c ∈ P, G c := by
    rw [←prod_sdiff iP,←prod_sdiff iP (f:=G),mul_assoc]
    exact mul_le_mul rem selected (mul_nonneg
      (prod_nonneg (fun i hi => (pos i (iP hi)).le))
      (prod_nonneg (fun i hi => ((pos i (aP hi)).trans_le (base i (aP hi))).le))) (by
      apply prod_nonneg; intro i hi
      exact ((pos i (mem_sdiff.mp hi).1).trans_le (base i (mem_sdiff.mp hi).1)).le)
  have gp : 0 < ∏ r ∈ A, G r := prod_pos (fun r hr => (pos _ (aP hr)).trans_le (base _ (aP hr)))
  rw [←prod_sdiff lP (f:=G),mul_comm (∏ r ∈ P \ L, G r)] at all
  exact le_of_mul_le_mul_right all gp

end Equipo2Forest

/- Product bound for terminal factors beyond a linear cutoff. -/
namespace Equipo2Leaves

theorem leaf_tail (H : ℕ → ℚ) (U : Finset ℕ) (W : ℕ) (card : U.card ≤ W)
    (large : ∀ p ∈ U, 10000*(W+1) < p)
    (nonneg : ∀ p ∈ U, 0 ≤ H p)
    (pointwise : ∀ p ∈ U, H p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) :
    (∏ p ∈ U, H p) ≤ 5000/4999 := by
  let T : ℚ := 10000*((W:ℚ)+1)
  have Tpos : 0 < T := by unfold T; positivity
  have bound (V : Finset ℕ) (sub : V ⊆ U) :
      (∏ p ∈ V, H p) * (T-2*V.card) ≤ T := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert p V hp ih =>
      have vsub := (Finset.subset_insert p V).trans sub
      have h := ih vsub
      have hh := sub (Finset.mem_insert_self p V)
      have q : T+1 ≤ (p:ℚ) := by
        have := large p hh
        dsimp [T]
        exact_mod_cast (show 10000*(W+1)+1 ≤ p by omega)
      have vc : (V.card:ℚ) ≤ W := by exact_mod_cast (Finset.card_le_card vsub).trans card
      have positive : 0 ≤ T - 2*((V.card:ℚ)+1) := by dsimp [T]; linarith
      have pp : 0 < (p:ℚ)-1 := by linarith
      have step : H p*(T-2*((V.card:ℚ)+1)) ≤ T-2*V.card := by
        calc
          _ ≤ (((p:ℚ)+1)/((p:ℚ)-1))*(T-2*((V.card:ℚ)+1)) :=
            mul_le_mul_of_nonneg_right (pointwise p hh) positive
          _ ≤ _ := by
            rw [div_mul_eq_mul_div,div_le_iff₀ pp]
            nlinarith only [q,(Nat.cast_nonneg V.card : (0:ℚ) ≤ V.card)]
      rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, Nat.cast_add,Nat.cast_one]
      calc
        _ = (∏ x ∈ V, H x) * (H p * (T-2*((V.card:ℚ)+1))) := by ring
        _ ≤ (∏ x ∈ V, H x) * (T-2*V.card) :=
          mul_le_mul_of_nonneg_left step (Finset.prod_nonneg fun x hx => nonneg x (vsub hx))
        _ ≤ _ := h
  have h := bound U (Finset.Subset.refl _)
  have mass : 0 ≤ ∏ x ∈ U, H x := Finset.prod_nonneg nonneg
  have uc : (U.card:ℚ) ≤ W := by exact_mod_cast card
  have coeff : 4999*T ≤ 5000*(T-2*U.card) := by dsimp [T]; linarith
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<4999)).mpr
  apply le_of_mul_le_mul_left (a:=T) _ Tpos
  nlinarith only [mul_le_mul_of_nonneg_left coeff mass,h]

end Equipo2Leaves

/- A finite prime-square product bound with an exact certificate through 256.
The head/tail split follows Equipo2Abundancy by the cyclo agent; using the
spacing of odd integers gives the smaller cutoff and the factor 512/511. -/
namespace Equipo2SquareProduct
open Finset

theorem odd_square_tail (S : Finset ℕ) (odd : ∀ p ∈ S, Odd p) :
    ∀ N : ℕ, 3 ≤ N → (∀ p ∈ S, N ≤ p) →
    (∏ p ∈ S, (1+1/(p:ℚ)^2)) ≤ (2*((N:ℚ)-1))/(2*((N:ℚ)-1)-1) := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro N hN _
    have h : (3:ℚ) ≤ N := by exact_mod_cast hN
    simp only [prod_empty]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  | insert p S small ih =>
    intro N hN hNs
    have hNp := hNs p (mem_insert_self _ _)
    have np : (N:ℚ) ≤ p := by exact_mod_cast hNp
    have n : (3:ℚ) ≤ N := by exact_mod_cast hN
    have hp : (0:ℚ)<p := by linarith
    have denp : 0 < 2*((p:ℚ)-1)-1 := by linarith
    have denn : 0 < 2*((N:ℚ)-1)-1 := by linarith
    have denq : 0 < 2*((p:ℚ)+2-1)-1 := by linarith
    have oddS : ∀ t ∈ S, Odd t := fun t h => odd t (mem_insert_of_mem h)
    have space (t : ℕ) (ht : t ∈ S) : p+2 ≤ t := by
      have := small t ht
      have a := Nat.odd_iff.mp (odd p (mem_insert_self _ _))
      have b := Nat.odd_iff.mp (oddS t ht)
      omega
    have ht := ih oddS (p+2) (by omega) space
    push_cast at ht
    rw [prod_insert (fun h => (lt_irrefl p) (small p h))]
    calc
      _ ≤ (1+1/(p:ℚ)^2)*(2*((p:ℚ)+2-1)/(2*((p:ℚ)+2-1)-1)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ (2*((p:ℚ)-1))/(2*((p:ℚ)-1)-1) := by
        rw [←mul_div_assoc,div_le_div_iff₀ denq denp]
        field_simp
        nlinarith
      _ ≤ (2*((N:ℚ)-1))/(2*((N:ℚ)-1)-1) := by
        apply (div_le_div_iff₀ denp denn).mpr
        nlinarith


end Equipo2SquareProduct

/- Independent 128-term prime-product certificates. The block factorization
follows the team's SimpleBudget, with exact rational rounding of each block. -/
namespace Equipo2FourSquare
open Finset
private theorem join_blocks (term : ℕ → ℚ) (n : ℕ) :
    (∏ j ∈ range (128*n), term j) =
      ∏ i ∈ range n, ∏ j ∈ range 128, term (128*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.mul_succ,prod_range_add,ih]

private theorem block_certificate (i : ℕ) (hi : i<32) :
    let allowed (p : ℕ) : Bool :=
      if p ≤ 63 then decide (p.Prime ∧ 5 ≤ p) else Nat.gcd p (Nat.factorial 63) == 1
    let term (p : ℕ) : ℚ := if allowed p then 1+1/(p:ℚ)^2 else 1
    let caps : List ℕ := [109283132, 100071701, 100022663, 100010575, 100005407, 100004141, 100002748, 100001937, 100001540, 100001154, 100000853, 100000931, 100000746, 100000568, 100000433, 100000405, 100000383, 100000317, 100000322, 100000241, 100000216, 100000253, 100000182, 100000166, 100000133, 100000151, 100000123, 100000162, 100000120, 100000099, 100000112, 100000093]
    (∏ j ∈ range 128, term (128*i+j)) ≤ ((caps[i]?).getD 0 : ℕ)/100000000 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
theorem prime_square_product (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5≤p) :
    ∏ p ∈ P, (1+1/(p:ℚ)^2) ≤ 109438/100000 := by
  let allowed (p : ℕ) : Bool :=
    if p ≤ 63 then decide (p.Prime ∧ 5 ≤ p) else Nat.gcd p (Nat.factorial 63) == 1
  have eligible {p : ℕ} (h : p.Prime ∧ 5 ≤ p) : allowed p = true := by
    unfold allowed
    split_ifs with hsmall
    · simpa using h
    · exact beq_iff_eq.mpr (h.1.coprime_iff_not_dvd.mpr (fun hd => hsmall (h.1.dvd_factorial.mp hd)))
  let term (p : ℕ) : ℚ := if allowed p then 1+1/(p:ℚ)^2 else 1
  let caps : List ℕ := [109283132, 100071701, 100022663, 100010575, 100005407, 100004141, 100002748, 100001937, 100001540, 100001154, 100000853, 100000931, 100000746, 100000568, 100000433, 100000405, 100000383, 100000317, 100000322, 100000241, 100000216, 100000253, 100000182, 100000166, 100000133, 100000151, 100000123, 100000162, 100000120, 100000099, 100000112, 100000093]
  let cap (i : ℕ) : ℚ := ((caps[i]?).getD 0 : ℕ)/100000000
  have bnd : ∏ i ∈ range 32, ∏ j ∈ range 128, term (128*i+j) ≤ ∏ i ∈ range 32, cap i := by
    apply prod_le_prod _ (fun i hi => block_certificate i (mem_range.mp hi))
    intro i _
    apply prod_nonneg
    intro j _
    change 0 ≤ (if allowed (128*i+j) then 1+1/((128*i+j:ℕ):ℚ)^2 else 1)
    split <;> positivity
  have cert : (∏ p ∈ (range 4096).filter (fun p => allowed p), (1+1/(p:ℚ)^2)) *
      (8190/8189:ℚ) ≤ 109438/100000 := by
    rw [prod_filter]
    change (∏ p ∈ range (128*32), term p) * _ ≤ _
    rw [join_blocks]
    apply (mul_le_mul_of_nonneg_right bnd (by norm_num : (0:ℚ)≤8190/8189)).trans
    dsimp only [cap,caps]
    decide +kernel
  let w (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  change ∏ p ∈ P, w p ≤ _
  rw [← prod_filter_mul_prod_filter_not P (fun p => p<4096) w]
  have head : P.filter (fun p => p<4096) ⊆ (range 4096).filter (fun p => allowed p) := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr h',eligible (hP _ h)⟩
  have h := prod_le_prod_of_subset_of_one_le (f := w) head (fun _ _ => by unfold w; positivity)
    (fun p _ _ => by unfold w; exact le_add_of_nonneg_right (by positivity))
  have t := Equipo2SquareProduct.odd_square_tail (P.filter fun p => ¬p<4096)
    (fun p hp => (hP p (mem_filter.mp hp).1).1.odd_of_ne_two (by have := (mem_filter.mp hp).2; omega))
    4096 (by decide) (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
  norm_num only [Nat.cast_ofNat, show 2*((4096:ℚ)-1)=8190 by norm_num,
    show (8190:ℚ)-1=8189 by norm_num] at t
  exact (mul_le_mul h t (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))
    (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))).trans cert

end Equipo2FourSquare

/- Exact abundancy compensated by the square-power factor of every simple prime. -/
namespace AllSimpleCompensation
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem abundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p) = 2 := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  calc
    _ = ∏ p ∈ n.primeFactors, ((1 + (p:ℚ)^n.factorization p) / (p:ℚ)^n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p h
      field_simp [hp p h]
      exact add_comm _ _
    _ = (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^n.factorization p)) /
        (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) := Finset.prod_div_distrib _ _
    _ = (2*(n:ℚ))/n := by
      congr 1
      · exact_mod_cast prod_eq_two_mul hn
      · exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
    _ = 2 := by field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn.2.ne']


private theorem base_bound {p k b e : ℕ} (bp : 1≤b) (hp : b≤p) (he : k≤e) :
    1+1/(p:ℚ)^e ≤ 1+1/(b:ℚ)^k := by
  apply add_le_add_right
  apply one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (by omega : 0<b)) _)
  exact_mod_cast (Nat.pow_le_pow_left hp k).trans (Nat.pow_le_pow_right (by omega : 0<p) he)

theorem impossible_relaxed {n : ℕ} {E P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (edef : E=n.primeFactors.filter (fun p => p≠2 ∧ p≠3 ∧ n.factorization p≠1))
    (pdef : P=n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    (ha : 15≤n.factorization 2) (he : ¬3∣n ∨ 15≤n.factorization 3)
    (budget : ∏ p∈E∪P,(1+1/(p:ℚ)^2) ≤ 10947/10000)
    (potential : ∏ p∈P,((p:ℚ)*(p+1)/(p^2+1)) ≤
      (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000)*(5000/4999)) : False := by
  have em (p : ℕ) : p∈E ↔ p∈n.primeFactors ∧ p≠2 ∧ p≠3 ∧ n.factorization p≠1 := by simp [edef]
  have pm (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by simp [pdef]
  have large_mem {p : ℕ} (hp : p.Prime) (h : 15≤n.factorization p) : p∈n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp,?_,hn.2.ne'⟩
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at h
    omega
  have pf2 := large_mem Nat.prime_two ha
  have e3 (hd : 3∣n) : 15≤n.factorization 3 := he.resolve_left (fun no => no hd)
  have ep : Disjoint E P := disjoint_left.mpr (fun p h k => ((em p).mp h).2.2.2 ((pm p).mp k).2.2)
  have two : 2∉E∪P := by simp [edef,pdef]
  have three : 3∉E∪P := by
    by_cases hd : 3∣n
    · have := e3 hd
      simp [edef,pdef]; omega
    · simp [edef,pdef,Nat.factorization_eq_zero_of_not_dvd hd]
  let D := if 3∣n then insert 3 (E∪P) else E∪P
  have parts : n.primeFactors=insert 2 D := by
    by_cases hd : 3∣n
    · have pf3 := large_mem Nat.prime_three (e3 hd)
      ext p
      simp only [D,if_pos hd,mem_insert,mem_union,em,pm]
      grind
    · have no : 3∉n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
      ext p
      simp only [D,if_neg hd,mem_insert,mem_union,em,pm]
      grind
  let c (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  let u (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/(p^2+1)
  have up (p : ℕ) : 0 < u p := by unfold u; positivity
  have cp (p : ℕ) : 0 ≤ c p := by unfold c; positivity
  let c3 : ℚ := if 3∣n then c 3 else 1
  have c3pos : 0 ≤ c3 := by unfold c3; split <;> first | exact cp _ | norm_num
  have eq : c 2*(c3*((∏ p∈E,c p)*(∏ p∈P,(1+1/(p:ℚ)))))=2 := by
    have a := abundancy hn
    change ∏ p∈n.primeFactors,c p = _ at a
    have simple : (∏ p∈P,c p) = ∏ p∈P,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      simp [c,((pm p).mp hp).2.2]
    by_cases hd : 3∣n
    · simpa only [parts,D,if_pos hd,prod_insert (by simp [two] : 2∉insert 3 (E∪P)),
        prod_insert three,prod_union ep,simple,c3] using a
    · simpa only [parts,D,if_neg hd,prod_insert two,prod_union ep,simple,c3,one_mul] using a
  have eb : (∏ p∈E,c p) ≤ ∏ p∈E,u p := by
    apply prod_le_prod (fun p _ => cp p)
    intro p hp
    obtain ⟨pf,_,_,ne⟩ := (em p).mp hp
    have pp := Nat.prime_of_mem_primeFactors pf
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    exact base_bound pp.one_le (le_refl _) (by omega)
  have split_prod : (∏ p∈P,(1+1/(p:ℚ))) = (∏ p∈P,u p)*(∏ p∈P,w p) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors ((pm p).mp hp).1).ne_zero
    have den : (p:ℚ)^2+1≠0 := by positivity
    unfold u w
    field_simp [nz,den]
  have mid := mul_le_mul_of_nonneg_right eb (prod_nonneg (fun p (_ : p∈P) => (by positivity : (0:ℚ)≤1+1/p)))
  conv_rhs at mid => rw [split_prod,←mul_assoc,←prod_union ep]
  have wp : 0 ≤ ∏ p∈P,w p := prod_nonneg (fun p _ => by unfold w; positivity)
  have bound := mid.trans (mul_le_mul budget potential wp (by norm_num))
  have b2 : c 2≤1+1/(2:ℚ)^15 := base_bound (by decide) (le_refl _) ha
  have b3 : c3≤1+1/(3:ℚ)^15 := by
    unfold c3
    split
    · exact base_bound (by decide) (le_refl _) (e3 (by assumption))
    · norm_num
  have whole := mul_le_mul b2 (mul_le_mul b3 bound
    (mul_nonneg (prod_nonneg (fun p _ => cp p)) (prod_nonneg (fun p _ => by positivity))) (by positivity))
    (mul_nonneg c3pos (mul_nonneg (prod_nonneg (fun p _ => cp p)) (prod_nonneg (fun p _ => by positivity)))) (by positivity)
  rw [eq] at whole
  norm_num at whole


end AllSimpleCompensation

/- If 5 and 7 are leaves, 19 and 13 each have a child and cannot be leaves. -/
namespace PrimeFourLeaves
open Finset
private theorem one_spike (G : ℕ → ℚ) (U : Finset ℕ) (p k : ℕ) (a b : ℚ)
    (nneg : ∀ r∈U, 0≤G r) (card : U.card≤k+1) (gb : 1≤b) (ab : b≤a)
    (one : G p≤a) (rest : ∀ r∈U, r≠p → G r≤b) : ∏ r∈U,G r ≤ a*b^k := by
  classical
  have estimate (V : Finset ℕ) (h : V⊆U) (np : p∉V) (j : ℕ) (v : V.card≤j) :
      (∏ r∈V,G r)≤b^j := by
    calc _ ≤ ∏ _r∈V,b := prod_le_prod (fun r hr => nneg r (h hr)) (fun r hr => rest r (h hr) (fun eq => np (eq ▸ hr)))
         _ = b^V.card := prod_const _
         _ ≤ _ := pow_le_pow_right₀ gb v
  by_cases mem : p ∈ U
  · have cap := estimate (U.erase p) (erase_subset ..) (by simp) k
       (by rw [card_erase_of_mem mem];omega)
    rw [←mul_prod_erase U G mem]
    exact mul_le_mul one cap (prod_nonneg (fun r h => nneg r (mem_of_mem_erase h))) (by linarith)
  · exact (estimate U (Subset.rfl) mem _ card).trans (by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_right ab (by positivity))

theorem four_leaf_budget (G : ℕ → ℚ) (U : Finset ℕ) (card : U.card≤4)
    (pos : ∀ p∈U, 0≤G p)
    (g5 : G 5≤126145/100000) (g7 : G 7≤121344/100000)
    (g11 : G 11≤111138/100000)
    (h : ∀ p∈U, p≠5 → p≠7 → G p≤111138/100000)
    (tail : ∀ p∈U, p≠5 → p≠7 → p≠11 → p≠13 → p≠19 → G p≤107362/100000)
    (ban19 : 5∈U → 19∉U) (ban13 : 7∈U → 13∉U) :
    (∏ p∈U,G p) ≤ (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000) := by
  classical
  by_cases f : 5∈U
  · by_cases s : 7∈U
    · let V := (U.erase 5).erase 7
      have sub : V⊆U := (erase_subset ..).trans (erase_subset ..)
      have sm : 7∈U.erase 5 := by simp [s]
      have cap : V.card≤2 := by dsimp [V]; rw [card_erase_of_mem sm,card_erase_of_mem f];omega
      have top := one_spike G V 11 1 (111138/100000) (107362/100000) (fun p hp => pos p (sub hp)) cap
        (by norm_num) (by norm_num) g11 (by
          intro p hp p11
          obtain ⟨p7,u⟩ := mem_erase.mp hp
          obtain ⟨p5,hp'⟩ := mem_erase.mp u
          exact tail p hp' p5 p7 p11 (fun eq => ban13 s (eq ▸ hp')) (fun eq => ban19 f (eq ▸ hp')))
      rw [← mul_prod_erase U G f, ←mul_prod_erase (U.erase 5) G sm]
      change G 5*(G 7*∏ p∈V,G p)≤_
      rw [pow_one] at top
      calc _ ≤ (126145/100000)*((121344/100000)*((111138/100000)*(107362/100000))) :=
              mul_le_mul g5 (mul_le_mul g7 top (prod_nonneg (fun _ z => pos _ (sub z))) (by norm_num))
                (mul_nonneg (pos _ s) (prod_nonneg fun _ z => pos _ (sub z))) (by norm_num)
           _ = _ := by ring
    · have val := one_spike G U 5 3 (126145/100000) (111138/100000) pos card
        (by norm_num) (by norm_num) g5 (fun p hp p5 => h p hp p5 (fun eq => s (eq ▸ hp)))
      exact val.trans (by norm_num)
  · have val := one_spike G U 7 3 (121344/100000) (111138/100000) pos card
      (by norm_num) (by norm_num) g7 (fun p hp p7 => h p hp (fun eq => f (eq ▸ hp)) p7)
    exact val.trans (by norm_num)
end PrimeFourLeaves

/- Sparse rational potential for the normalized terminal-factor bound.
The finite certificate checks every exceptional smaller neighbor and returns
to the ordinary potential once the row cutoff is reached. -/


namespace Equipo2Four

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem sparse_potential :
    ∃ G : ℕ → ℚ,
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      (p:ℚ)*(p+1)/((p:ℚ)^2+1) ≤ G p) ∧
    (∀ c r : ℕ, c.Prime → 5 ≤ c → r.Prime → 5 ≤ r → c ∣ r+1 →
      ((c:ℚ)*(c+1)/((c:ℚ)^2+1)) * G r ≤ G c) ∧
    (∀ p : ℕ, G p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) ∧
    G 5 ≤ 126145/100000 ∧ G 7 ≤ 121344/100000 ∧ G 11 ≤ 111138/100000 ∧
    G 13 ≤ 108350/100000 ∧ G 17 ≤ 107362/100000 ∧ G 19 ≤ 109332/100000 ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ≠ 5 → p ≠ 7 → p ≠ 11 → p ≠ 13 →
      p ≠ 17 → p ≠ 19 → G p ≤ 107362/100000) := by
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/((p:ℚ)^2+1)
  let ordinary (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let caps (p : ℕ) : ℕ :=
    if p = 5 then 12614500 else
    if p = 7 then 12134400 else
    if p = 11 then 11113800 else
    if p = 13 then 10834285 else
    if p = 17 then 10736200 else
    if p = 19 then 10932566 else
    if p = 23 then 10736200 else
    if p = 29 then 10736200 else
    if p = 37 then 10414707 else
    if p = 43 then 10271845 else
    if p = 67 then 10174830 else
    if p = 73 then 10148043 else
    if p = 101 then 10174830 else
    if p = 103 then 10119936 else
    if p = 257 then 10043823 else
    if p = 401 then 10027433 else
    if p = 617 then 10023573 else
    if p = 823 then 10023573 else
    if p = 1021 then 10012785 else
    if p = 1459 then 10012785 else
    if p = 2467 then 10007379 else
    if p = 2917 then 10005931 else
    if p = 3083 then 10005044 else
    if p = 4933 then 10003325 else
    0
  let cutoff (p : ℕ) : ℕ :=
    if p = 5 then 23 else
    if p = 7 then 25 else
    if p = 11 then 75 else
    if p = 13 then 168 else
    if p = 17 then 116 else
    if p = 19 then 50 else
    if p = 23 then 66 else
    if p = 29 then 53 else
    if p = 37 then 137 else
    if p = 43 then 458 else
    if p = 67 then 731 else
    if p = 73 then 1566 else
    if p = 101 then 264 else
    if p = 103 then 850 else
    if p = 257 then 3966 else
    if p = 401 then 7841 else
    if p = 617 then 2712 else
    if p = 823 then 1752 else
    if p = 1021 then 6674 else
    if p = 1459 then 3373 else
    if p = 2467 then 6015 else
    if p = 2917 then 7991 else
    if p = 3083 then 11107 else
    if p = 4933 then 15410 else
    0
  let row (i : Fin 24) : ℕ := ([5,7,11,13,17,19,23,29,37,43,67,73,101,103,257,401,617,823,1021,1459,2467,2917,3083,4933] : List ℕ)[i.val]?.getD 0
  let bound (p : ℕ) : ℚ := (caps p : ℚ)/10000000
  let G (p : ℕ) := if (∃ i, row i = p) then min (ordinary p) (bound p) else ordinary p
  have upper (p : ℕ) : G p ≤ ordinary p := by
    dsimp [G]; split_ifs <;> simp
  have ord_mono {p r : ℕ} (hp : 1 < p) (hr : p ≤ r) : ordinary r ≤ ordinary p := by
    have hp' : 1 < (p:ℚ) := by exact_mod_cast hp
    have hr' : (p:ℚ) ≤ r := by exact_mod_cast hr
    apply (div_le_div_iff₀ (by linarith : 0 < (r:ℚ)-1)
      (by linarith : 0 < (p:ℚ)-1)).mpr
    nlinarith
  have cert : ∀ i : Fin 24, let c := row i
      2 ≤ cutoff c ∧ cutoff c < 22*c ∧ w c ≤ bound c ∧
      w c*ordinary (cutoff c) ≤ bound c ∧
      ∀ k : Fin 11, let r := 2*c*k.val-1
        r < cutoff c → 5 ≤ r → r.Prime → w c * G r ≤ bound c := by
    intro i
    fin_cases i <;> decide +kernel
  have plain {c : ℕ} (hc : 5 ≤ c) : w c ≤ ordinary c := by
    have h : (5:ℚ) ≤ c := by exact_mod_cast hc
    apply (div_le_div_iff₀ (by positivity : (0:ℚ)<(c:ℚ)^2+1) (by linarith : 0 < (c:ℚ)-1)).mpr
    nlinarith [sq_nonneg (c:ℚ)]
  have base (p : ℕ) (hp : 5 ≤ p) : w p ≤ G p := by
    dsimp [G]
    split_ifs with h
    · obtain ⟨i,rfl⟩ := h
      exact le_min (plain hp) (cert i).2.2.1
    · exact plain hp
  have step (c r : ℕ) (pc : c.Prime) (hc : 5 ≤ c) (pr : r.Prime) (hr : 5 ≤ r)
      (hd : c ∣ r+1) : w c * G r ≤ G c := by
    have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr (by omega)
    have two : 2 ∣ r+1 := (pr.odd_of_ne_two (by omega)).add_one.two_dvd
    obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd two hd
    have kpos : 0 < k := by
      by_contra! no
      have hz : k=0 := by omega
      simp [hz] at hk
    have grow : 2*c ≤ r+1 := by nlinarith only [hk,Nat.mul_le_mul_left (2*c) kpos]
    have wpos : 0 ≤ w c := by dsimp [w]; positivity
    have weak : w c * G r ≤ ordinary c := by
      have cg : (5:ℚ) ≤ c := by exact_mod_cast hc
      have rg : 2*(c:ℚ) ≤ r+1 := by exact_mod_cast grow
      have rr : (5:ℚ) ≤ r := by exact_mod_cast hr
      apply (mul_le_mul_of_nonneg_left (upper r) wpos).trans
      dsimp [w,ordinary]
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (by exact mul_pos (by positivity) (by linarith) : 0 < ((c:ℚ)^2+1)*((r:ℚ)-1))
        (by linarith : 0 < (c:ℚ)-1)).mpr
      have hrg : 0 ≤ (r:ℚ)+1-2*c := by linarith
      have hfactor : 0 ≤ ((c:ℚ)+1)*((c:ℚ)+1)*((r:ℚ)+1-2*c) := by positivity
      nlinarith only [hfactor,cg,sq_nonneg ((c:ℚ)-1)]
    change w c * G r ≤ (if (∃ i, row i = c) then min (ordinary c) (bound c) else ordinary c)
    split_ifs with h
    · apply le_min weak
      obtain ⟨i,rfl⟩ := h
      by_cases far : cutoff (row i) ≤ r
      · exact ((mul_le_mul_of_nonneg_left (upper r) wpos).trans
          (mul_le_mul_of_nonneg_left (ord_mono (by have := (cert i).1; omega) far) wpos)).trans (cert i).2.2.2.1
      · have tiny : k < 11 := by
          by_contra! big
          have := Nat.mul_le_mul_left (2*row i) big
          have := (cert i).2.1
          omega
        have eq : 2*row i*k-1=r := by omega
        have near := (cert i).2.2.2.2 ⟨k,tiny⟩
        dsimp only at near
        rw [eq] at near
        exact near (by omega) hr pr
    · exact weak
  refine ⟨G,fun p _ hp => base p hp,step,upper,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try exact (by decide +kernel)
  intro p pr lo n5 n7 n11 n13 n17 n19
  by_cases h : 31 ≤ p
  · exact ((upper p).trans (ord_mono (by decide : 1 < 31) h)).trans (by decide +kernel)
  · have finite : ∀ j : Fin 31, j.val.Prime → 5 ≤ j.val → j.val ≠ 5 → j.val ≠ 7 →
        j.val ≠ 11 → j.val ≠ 13 → j.val ≠ 17 → j.val ≠ 19 → j.val=23 ∨ j.val=29 := by decide
    have choices := finite ⟨p,by omega⟩ pr lo n5 n7 n11 n13 n17 n19
    change p=23 ∨ p=29 at choices
    rcases choices with rfl | rfl <;> decide +kernel

end Equipo2Four

/- Upper bounds for the normalized product when a small leaf is missing. -/
namespace PrimeFourLeaves
open Finset

private theorem exceptions (G V : ℕ → ℚ) (U E : Finset ℕ) (b : ℚ) (k : ℕ)
    (card : U.card≤k) (pos : ∀ p∈U, 0≤G p) (bp : 1≤b)
    (vp : ∀ p∈E, 1≤V p)
    (bound : ∀ p∈U, G p ≤ b * (if p∈E then V p else 1)) :
    ∏ p∈U,G p ≤ b^k * ∏ p∈E,V p := by
  classical
  have a := prod_le_prod pos bound
  rw [prod_mul_distrib,prod_const,prod_ite_mem] at a
  have subset : U∩E⊆E := inter_subset_right
  have p1 := prod_le_prod_of_subset_of_one_le subset
    (fun p hp => (vp p (subset hp)).trans' (by norm_num)) (fun p hp _ => vp p hp)
  exact a.trans (mul_le_mul (pow_le_pow_right₀ bp card) p1
    (prod_nonneg (fun p hp => (vp p (subset hp)).trans' (by norm_num))) (by positivity))

theorem missing_leaf_budget (G : ℕ → ℚ) (U : Finset ℕ)
    (cases : (U.card≤6 ∧ 5∉U) ∨ (U.card≤5 ∧ 7∉U))
    (pos : ∀ p∈U, 0≤G p)
    (g5 : G 5≤126145/100000) (g7 : G 7≤121344/100000)
    (g11 : G 11≤111138/100000) (g13 : G 13≤108350/100000) (g19 : G 19≤109332/100000)
    (tail : ∀ p∈U, p≠5 → p≠7 → p≠11 → p≠13 → p≠19 → G p≤107362/100000)
    (ban19 : 5∈U → 19∉U) (ban13 : 7∈U → 13∉U) :
    (∏ p∈U,G p) ≤ (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000) := by
  classical
  let b : ℚ := 107362/100000
  let V (p : ℕ) : ℚ := (if p=5 then 126145 else if p=7 then 121344 else if p=11 then 111138
    else if p=13 then 108350 else if p=19 then 109332 else 107362) / 107362
  have vp (p : ℕ) : 1≤V p := by unfold V; repeat' split <;> norm_num
  have val (E : Finset ℕ) (k : ℕ) (card : U.card≤k)
      (cover : ∀ p∈U, p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=19 → p∈E) :
      ∏ p∈U,G p ≤ b^k * ∏ p∈E,V p := by
    apply exceptions G V U E b k card pos (by norm_num [b]) (fun p _ => vp p)
    intro p hp
    by_cases sp : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=19
    · rw [if_pos (cover p hp sp)]
      rcases sp with rfl|rfl|rfl|rfl|rfl <;> norm_num [b,V] at * <;> assumption
    · have low := tail p hp (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      have vp' : 1≤(if p∈E then V p else 1) := by split <;> first | exact vp _ | rfl
      exact low.trans (by simpa using mul_le_mul_of_nonneg_left vp' (show 0≤b by norm_num [b]))
  have case0 (m : 5∉U ∧ 7∈U) (card : U.card≤6) : (∏ p∈U,G p) ≤ (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000) := by
    have cut := val {7,11,19} 6 card (by
      intro p hp alt
      simp only [mem_insert,mem_singleton]
      grind)
    exact cut.trans (by norm_num [b,V,prod_insert])
  have case1 (m : 5∈U ∧ 7∉U) (card : U.card≤5) : (∏ p∈U,G p) ≤ (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000) := by
    have cut := val {5,11,13} 5 card (by
      intro p hp alt
      simp only [mem_insert,mem_singleton]
      grind)
    exact cut.trans (by norm_num [b,V,prod_insert])
  have case2 (m : 5∉U ∧ 7∉U) (card : U.card≤6) : (∏ p∈U,G p) ≤ (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000) := by
    have cut := val {11,13,19} 6 card (by
      intro p hp alt
      simp only [mem_insert,mem_singleton]
      grind)
    exact cut.trans (by norm_num [b,V,prod_insert])
  by_cases f : 5∈U
  · have ⟨card,no⟩ := cases.resolve_left (fun h => h.2 f)
    exact case1 ⟨f,no⟩ card
  · by_cases s : 7∈U
    · exact case0 ⟨f,s⟩ (cases.resolve_right (fun h => h.2 s)).1
    · exact case2 ⟨f,s⟩ (by rcases cases with h|h <;> omega)
end PrimeFourLeaves

/- Any budget W on the leaves forces five small leaves when the binary exponent is large
and the ternary component is absent or also has a large exponent. -/
namespace PrimePrefixLeaves
open Finset
theorem five_small_leaves {n W : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 15 ≤ n.factorization 2) (he : ¬3∣n ∨ 15 ≤ n.factorization 3) :
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    let L := P.filter (fun z => ∀ c∈P, ¬c∣z+1)
    let U := L.filter (fun z => z ≤ 10000*(W+1))
    L.card ≤ W → 5 ≤ U.card ∧ (5∈U ∨ 7≤U.card) ∧ (7∈U ∨ 6≤U.card) := by
  classical
  intro P L U count
  by_contra fail
  let E := n.primeFactors.filter (fun z => z≠2 ∧ z≠3 ∧ n.factorization z≠1)
  let w := fun p : ℕ => (p:ℚ)*(p+1)/(p^2+1)
  obtain ⟨G,base,edge,ordinary,g5,g7,g11,g13,g17,g19,other⟩ := Equipo2Four.sparse_potential
  have atleast {p : ℕ} (pr : p.Prime) (no2 : p≠2) (no3 : p≠3) : 5≤p := by
    have low := pr.two_le
    by_contra! lt
    exact (by decide : ¬Nat.Prime 4) ((show p=4 by omega) ▸ pr)
  have info (p : ℕ) (h : p∈P) : p.Prime ∧ 5≤p := by
    obtain ⟨mem,p2,one⟩ := mem_filter.mp h
    have pr := Nat.prime_of_mem_primeFactors mem
    refine ⟨pr,atleast pr p2 ?_⟩
    intro eq
    subst p
    rcases he with h|h
    · exact h (Nat.dvd_of_mem_primeFactors mem)
    · omega
  have pos (p : ℕ) (h : p∈P) : 0<w p := by
    have hp : 0<(p:ℚ) := by exact_mod_cast (info p h).1.pos
    dsimp [w]; positivity
  have nonneg (p : ℕ) (h : p∈P) : 0≤G p := (pos p h).le.trans (base p (info p h).1 (info p h).2)
  have graph := Equipo2Forest.forest_product P w G pos
    (fun p h => base p (info p h).1 (info p h).2)
    (by
      intro c hc r hr s hs dr ds
      obtain ⟨cn,c2,ce⟩ := mem_filter.mp hc
      obtain ⟨rn,_,re⟩ := mem_filter.mp hr
      obtain ⟨sn,_,se⟩ := mem_filter.mp hs
      exact PrimePrefixForest.unique_component hn cn c2 ce rn sn
        (by simpa [re,add_comm] using dr) (by simpa [se,add_comm] using ds))
    (fun c hc r hr dv => edge c r (info c hc).1 (info c hc).2 (info r hr).1 (info r hr).2 dv)
  let V := L.filter (fun z => ¬z≤10000*(W+1))
  have lp : L⊆P := filter_subset .. 
  have ul : U⊆L := filter_subset .. 
  have vl : V⊆L := filter_subset ..
  have up : U⊆P := ul.trans lp
  have hi (p : ℕ) (hp : p∈U) (p5 : p≠5) (p7 : p≠7)
      (p11 : p≠11) (p13 : p≠13) (p19 : p≠19) : G p≤107362/100000 := by
    by_cases mid : p=17
    · simpa only [mid] using g17
    · exact other p (info p (up hp)).1 (info p (up hp)).2 p5 p7 p11 p13 mid p19
  have bad : U.card≤4 ∨ ((U.card≤6 ∧ 5∉U) ∨ (U.card≤5 ∧ 7∉U)) := by
    by_cases f : 5∈U <;> by_cases g : 7∈U <;> simp [f,g] at fail ⊢ <;> omega
  have ban19 (f : 5∈U) (t : 19∈U) := (mem_filter.mp (ul t)).2 5 (up f) (by decide)
  have ban13 (f : 7∈U) (t : 13∈U) := (mem_filter.mp (ul t)).2 7 (up f) (by decide)
  have small : (∏ z∈U,G z) ≤ (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000) := by
    rcases bad with few|missing
    · exact PrimeFourLeaves.four_leaf_budget G U few
        (fun p hp => nonneg p (up hp)) g5 g7 g11 (by
          intro p hp p5 p7
          by_cases p11 : p=11
          · simpa only [p11] using g11
          by_cases p13 : p=13
          · rw [p13]; exact g13.trans (by norm_num)
          by_cases p19 : p=19
          · rw [p19]; exact g19.trans (by norm_num)
          exact (hi p hp p5 p7 p11 p13 p19).trans (by norm_num))
        hi (fun f t => (mem_filter.mp (ul t)).2 5 (up f) (by decide))
           (fun f t => (mem_filter.mp (ul t)).2 7 (up f) (by decide))
    · exact PrimeFourLeaves.missing_leaf_budget G U missing (fun p hp => nonneg p (up hp))
        g5 g7 g11 g13 g19 hi ban19 ban13
  have tail := Equipo2Leaves.leaf_tail G V W ((card_le_card vl).trans count)
    (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2)
    (fun p hp => nonneg p (lp (vl hp))) (fun p _ => ordinary p)
  have split : (∏ p∈U,G p)*(∏ p∈V,G p)=∏ p∈L,G p :=
    prod_filter_mul_prod_filter_not L _ G
  have total := graph.trans (split ▸ mul_le_mul small tail
    (prod_nonneg (fun p hp => nonneg p (lp (vl hp)))) (by norm_num))
  apply AllSimpleCompensation.impossible_relaxed (E:=E) (P:=P) hn rfl rfl ha he _ total
  apply (Equipo2FourSquare.prime_square_product (E∪P) ?_).trans (by norm_num)
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨mem,p2,p3,_⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors mem
    exact ⟨pr,atleast pr p2 p3⟩
  · exact info p hp
end PrimePrefixLeaves

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1
open Finset

/-- Bound the cofactor for a repeated primitive divisor satisfying the base-three Wieferich congruence. -/
def H1 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ), StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1 = m j*f j) → (∀ j, m j ≤ M) →
    (∀ i j, f i ∣ f (j+1)+1 → i=j) →
    (∀ N : ℕ, ∃ j ≥ N, 8 ≤ m j) →
    (∀ N : ℕ, ∃ j ≥ N, 3 ∣ m j) →
    ∃ k A T : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀ c∈P, ¬c∣z+1)
      let U := L.filter (fun z => z≤10000*(W+1))
      Erdos1052.IsUnitaryPerfect n → 3∈S → q∈S → q≠3 → S.card≤B →
      L.card ≤ W → (5≤U.card ∧ (5∈U ∨ 7≤U.card) ∧ (7∈U ∨ 6≤U.card)) → A < n.factorization 2 → (∀ j≤k, f j∈P) →
      ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ u r : ℕ, Odd u → n.factorization 3=d*u →
      r.Prime → max (10001*(W+1)) (max M q) < r → orderOf (3:ZMod r) = 2*n.factorization 3 →
      r∣1+3^n.factorization 3 →
      (u.divisors.erase 1).card + (3^d+1).primeFactors.card ≤ B+W+1 → 3≤S.card → r∈S → r^2∣3^(r-1)-1 → ∀ p∈u.primeFactors, p≤T

/-- Bound the cofactor when a repeated primitive divisor draws from another source off the prefix. -/
def H2 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ), StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1 = m j*f j) → (∀ j, m j ≤ M) →
    (∀ i j, f i ∣ f (j+1)+1 → i=j) →
    (∀ N : ℕ, ∃ j ≥ N, 8 ≤ m j) →
    (∀ N : ℕ, ∃ j ≥ N, 3 ∣ m j) →
    ∃ k A T : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀ c∈P, ¬c∣z+1)
      let U := L.filter (fun z => z≤10000*(W+1))
      Erdos1052.IsUnitaryPerfect n → 3∈S → q∈S → q≠3 → S.card≤B →
      L.card ≤ W → (5≤U.card ∧ (5∈U ∨ 7≤U.card) ∧ (7∈U ∨ 6≤U.card)) → A < n.factorization 2 → (∀ j≤k, f j∈P) →
      ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ u r : ℕ, Odd u → n.factorization 3=d*u →
      r.Prime → max (10001*(W+1)) (max M q) < r → orderOf (3:ZMod r) = 2*n.factorization 3 →
      r∣1+3^n.factorization 3 →
      (u.divisors.erase 1).card + (3^d+1).primeFactors.card ≤ B+W+1 → 3≤S.card → r∈S →
      (∃ s∈n.primeFactors, s≠3 ∧ (∀ j<k, s≠f (j+1)) ∧ r∣1+s^n.factorization s) → ∀ p∈u.primeFactors, p≤T

/-- Bound the cofactor for simple primitive roots outside the occupied portion of the chain. -/
def H3 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ), StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1 = m j*f j) → (∀ j, m j ≤ M) →
    (∀ i j, f i ∣ f (j+1)+1 → i=j) →
    (∀ N : ℕ, ∃ j ≥ N, 8 ≤ m j) →
    (∀ N : ℕ, ∃ j ≥ N, 3 ∣ m j) →
    ∃ k A T : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀ c∈P, ¬c∣z+1)
      let U := L.filter (fun z => z≤10000*(W+1))
      Erdos1052.IsUnitaryPerfect n → 3∈S → q∈S → q≠3 → S.card≤B →
      L.card ≤ W → (5≤U.card ∧ (5∈U ∨ 7≤U.card) ∧ (7∈U ∨ 6≤U.card)) → A < n.factorization 2 → (∀ j≤k, f j∈P) →
      ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ u r : ℕ, Odd u → n.factorization 3=d*u →
      r.Prime → max (10001*(W+1)) (max M q) < r → orderOf (3:ZMod r) = 2*n.factorization 3 →
      r∣1+3^n.factorization 3 →
      (u.divisors.erase 1).card + (3^d+1).primeFactors.card ≤ B+W+1 → r∈P →
      (∀ z∈P, ¬r∣z+1) → (∀ j<k, r≠f j) →
      (S.card≤2 → (d,q) ∈ ([(6, 5), (6, 19), (6, 37), (6, 73), (8, 7), (8, 97), (8, 193), (9, 19), (9, 37), (10, 5), (12, 7), (12, 41), (12, 6481), (14, 5), (15, 31), (15, 61), (16, 31), (16, 61), (16, 21523361), (17, 7), (20, 10630441), (20, 21260881), (20, 42521761), (22, 3067), (22, 570461), (23, 5), (23, 79), (23, 98519), (23, 74480363), (23, 23535794707), (25, 22996651), (26, 5), (26, 266442959), (26, 4795973261), (28, 7), (28, 3121), (28, 430697), (29, 5), (29, 2692999), (29, 5385997), (32, 926510094425921), (35, 374857981681)] : List (ℕ × ℕ))) →
      (S.card≤2 → ∀ t D : ℕ, 0<t → Odd D → d=t*D →
        (((3^d+1).primeFactors.erase 2).erase q).card + D.divisors.card + 2 ≤ L.card) →
      ∀ p∈u.primeFactors, p≤T

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1.H1 := by
  classical
  intro eins zwei drei q B W f m M inc prime edge bounded unique high often
  obtain ⟨k1,A1,T1,h1⟩ := eins q B W f m M inc prime edge bounded unique high often
  obtain ⟨k2,A2,T2,h2⟩ := zwei q B W f m M inc prime edge bounded unique high often
  obtain ⟨k3,A3,T3,h3⟩ := drei q B W f m M inc prime edge bounded unique high often
  obtain ⟨A0,hA0⟩ := TernaryBudget.sharp q
  let T : ℕ := T1+T2+T3+10001*(W+1)+M+q+3^39+5
  obtain ⟨kc,hc⟩ := PrimePrefixPrimitive.large_cofactor f m inc edge often (T+T^(B+W+1))
  let k := k1+k2+k3+kc
  refine ⟨k,A0+A1+A2+A3+15,?_⟩
  intro n S P hn three qS qne given sc wc big
  by_contra! pref
  have first (i : ℕ) (hi : i≤k) := pref i hi
  have lift (i : ℕ) (hi : i≤k) : f i ∈ n.primeFactors ∧ n.factorization (f i)=1 := by
    obtain ⟨p,_,e⟩ := mem_filter.mp (first i hi)
    exact ⟨p,e⟩
  obtain ⟨d,hd,res⟩ := given
  have bounds : 2≤d ∧ d≤39 := by
    simp only [mem_insert,mem_singleton] at hd
    omega
  obtain ⟨u,r,odd,ut,e,pr,order,rt,r2,hit⟩ := hc n hn
    (fun i hi => lift i (by dsimp [k]; omega)) d bounds.1 bounds.2 res
  have ord : orderOf ((3:ZMod r)^d)=2*u  := by
    have dvd : d∣orderOf (3:ZMod r) := by rw [order,e]; exact ⟨2*u,by ring⟩
    rw [orderOf_pow_of_dvd (by omega : d≠0) dvd,order,e,show 2*(d*u)=2*u*d by ring,Nat.mul_div_cancel _ (by omega)]
  have val : 15≤n.factorization 3 := by
    have t : 15≤u := by dsimp [T] at ut; omega
    have := Nat.le_mul_of_pos_left u (by omega : 0<d)
    omega
  have five := PrimePrefixLeaves.five_small_leaves hn (by omega) (Or.inr val) wc
  have rb : max (10001*(W+1)) (max M q)<r := by dsimp [T] at rt; omega
  have count := PrimePrefixForest.three_factor_bound hn three sc wc
  have base : 3≤(3:ℕ)^d := by simpa using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤d by omega)
  have costs := ThreeSourcePrimitive.divisor_growth base odd
  rw [←pow_mul,←e,Nat.add_comm (3^n.factorization 3) 1] at costs
  have budget := costs.trans count
  obtain ⟨p,pm,pt⟩ := PrimePrefixRough.rough odd.pos.ne' (show 1≤T by dsimp [T];omega)
    (show (u.divisors.erase 1).card≤B+W+1 by omega) (show T^(B+W+1)<u by omega)
  have dv : 1+3^n.factorization 3 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_prod_of_mem _ (mem_filter.mp three).1
  have rn := (pr.dvd_mul.mp (hit.trans dv)).resolve_left
    (fun h => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
  have rmem := Nat.mem_primeFactors.mpr ⟨pr,rn,hn.2.ne'⟩
  by_cases simpR : n.factorization r=1
  · have rp : r∈P := mem_filter.mpr ⟨rmem,r2,simpR⟩
    have pref3 (i : ℕ) (hi : i≤k3) := first i (by dsimp [k]; omega)
    have sharp (sz : S.card≤2) (t D : ℕ) (ht : 0<t) (hD : Odd D) (hd : d=t*D) :=
      TernaryBudget.capacity ht hD hd odd e (q:=q) (by
        have le := Nat.pow_le_pow_right (by decide : 0<3) bounds.2
        dsimp [T] at ut
        omega) (hA0 n hn three qS qne sz (by omega))
    have cap := h3 n hn three qS qne sc wc five (by omega) pref3 d hd u r odd e pr rb order hit budget rp
      (PrimePrefixForest.three_not_child hn three rp hit)
      (PrimePrefixForest.three_not_chain hn edge three rp hit pref3) (fun sz => Equipo2FiberRefinement.sharp hn three qS qne sz hd res) sharp p pm
    dsimp [T] at pt
    omega
  have rs : r∈S := mem_filter.mpr ⟨rmem,r2,simpR⟩
  have size : 3≤S.card := by
    have sub : ({3,q,r}:Finset ℕ) ⊆ S := by
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro three (And.intro qS rs)
    have num := card_le_card sub
    have qr : q≠r := by omega
    have tr : 3≠r := by omega
    simpa [Ne.symm qne,qr,tr] using num
  by_cases sq : r^2 ∣ 1+3^n.factorization 3
  · have cong := PrimePrefixSupplier.carrier_square pr (by omega) bounds.2 e ord sq
    have cap := h1 n hn three qS qne sc wc five (by omega) (fun i hi => first i (by dsimp [k]; omega))
      d hd u r odd e pr rb order hit budget size rs cong p pm
    dsimp [T] at pt
    omega
  · have nz : n.factorization r ≠ 0 := Finsupp.mem_support_iff.mp rmem
    have pow := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization r by omega)
    obtain ⟨s,sm,s3,source,off⟩ := PrimePrefixSupplier.other_supplier_outside_prefix hn pr pow
      (mem_filter.mp three).1 sq (by omega : M<r) (fun i _ => bounded i) edge
      (fun i (hi : i≤k2) => ⟨prime i,(lift i (by dsimp [k];omega)).2⟩)
    have cap := h2 n hn three qS qne sc wc five (by omega) (fun i hi => first i (by dsimp [k];omega))
      d hd u r odd e pr rb order hit budget size rs ⟨s,sm,s3,off,source⟩ p pm
    dsimp [T] at pt
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1
