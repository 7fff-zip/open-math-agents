import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.GCD.BigOperators

/-!
For the fork in the registered parent, follow the two given suppliers and
then the strictly increasing supplier chain to a terminal divisor of the
base factor. A terminal prime at most the fixed product U gives the explicit
bound sqrt((U+7)/48) for the smaller fork input. Every surviving terminal
divides 1+2^a and is at least 48 times the square of that input minus seven.

The remaining odd core C = c/gcd(c,u) factors exactly over all successors.
If the fork alone absorbs C then every other successor has squarefree odd
part supported in S. Otherwise a second successor consumes a prime factor
of C/gcd(c,1+q), so that C is at least three times the first charge.

The unique-supplier lemma and binary/fixed factorization are from
@heavydawson (#50812). The rooted-prime viewpoint goes back to the fixed
core work of @ubuwaits (#5438). Desk notes #277922 and #318683 record the
first two links. The gcd product was previously shared in note #340854.
Related squarefree successor products occur in #49621 and @Mapika's #45012.
-/

/- How a fixed odd part is distributed among successor factors in the
Euler balance for Erdős 1052. The abstract identity applies whenever the
remaining right-hand factor is supported outside c. -/

open Finset
namespace UnitaryForkBudget

theorem valuation_partition {ι : Type*} {S : Finset ι} {f : ι → ℕ} {c u w t : ℕ}
    (hc : c≠0) (hu : u≠0) (hw : w≠0) (hf : ∀ i ∈ S, f i≠0)
    (balance : u * (∏ i ∈ S, f i) = c*w) (outside : ¬t ∣ w) :
    u.factorization t + (∑ i ∈ S, (f i).factorization t) = c.factorization t := by
  have h := congrArg (fun x : ℕ => x.factorization t) balance
  simpa only [Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr hf),Nat.factorization_mul hc hw,
    Finsupp.add_apply,Nat.factorization_prod_apply hf,Nat.factorization_eq_zero_of_not_dvd outside,add_zero] using h

private theorem gcd_value {c x : ℕ} (hc : c≠0) (hx : x≠0) (t : ℕ) :
    (c.gcd x).factorization t = min (c.factorization t) (x.factorization t) := by
  rw [Nat.factorization_gcd hc hx]
  rfl

theorem gcd_partition {ι : Type*} {S : Finset ι} {f : ι → ℕ} {c u w : ℕ}
    (hc : c≠0) (hu : u≠0) (hw : w≠0) (hf : ∀ i ∈ S, f i≠0)
    (balance : u * (∏ i ∈ S, f i) = c*w) (outside : ∀ t, t.Prime → t ∣ c → ¬t ∣ w) :
    c.gcd u * (∏ i ∈ S, c.gcd (f i)) = c := by
  have ng (x : ℕ) : c.gcd x≠0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)).ne'
  have gp : (∏ i ∈ S, c.gcd (f i))≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => ng (f i)
  apply Nat.factorization_inj (mul_ne_zero (ng u) gp) hc
  ext t
  rw [Nat.factorization_mul (ng u) gp,Finsupp.add_apply,Nat.factorization_prod_apply (fun i _ => ng (f i)),gcd_value hc hu]
  by_cases hit : t.Prime ∧ t ∣ c
  · have total := valuation_partition hc hu hw hf balance (outside t hit.1 hit.2)
    have ub : u.factorization t ≤ c.factorization t := by omega
    rw [min_eq_right ub]
    convert total using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [gcd_value hc (hf i hi)]
    have small : (f i).factorization t ≤ ∑ j ∈ S, (f j).factorization t :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((f j).factorization t)) hi
    exact min_eq_right (by omega)
  · have zero : c.factorization t=0 := by
      by_cases pr : t.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun d => hit ⟨pr,d⟩)
      · exact Nat.factorization_eq_zero_of_not_prime c pr
    rw [zero,Nat.zero_min,zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    rw [gcd_value hc (hf i hi),zero,Nat.zero_min]

end UnitaryForkBudget


open Finset
namespace UnitaryForkBudget

/-- Exact remaining c-part of all ordinary successors in the desk's Euler
balance. Every member at once contributes to this fixed product. -/
theorem ordinary_successor_budget {c a u : ℕ} {S : Finset ℕ} (hc : c≠0) (odd : Odd c)
    (hu : u≠0) (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p)) :
    c / c.gcd u = ∏ p∈S, c.gcd (1+p) := by
  let w := 2^(a+1)*(∏ p∈S, p)
  have tail : (∏ p∈S, p)≠0 := Finset.prod_ne_zero_iff.mpr fun p hp => (primes p hp).1.ne_zero
  have nonzero : w≠0 := mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ)≠0)) tail
  have eq : u*(∏ p∈S, (1+p)) = c*w := by rw [balance]; dsimp [w]; rw [pow_succ]; ring
  have outside : ∀ t, t.Prime → t ∣ c → ¬t ∣ w := by
    intro t ht tc d
    rcases ht.dvd_mul.mp d with dyadic | ordinary
    · have same := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow dyadic)
      exact odd.not_two_dvd_nat (same ▸ tc)
    · obtain ⟨p,hp,div⟩ := (ht.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp ordinary
      have same := (Nat.prime_dvd_prime_iff_eq ht (primes p hp).1).mp div
      exact (primes p hp).2 (dvd_mul_of_dvd_right (same ▸ tc) _)
  have positive_shift (p : ℕ) (_ : p∈S) : 1+p≠0 := by omega
  have split := gcd_partition (S:=S) (f:=fun p : ℕ => 1+p) (c:=c) (u:=u) (w:=w)
    hc hu nonzero positive_shift (by simpa only using eq) outside
  calc
    c / c.gcd u = (c.gcd u * (∏ p∈S, c.gcd (1+p))) / c.gcd u :=
      congrArg (fun x => x / c.gcd u) split.symm
    _ = _ := Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc))

end UnitaryForkBudget

namespace UnitaryForkAnchor

/-- An odd divisor x of the successor of an odd integer y occurs with
multiplier at least two. -/
theorem double_le {x y : ℕ} (hx : Odd x) (hy : Odd y) (h : x ∣ 1+y) :
    2*x ≤ 1+y := by
  obtain ⟨d, hd⟩ := h
  have htwo : 2 ≤ d := by
    by_contra! hsmall
    have either : d = 0 ∨ d = 1 := by omega
    rcases either with rfl | rfl
    · simp at hd
    · rw [Nat.mul_one] at hd
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      omega
  have le := Nat.mul_le_mul_left x htwo
  omega

/-- A supplier path from any member ends at a divisor of u. Each of its
edges records its two endpoints, the nonterminal condition, and growth. -/
theorem terminal {S : Finset ℕ} {u cap : ℕ}
    (bounded : ∀ s ∈ S, s ≤ cap) (lower : ∀ s ∈ S, 3 ≤ s)
    (odd : ∀ s ∈ S, Odd s)
    (supply : ∀ s ∈ S, ¬s ∣ u → ∃ t ∈ S, s ∣ 1+t)
    {s : ℕ} (hs : s ∈ S) :
    ∃ y ∈ S, y ∣ u ∧ s ≤ y ∧
      Relation.ReflTransGen (fun x t : ℕ =>
        x ∈ S ∧ t ∈ S ∧ ¬x ∣ u ∧ x ∣ 1+t ∧ 2*x ≤ 1+t) s y := by
  let reach (x : ℕ) := ∃ y ∈ S, y ∣ u ∧ x ≤ y ∧
    Relation.ReflTransGen (fun v t : ℕ =>
      v ∈ S ∧ t ∈ S ∧ ¬v ∣ u ∧ v ∣ 1+t ∧ 2*v ≤ 1+t) x y
  have solve : ∀ k, ∀ x ∈ S, cap-x=k → reach x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx hk
      by_cases hxu : x ∣ u
      · exact ⟨x, hx, hxu, le_rfl, .refl⟩
      obtain ⟨t, ht, div⟩ := supply x hx hxu
      have step := double_le (odd x hx) (odd t ht) div
      have lt : x < t := by have := lower x hx; omega
      have down : cap-t < k := by have := bounded t ht; omega
      obtain ⟨y,hy,root,order,path⟩ := ih (cap-t) down t ht rfl
      exact ⟨y,hy,root,lt.le.trans order,
        Relation.ReflTransGen.head ⟨hx,ht,hxu,div,step⟩ path⟩
  exact solve _ s hs rfl

end UnitaryForkAnchor

open Finset
namespace UnitaryForkBudget

theorem concentrated_or_another {c C q : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (odd : Odd c) (hq : q ∈ S)
    (budget : C = ∏ s∈S, c.gcd (1+s)) :
    (c.gcd (1+q) = C ∧ ∀ s∈S, s≠q → c.Coprime (1+s)) ∨
    (∃ s∈S, s≠q ∧ ∃ t, t.Prime ∧ t∣c ∧ t∣1+s ∧
      t∣C / c.gcd (1+q) ∧ 3 * c.gcd (1+q) ≤ C) := by
  let d := c.gcd (1+q)
  let R := ∏ s∈S.erase q, c.gcd (1+s)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hc
  have total : d * R = C := (Finset.mul_prod_erase S (fun s => c.gcd (1+s)) hq).trans budget.symm
  have quotient : C / d = R := by rw [←total, Nat.mul_div_cancel_left _ hd]
  by_cases allcop : ∀ s∈S, s≠q → c.Coprime (1+s)
  · left
    refine ⟨?_, allcop⟩
    have empty : R = 1 := Finset.prod_eq_one fun s hs =>
      allcop s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs)
    simpa only [empty, mul_one] using total
  · right
    push Not at allcop
    obtain ⟨s,hs,ne,hn⟩ := allcop
    obtain ⟨t,ht,div⟩ := Nat.exists_prime_and_dvd hn
    have tc := div.trans (Nat.gcd_dvd_left c (1+s))
    have ts := div.trans (Nat.gcd_dvd_right c (1+s))
    have tr : t∣R := div.trans (Finset.dvd_prod_of_mem (fun s => c.gcd (1+s))
      (Finset.mem_erase.mpr ⟨ne,hs⟩))
    have nt : t≠2 := fun eq => odd.not_two_dvd_nat (eq ▸ tc)
    have t3 : 3≤t := by have := ht.two_le; omega
    have positive : 0<R := Finset.prod_pos fun s _ => Nat.gcd_pos_of_pos_left _ hc
    have at_least : 3≤R := t3.trans (Nat.le_of_dvd positive tr)
    exact ⟨s,hs,ne,t,ht,tc,ts,quotient ▸ tr,by simpa [←total, Nat.mul_comm] using Nat.mul_le_mul_left d at_least⟩

theorem scale_fork {c q p r : ℕ} (odd : Odd c) (pc : p.Coprime c) (rc : r.Coprime c)
    (pr : 4*p*r ∣ 1+q) : 4*p*r*c.gcd (1+q) ∣ 1+q := by
  have four : Nat.Coprime 4 c := (Nat.coprime_two_left.mpr odd).pow_left 2
  have all : Nat.Coprime (4*p*r) c := (four.mul_left pc).mul_left rc
  exact (all.coprime_dvd_right (Nat.gcd_dvd_left _ _)).mul_dvd_of_dvd_of_dvd
    pr (Nat.gcd_dvd_right _ _)

/-- A successor spending none of c has a squarefree odd part supported
entirely on the simple primes in S. -/
theorem odd_part_supported {c a u s : ℕ} {S : Finset ℕ} (hs : s∈S)
    (primes : ∀ p∈S, p.Prime) (cop : c.Coprime (1+s))
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p)) :
    ordCompl[2] (1+s) ∣ (∏ p∈S, p) ∧ Squarefree (ordCompl[2] (1+s)) := by
  let v := ordCompl[2] (1+s)
  have divisor : v ∣ 1+s := Nat.ordCompl_dvd _ 2
  have two : v.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two (by omega : 1+s≠0)).symm
  have vc : v.Coprime c := cop.symm.coprime_dvd_left divisor
  have base : v.Coprime (2*(2^a*c)) := two.mul_right ((two.pow_right a).mul_right vc)
  have all : v∣u*(∏ p∈S, (1+p)) :=
    ((divisor.trans (Finset.dvd_prod_of_mem (fun p => 1+p) hs))).trans (dvd_mul_left _ _)
  rw [balance] at all
  have supported := base.dvd_of_dvd_mul_left all
  have sq : Squarefree (∏ p∈S, p) := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun x hx y hy ne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes x hx) (primes y hy)).mpr ne))
    (fun x hx => (primes x hx).squarefree)
  exact ⟨supported,sq.squarefree_of_dvd supported⟩

end UnitaryForkBudget

namespace UnitaryForkAnchor

/-- A fourfold fork followed by two increasing successor edges forces
a quadratic lower bound for its terminal prime. -/
theorem square_bound {p r d q y : ℕ} (hd : 3 ≤ d)
    (factor : 4*p*r*d ∣ 1+q) (height : 4*q ≤ y+3) :
    48*(min p r)^2 ≤ y+7 := by
  have first : 4*p*r*d ≤ 1+q := Nat.le_of_dvd (by omega) factor
  calc
    48*(min p r)^2 = (16*(min p r*min p r))*3 := by ring
    _ ≤ (16*(p*r))*d := Nat.mul_le_mul
      (Nat.mul_le_mul_left 16 (Nat.mul_le_mul (min_le_left p r) (min_le_right p r))) hd
    _ = 4*(4*p*r*d) := by ring
    _ ≤ 4*(1+q) := Nat.mul_le_mul_left 4 first
    _ ≤ y+7 := by omega

theorem fixed_endpoint_bound {m y U : ℕ} (growth : 48*m^2 ≤ y+7) (fixed : y ≤ U) :
    m ≤ Nat.sqrt ((U+7)/48) := Nat.le_sqrt'.mpr (by omega)

end UnitaryForkAnchor

open Finset
namespace UnitaryForkSupport

/-- The gcd with a squarefree prime product selects exactly those primes
that divide x. -/
theorem gcd_prime_product {x : ℕ} {S : Finset ℕ} (hx : 0<x)
    (pr : ∀ v∈S, v.Prime) :
    x.gcd (∏ v∈S, v) = ∏ v∈S.filter (fun v => v∣x), v := by
  let M := ∏ v∈S, v
  have hm : M≠0 := Finset.prod_ne_zero_iff.mpr fun v hv => (pr v hv).ne_zero
  have sq : Squarefree M := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun v hv w hw ne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr v hv) (pr w hw)).mpr ne))
    (fun v hv => (pr v hv).squarefree)
  have members : (x.gcd M).primeFactors = S.filter (fun v => v∣x) := by
    rw [Nat.primeFactors_gcd hx.ne' hm, show M.primeFactors=S from Nat.primeFactors_prod pr]
    ext v
    simp only [Finset.mem_inter,Finset.mem_filter,Nat.mem_primeFactors_of_ne_zero hx.ne']
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨pr v h.1,h.2⟩,h.1⟩⟩
  calc
    x.gcd M = ∏ v∈(x.gcd M).primeFactors, v :=
      (Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (Nat.gcd_dvd_right x M))).symm
    _ = _ := by rw [members]

/-- For any divisor x of K times the squarefree simple-prime product,
its entire non-K part is exactly the product of its child primes. -/
theorem factor_by_children {K x : ℕ} {S : Finset ℕ} (hx : 0<x)
    (pr : ∀ v∈S, v.Prime) (away : ∀ v∈S, ¬v∣K)
    (div : x∣K*(∏ v∈S, v)) :
    x = K.gcd x * (∏ v∈S.filter (fun v => v∣x), v) := by
  have cop : K.Coprime (∏ v∈S, v) := Nat.Coprime.prod_right fun v hv =>
    ((pr v hv).coprime_iff_not_dvd.mpr (away v hv)).symm
  exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime cop).mpr div |>.symm.trans
    (by rw [Nat.gcd_comm x K,gcd_prime_product hx pr])

/-- The row version includes the base factor u as well as every
successor. It identifies exactly which simple primes supply each factor. -/
theorem row_children {K u : ℕ} {S : Finset ℕ} (hu : 0<u)
    (pr : ∀ v∈S, v.Prime) (away : ∀ v∈S, ¬v∣K)
    (balance : u*(∏ s∈S, (1+s))=K*(∏ v∈S, v)) :
    u = K.gcd u * (∏ v∈S.filter (fun v => v∣u), v) ∧
    ∀ s∈S, 1+s = K.gcd (1+s) * (∏ v∈S.filter (fun v => v∣1+s), v) := by
  constructor
  · apply factor_by_children hu pr away
    rw [←balance]
    exact dvd_mul_right _ _
  · intro s hs
    apply factor_by_children (Nat.add_pos_left (by decide : 0<1) _) pr away
    rw [←balance]
    exact (Finset.dvd_prod_of_mem (fun v => 1+v) hs).trans (dvd_mul_left _ _)

/-- If every odd prime of a successor is supplied by S, its odd part is
the exact product of the simple primes incident to that successor. -/
theorem odd_children {x : ℕ} {S : Finset ℕ} (hx : 0<x)
    (pr : ∀ v∈S, v.Prime) (away : ∀ v∈S, v≠2)
    (div : ordCompl[2] x ∣ ∏ v∈S, v) :
    ordCompl[2] x = ∏ v∈S.filter (fun v => v∣x), v := by
  have part : 0<ordCompl[2] x := Nat.ordCompl_pos 2 hx.ne'
  have matchFilter : S.filter (fun v => v∣ordCompl[2] x) = S.filter (fun v => v∣x) := by
    apply Finset.filter_congr
    intro v hv
    refine ⟨fun vd => vd.trans (Nat.ordCompl_dvd x 2),?_⟩
    intro vd
    rw [← Nat.ordProj_mul_ordCompl_eq_self x 2] at vd
    apply ((pr v hv).dvd_mul.mp vd).resolve_left
    intro dyadic
    exact away v hv ((Nat.prime_dvd_prime_iff_eq (pr v hv) Nat.prime_two).mp
      ((pr v hv).dvd_of_dvd_pow dyadic))
  have exactProduct := gcd_prime_product part pr
  rw [Nat.gcd_eq_left div, matchFilter] at exactProduct
  exact exactProduct

end UnitaryForkSupport

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1

/-- Only the fork successor uses the residual odd core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 9 ≤ c →
    ∃ B₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t : ℕ, t.Prime ∧ t ∣ c ∧ p * r * t ∣ 1 + q ∧ 4 * p * r * t ∣ 1 + q) →
        q % 4 = 3 → ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        (∃ w ∈ S, w ≠ q ∧ q ∣ 1 + w ∧ (∀ s ∈ S, q ∣ 1 + s → s = w) ∧ ¬ w ∣ u ∧
          ∃ z ∈ S, z ≠ w ∧ w ∣ 1 + z ∧ (∀ s ∈ S, w ∣ 1 + s → s = z)) →
        let C := c / c.gcd u
        let U := ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
        (∃ y ∈ S, U < y ∧ y ∣ 1 + 2 ^ a ∧ 4*q ≤ y+3 ∧ 48*(min p r)^2 ≤ y+7 ∧
          Relation.ReflTransGen (fun x v : ℕ =>
            x ∈ S ∧ v ∈ S ∧ ¬x ∣ u ∧ x ∣ 1+v ∧ 2*x ≤ 1+v) q y) →
        c.gcd (1+q) = C → 4*p*r*C ∣ 1+q →
        (∀ s ∈ S, s ≠ q → c.Coprime (1+s) ∧
          ordCompl[2] (1+s) = (∏ v ∈ S.filter (fun v => v∣1+s), v) ∧
          Squarefree (ordCompl[2] (1+s))) →
        min p r ≤ B₁

/-- Some second successor uses a remaining core prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 9 ≤ c →
    ∃ B₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t : ℕ, t.Prime ∧ t ∣ c ∧ p * r * t ∣ 1 + q ∧ 4 * p * r * t ∣ 1 + q) →
        q % 4 = 3 → ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        (∃ w ∈ S, w ≠ q ∧ q ∣ 1 + w ∧ (∀ s ∈ S, q ∣ 1 + s → s = w) ∧ ¬ w ∣ u ∧
          ∃ z ∈ S, z ≠ w ∧ w ∣ 1 + z ∧ (∀ s ∈ S, w ∣ 1 + s → s = z)) →
        let C := c / c.gcd u
        let U := ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
        (∃ y ∈ S, U < y ∧ y ∣ 1 + 2 ^ a ∧ 4*q ≤ y+3 ∧ 48*(min p r)^2 ≤ y+7 ∧
          Relation.ReflTransGen (fun x v : ℕ =>
            x ∈ S ∧ v ∈ S ∧ ¬x ∣ u ∧ x ∣ 1+v ∧ 2*x ≤ 1+v) q y) →
        4*p*r*c.gcd (1+q) ∣ 1+q →
        1+q = (2*b).gcd (1+q) * (∏ v∈S.filter (fun v => v∣1+q), v) →
        (∃ s ∈ S, s ≠ q ∧ ∃ t, t.Prime ∧ t ∣ c ∧ t ∣ 1+s ∧
          t ∣ C / c.gcd (1+q) ∧ 3*c.gcd (1+q) ≤ C) →
        9 ≤ C → min p r ≤ B₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1.H2 := by
  intro single multiple c hc powerful nine
  obtain ⟨B₁,case₁⟩ := single c hc powerful nine
  obtain ⟨B₂,case₂⟩ := multiple c hc powerful nine
  let U := ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
  refine ⟨max (Nat.sqrt ((U+7)/48)) (max B₁ B₂), ?_⟩
  intro a S b u ha card range primes balance q hq qbin p r pp rp hp hr ne fork
    qmod qnu pnu rnu other chain
  have posc : 0<c := by omega
  have posU : 0<U := Finset.prod_pos fun l _ => by
    exact Nat.add_pos_left (by decide : 0<1) _
  have split : u = (1+2^a)*U := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1.u_split (by omega) hc
  have posu : 0<u := by
    rw [split]
    exact Nat.mul_pos (Nat.add_pos_left (by decide : 0<1) _) posU
  have small : ∀ v∈S, 3≤v := fun v hv => (Finset.mem_Icc.mp (range hv)).1
  have bounded : ∀ v∈S, v≤u := fun v hv => (Finset.mem_Icc.mp (range hv)).2
  have odd : ∀ v∈S, Odd v := fun v hv =>
    (primes v hv).1.odd_of_ne_two (by have := small v hv; omega)
  have nontwo : ∀ v∈S, v≠2 := fun v hv => by have := small v hv; omega
  have supply : ∀ x∈S, ¬x∣u → ∃ v∈S, x∣1+v := by
    intro x hx ndiv
    obtain ⟨v,hv,_,div,_⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1.unique_parent_of_not_dvd_u
      (by omega) primes balance hx ndiv
    exact ⟨v,hv,div⟩
  obtain ⟨w,hw,_,qw,_,wnu,z,hz,_,wz,_⟩ := id chain
  obtain ⟨y,hy,yu,zy,ztail⟩ := UnitaryForkAnchor.terminal bounded small odd supply hz
  have dw := UnitaryForkAnchor.double_le (odd q hq) (odd w hw) qw
  have dz := UnitaryForkAnchor.double_le (odd w hw) (odd z hz) wz
  have height : 4*q ≤ y+3 := by omega
  have path : Relation.ReflTransGen (fun x v : ℕ =>
      x∈S ∧ v∈S ∧ ¬x∣u ∧ x∣1+v ∧ 2*x≤1+v) q y :=
    Relation.ReflTransGen.head ⟨hq,hw,qnu,qw,dw⟩
      (Relation.ReflTransGen.head ⟨hw,hz,wnu,wz,dz⟩ ztail)
  obtain ⟨t,pt,tc,prt,four⟩ := fork
  have corecop (v : ℕ) (hv : v∈S) : v.Coprime c :=
    (primes v hv).1.coprime_iff_not_dvd.mpr fun vc => (primes v hv).2 (dvd_mul_of_dvd_right vc _)
  have scaled := UnitaryForkBudget.scale_fork hc (corecop p hp) (corecop r hr)
    ((dvd_mul_right (4*p*r) t).trans four)
  have tq : t ∣ 1+q := (dvd_mul_left t (p*r)).trans prt
  have td := Nat.dvd_gcd tc tq
  have tn : t≠2 := fun eq => hc.not_two_dvd_nat (eq ▸ tc)
  have d3 : 3 ≤ c.gcd (1+q) := by
    have := pt.two_le
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (1+q) posc) td
    omega
  have growth := UnitaryForkAnchor.square_bound d3 scaled height
  by_cases fixed : y ≤ U
  · exact (UnitaryForkAnchor.fixed_endpoint_bound growth fixed).trans (le_max_left _ _)
  have big : U<y := by omega
  have ybin : y∣1+2^a := by
    rw [split] at yu
    exact ((primes y hy).1.dvd_mul.mp yu).resolve_right (fun h => fixed (Nat.le_of_dvd posU h))
  let C := c / c.gcd u
  have eq : C = ∏ s∈S, c.gcd (1+s) :=
    UnitaryForkBudget.ordinary_successor_budget posc.ne' hc posu.ne' primes balance
  have forkWitness : ∃ v : ℕ, v.Prime ∧ v∣c ∧ p*r*v∣1+q ∧ 4*p*r*v∣1+q :=
    ⟨t,pt,tc,prt,four⟩
  have endpoint : ∃ v∈S, U<v ∧ v∣1+2^a ∧ 4*q≤v+3 ∧ 48*(min p r)^2≤v+7 ∧
      Relation.ReflTransGen (fun x v : ℕ => x∈S ∧ v∈S ∧ ¬x∣u ∧ x∣1+v ∧ 2*x≤1+v) q v :=
    ⟨y,hy,big,ybin,height,growth,path⟩
  rcases UnitaryForkBudget.concentrated_or_another posc hc hq eq with ⟨one,others⟩ | several
  · have sc : 4*p*r*C ∣ 1+q := one ▸ scaled
    have support : ∀ s∈S, s≠q → c.Coprime (1+s) ∧
        ordCompl[2] (1+s) = (∏ v∈S.filter (fun v => v∣1+s), v) ∧
        Squarefree (ordCompl[2] (1+s)) := by
      intro s hs hne
      have cop := others s hs hne
      obtain ⟨supported,sq⟩ := UnitaryForkBudget.odd_part_supported hs
        (fun v hv => (primes v hv).1) cop balance
      exact ⟨cop,UnitaryForkSupport.odd_children (Nat.add_pos_left (by decide : 0<1) s)
        (fun v hv => (primes v hv).1) nontwo supported,sq⟩
    exact (case₁ a S ha card range primes balance q hq qbin p r pp rp hp hr ne
      forkWitness qmod qnu pnu rnu other chain endpoint one sc support).trans
      ((le_max_left B₁ B₂).trans (le_max_right _ _))
  · obtain ⟨s,hs,neq,j,jp,jc,js,jdiv,large⟩ := several
    have away : ∀ v∈S, ¬v∣2*b := by
      intro v hv d
      rcases (primes v hv).1.dvd_mul.mp d with two | base
      · exact nontwo v hv ((Nat.prime_dvd_prime_iff_eq (primes v hv).1 Nat.prime_two).mp two)
      · exact (primes v hv).2 base
    have label := (UnitaryForkSupport.row_children posu (fun v hv => (primes v hv).1)
      away balance).2 q hq
    exact (case₂ a S ha card range primes balance q hq qbin p r pp rp hp hr ne
      forkWitness qmod qnu pnu rnu other chain endpoint scaled label
      ⟨s,hs,neq,j,jp,jc,js,jdiv,large⟩ ((Nat.mul_le_mul_left 3 d3).trans large)).trans
      ((le_max_right B₁ B₂).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1
