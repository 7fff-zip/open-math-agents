import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.NumberTheory.Fermat
import Mathlib.Algebra.Ring.GeomSum

/-! For a unitary-perfect integer with binary exponent 2b, b odd, every
neutral group for a nontrivial squarefree divisor of b must use the simple
prime 7. The same holds for nonsquarefree divisors with an even number of
distinct primes. If c is the odd powerful core and U the odd part of its
unitary divisor sum, the number of these indices is at most Ω(c/gcd(c,5U))
plus one if 7 divides neither c nor U. The squarefree corollary has left
side 2^ω(b)−1. The solution 87360 attains the extra unit with b=3, c=1.

For every remaining divisor d, write u=d/radical(d). A neutral group
without 7 must consume the simple prime 2^(2u+1)-1. Each such prime can
be consumed by at most one group. If each prime p with p^2 dividing b is
1 modulo 3, all these later Mersenne candidates are composite and the
same bound applies to the entire divisor count of b minus one.

At every later neutral group omitting 7 the second prime 2^(2u+3)-1
occurs also, forcing u=2 modulo 3. At most half the divisors of b/rad(b)
have this residue. With K equal to the initial core budget plus the credit
for 7, this gives 2(tau(b)-1) at most 2K+tau(b/rad(b)), hence tau(b)
at most 2K+1 for every odd b.

The descending prime allocation and signed cyclotomic estimates are due to
@ubuwaits (Erdős1052-large-prime-branches.txt, sections 9–13, and the Lean
normalization in OddExponent.lean at 3956165ebdbbe5920bf147a1d571025cce305579).
Those higher-scale estimates concern a multiple of 16. Here the scale is
two. The initial factor 5 is unavailable to every further group, and refining
the Graham path estimate at the roots 3,31,127 puts the gain strictly below
8/5 when 7 is absent also. Graham classified the known equality example
(Fibonacci Quarterly 27, 1989, 317–322). The parent normalization and
routing statements are adapted from the project's merged reductions. -/

namespace Core1594323Support

namespace NinthRouting

theorem split_support (R : Finset ℕ) {A B D : ℕ} (hR : (∀ q ∈ R, q.Prime ∧ q ≠ 2))
    (hbal : A * B * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) : (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    A*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ B*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * (∏ q ∈ R, q : ℕ) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) (hpa : p ∣ a) :
        (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    a*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ b*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ (R.erase p), q : ℕ) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ))
            = (p*w) * b * ((ordCompl[2] (1+p)) * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = (p*w) * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by rw [Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (1+q)) hp]
          _ = D * (∏ q ∈ R, q : ℕ) := hb
          _ = p * (D * (∏ q ∈ (R.erase p), q : ℕ)) := by
            rw [show (∏ q ∈ R, q : ℕ) = p * (∏ q ∈ (R.erase p), q : ℕ) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = d * (p * (∏ q ∈ T, q : ℕ))
        calc p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = p * (w * (ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = p * (d * (∏ q ∈ T, q : ℕ)) := by rw [ht]
          _ = d * (p * (∏ q ∈ T, q : ℕ)) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩

theorem gain_one_le (q : ℕ) : 1 ≤ (1+1/(q:ℚ)) :=
  le_add_of_nonneg_right (by positivity)

private theorem cross {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) :
    (∏ q ∈ S, (1+1/(q:ℚ))) * ((∏ q ∈ S, q : ℕ) : ℚ) = ((∏ q ∈ S, (1+q) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring

theorem group_ratio {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) {A d : ℕ}
    (hb : A * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) = d * (∏ q ∈ S, q : ℕ)) :
    (A : ℚ) * (∏ q ∈ S, (1+1/(q:ℚ))) = (2:ℚ)^(∑ q ∈ S, (1+q).factorization 2) * d := by
  have h : (A : ℚ) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ) = (d:ℚ) * ((∏ q ∈ S, q : ℕ) : ℚ) := by exact_mod_cast hb
  have hz : (∏ q ∈ S, q : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
  have hzn : ((∏ q ∈ S, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hz
  have shift : (∏ q ∈ S, (1+q)) = 2^(∑ q ∈ S, (1+q).factorization 2) * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm)
  apply mul_right_cancel₀ hzn
  rw [mul_assoc, cross hp, shift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (A : ℚ) * (2 ^ (∑ q ∈ S, (1+q).factorization 2) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) = 2 ^ (∑ q ∈ S, (1+q).factorization 2) * (A * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) := by ring
    _ = _ := by rw [h]; ring
end NinthRouting

namespace Core19181Capacity
/- The criterion holds for any collection of roots, including the full
canonical root set. It places a joint bound on their multiplicities. -/
theorem root_family_dvd {R L : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1) :
    (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D := by
  have hd := (Finset.prod_dvd_prod_of_subset L R (fun q : ℕ => ordCompl[2] (q+1)) hL).trans hcap
  have hcop : (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hR r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hroot q hq r hr (h.trans (Nat.ordCompl_dvd (q+1) 2))
  exact hcop.dvd_of_dvd_mul_right hd

theorem root_dvd {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hq
  have hd := root_family_dvd hcap hR hs (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hroot)
  simpa only [Finset.prod_singleton] using hd

/- Every true root is among the forms 2^b*d−1 with d dividing the
state's donor product. The exponent and odd divisor here are canonical. -/
theorem root_form {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    1 ≤ (q+1).factorization 2 ∧ (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D ∧
    q+1 = 2^(q+1).factorization 2 * (fun q : ℕ => ordCompl[2] (q+1)) q := by
  have hodd := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have heven : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) heven,
    root_dvd hcap (fun p h => (hR p h).1) hq hroot, ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/- Reflect a present-root update when the enumeration has produced a
factorization of the donor list into the used and unused factors. -/
end Core19181Capacity
namespace Core19181Reflection
private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem product_times_gap (P : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    (∏ p ∈ P, (1 + x p)) * (1 - ∑ p ∈ P, x p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hmem ih =>
    have hx0 := hx p (Finset.mem_insert_self p P)
    have hrest : ∀ q ∈ P, 0 ≤ x q := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hs : 0 ≤ ∑ q ∈ P, x q := Finset.sum_nonneg hrest
    have hp : 0 ≤ ∏ q ∈ P, (1 + x q) := Finset.prod_nonneg fun q hq => by linarith [hrest q hq]
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem]
    calc
      (1 + x p) * (∏ q ∈ P, (1+x q)) * (1 - (x p + ∑ q ∈ P, x q)) =
          (∏ q ∈ P, (1+x q)) * ((1+x p)*(1-(x p + ∑ q ∈ P, x q))) := by ring
      _ ≤ (∏ q ∈ P, (1+x q)) * (1 - ∑ q ∈ P, x q) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hx0 (add_nonneg hx0 hs)]
      _ ≤ 1 := ih hrest

/- A root has no unknown simple prime in its successor. -/


/- For a proposed threshold it suffices to rule out smaller roots. -/
theorem root_floor {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    {N : ℕ} (hN : ∀ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, N ≤ q) : ∀ p ∈ R, N ≤ p := by
  intro p hpr
  have hne : R.Nonempty := ⟨p,hpr⟩
  let q := R.min' hne
  have hq : q ∈ R := Finset.min'_mem R hne
  have hr : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    intro r hr hd
    have hmin : q ≤ r := Finset.min'_le R r hr
    have hg := two_mul_le (hp r hr).1 (hp r hr).2 (hp q hq).1 (hp q hq).2 hd
    have h2 := (hp r hr).1.two_le
    omega
  exact (hN q hr).trans (Finset.min'_le R p hpr)

/- All residual abundance is bounded by the canonical root weights. -/
theorem root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1 + (fun q : ℕ => 2 / ((q:ℚ)-1)) q) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g B R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => one_add_le_B (hp p h).1.two_le)
    (fun p h hg => B_step (hp _ hg).1.two_le (grow h hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  refine hr.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro q hq
  have hqp := hp q (Finset.mem_filter.mp hq).1
  have hv : (1:ℚ) < q := by exact_mod_cast hqp.1.one_lt
  dsimp only [B]
  field_simp [ne_of_gt (sub_pos.mpr hv)] <;> ring

/- Bound charged root masses using the number of available copies of
each donor. The finite map permits both single-use and repeated donors. -/
theorem charge_bound (R D : Finset ℕ) (donor : ℕ → ℕ) (cap : ℕ → ℕ)
    (cost : ℕ → ℚ) (hmap : ∀ q ∈ R, donor q ∈ D)
    (hcap : ∀ d ∈ D, (R.filter fun q => donor q = d).card ≤ cap d)
    (hcost : ∀ d ∈ D, 0 ≤ cost d)
    (hroot : ∀ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤ cost (donor q)) :
    (∑ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ ∑ d ∈ D, (cap d : ℚ)*cost d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := donor) (t := D) hmap]
  refine Finset.sum_le_sum (fun d hd => ?_)
  calc
    ∑ q ∈ R.filter (fun q => donor q = d), (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤
        ∑ _q ∈ R.filter (fun q => donor q = d), cost d := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqR,hlabel⟩ := Finset.mem_filter.mp hq
      simpa only [hlabel] using hroot q hqR
    _ = ((R.filter fun q => donor q = d).card : ℚ) * cost d := by simp [nsmul_eq_mul]
    _ ≤ (cap d : ℚ) * cost d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcap d hd) (hcost d hd)

/- Sound rejection of one deficient node. W bounds the fixed, binary
and previously selected factors, and M bounds the residual root mass. -/
end Core19181Reflection
namespace Sparse139

theorem unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D*∏ q ∈ R,q) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (hr r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : (fun q : ℕ => ordCompl[2] (q+1)) p*(fun q : ℕ => ordCompl[2] (q+1)) q ∣ ∏ v ∈ R,(fun q : ℕ => ordCompl[2] (q+1)) v := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => ordCompl[2] (q+1)) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
end Sparse139
end Core1594323Support
namespace OddCyclotomicSeeds
theorem squarefree_card {a : ℕ} (ha : Squarefree a) (nz : a≠0) :
    a.divisors.card = 2^a.primeFactors.card := by
  rw [Nat.card_divisors nz]
  calc
    _ = ∏ _p ∈ a.primeFactors, 2 := Finset.prod_congr rfl (fun p hp => by
      rw [Nat.factorization_eq_one_of_squarefree ha (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)])
    _ = _ := by simp

end OddCyclotomicSeeds
namespace OddNormalizedPaths
open Core1594323Support
private theorem pure_separation {q r : ℕ} (hlt : q<r)
    (hq : ∃ k : ℕ, Odd k ∧ q+1=2^k) (hr : ∃ k : ℕ, Odd k ∧ r+1=2^k) :
    4*(q+1)≤r+1 := by
  obtain ⟨k,hk,ek⟩ := hq
  obtain ⟨l,hl,el⟩ := hr
  have hkl : k<l := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have kl : k+2≤l := by
    have := Nat.odd_iff.mp hk
    have := Nat.odd_iff.mp hl
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) kl
  rw [pow_add,← ek,← el] at hp
  simpa [Nat.mul_comm] using hp

private theorem pure_tail (S : Finset ℕ) (y : ℕ) (hy : 0<y)
    (floor : ∀ q ∈ S,y≤q+1) (powers : ∀ q ∈ S,∃ k : ℕ, Odd k ∧ q+1=2^k) :
    ∑ q ∈ S, 2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) := by
  induction S using Finset.strongInductionOn generalizing y
  rename_i S ih
  by_cases he : S.Nonempty
  · let q := S.min' he
    have hq : q∈S := S.min'_mem he
    have hnext (r : ℕ) (hr : r∈S.erase q) : 4*(q+1)≤r+1 := by
      have hr' := Finset.mem_of_mem_erase hr
      have hlt : q<r := lt_of_le_of_ne (S.min'_le r hr') (Finset.ne_of_mem_erase hr).symm
      exact pure_separation hlt (powers q hq) (powers r hr')
    have ht := ih (S.erase q) (Finset.erase_ssubset hq) (4*(q+1)) (by positivity)
      hnext (fun r hr => powers r (Finset.mem_of_mem_erase hr))
    have fy : (y:ℚ)≤q+1 := by exact_mod_cast floor q hq
    have yp : 0<(y:ℚ) := by exact_mod_cast hy
    rw [← Finset.add_sum_erase S _ hq]
    push_cast at ht
    calc
      _ ≤ 2/((q:ℚ)+1)+8/(3*(4*(q+1))) := add_le_add le_rfl ht
      _ = 8/(3*((q:ℚ)+1)) := by field_simp [show (q:ℚ)+1≠0 by positivity]; ring
      _ ≤ 8/(3*(y:ℚ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    positivity

private theorem loss_product (S : Finset ℕ) (f : ℕ → ℚ)
    (h0 : ∀ q ∈ S, 0≤f q) (h1 : ∀ q ∈ S, f q≤1) :
    1-∑ q ∈ S,f q ≤ ∏ q ∈ S,(1-f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have q0 := h0 q (Finset.mem_insert_self q S)
    have q1 := h1 q (Finset.mem_insert_self q S)
    have s0 : 0≤∑ p ∈ S,f p := Finset.sum_nonneg fun p h => h0 p (Finset.mem_insert_of_mem h)
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun p h => h0 p (Finset.mem_insert_of_mem h)) (fun p h => h1 p (Finset.mem_insert_of_mem h)))
      (sub_nonneg.mpr q1)
    rw [Finset.prod_insert hq,Finset.sum_insert hq]
    exact le_trans (by nlinarith [mul_nonneg q0 s0]) hmul

private theorem reciprocal_bound (S : Finset ℕ) (hp : ∀ p ∈ S,p.Prime ∧ p≠2)
    (uniq : ∀ r ∈ S,∀ p ∈ S,∀ q ∈ S,r∣p+1 → r∣q+1 → p=q) :
    1-∑ q ∈ S.filter (fun q => ∀ r ∈ S, ¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(∏ p ∈ S,(1+1/(p:ℚ))) := by
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have pos (q : ℕ) (h : q∈L) : (1:ℚ)<q := by exact_mod_cast (hp q (Finset.mem_filter.mp h).1).1.one_lt
  have loss := loss_product L (fun q => 2/((q:ℚ)+1))
    (fun _ _ => by positivity) (fun q h => (div_le_one (by positivity)).mpr (by linarith [pos q h]))
  have pr := Core19181Reflection.root_product hp uniq
  change (∏ p ∈ S,(1+1/(p:ℚ))) ≤ ∏ q ∈ L,(1+2/((q:ℚ)-1)) at pr
  have gpos : 0<∏ p ∈ S,(1+1/(p:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have mpos : 0≤∏ q ∈ L,(1-2/((q:ℚ)+1)) := Finset.prod_nonneg fun q h =>
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [pos q h]))
  apply loss.trans
  apply (le_div_iff₀ gpos).mpr
  refine (mul_le_mul_of_nonneg_left pr mpos).trans ?_
  rw [← Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_eq_one
  intro q h
  have hv := pos q h
  field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]
  ring



/-- A neutral group's loss above an odd binary cutoff. At u=1, the
additional exclusion of 3 ensures that the first possible starting
exponent is still u+2. -/
theorem reciprocal_window {S : Finset ℕ} {A u : ℕ}
    (hp : ∀q∈S,q.Prime ∧ q≠2) (no3 : 3∉S) (ou : Odd u)
    (floor : ∀q∈S,2^u<q)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q) :
    1-1/(∏ q ∈ S,(1+1/(q:ℚ))) ≤ 2/(3*(2:ℚ)^u) := by
  have cap : (∏q∈S,ordCompl[2](q+1))∣1*(∏q∈S,q) := by
    rw [one_mul,←bal]; exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have powers (q : ℕ) (hq : q∈L) : ∃ k : ℕ, Odd k ∧ q+1=2^k := by
    obtain ⟨hmem,hroot⟩ := Finset.mem_filter.mp hq
    let k := (q+1).factorization 2
    obtain ⟨_,hodd,form⟩ := Core19181Capacity.root_form cap hp hmem hroot
    have eq : q+1=2^k := by simpa only [Nat.dvd_one.mp hodd,mul_one] using form
    have me : mersenne k=q := by unfold mersenne; omega
    have kp := Nat.Prime.of_mersenne (me ▸ (hp q hmem).1)
    refine ⟨k,kp.odd_of_ne_two ?_,eq⟩
    intro h
    rw [h] at eq
    exact no3 ((show q=3 by omega) ▸ hmem)
  have start (q : ℕ) (hq : q∈L) : 2^(u+2)≤q+1 := by
    obtain ⟨k,ok,eq⟩ := powers q hq
    have uk : u<k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      have := floor q (Finset.mem_filter.mp hq).1
      omega
    have sk : u+2≤k := by have := Nat.odd_iff.mp ok; have := Nat.odd_iff.mp ou; omega
    exact eq ▸ Nat.pow_le_pow_right (by decide) sk
  have tail := pure_tail L (2^(u+2)) (by positivity) start powers
  have rbound := reciprocal_bound S hp un
  change 1-(∑ q ∈ L,2/((q:ℚ)+1))≤_ at rbound
  push_cast at tail
  rw [pow_add] at tail
  have val : 8 / (3 * ((2:ℚ)^u * 2^2))=2/(3*2^u) := by field_simp; ring
  rw [val] at tail
  linarith

theorem global_gain {S : Finset ℕ} {A : ℕ} (hp : ∀q∈S,q.Prime ∧ q≠2)
    (no3 : 3∉S) (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q) :
    (∏ q ∈ S,(1+1/(q:ℚ)))≤3/2 := by
  have floor : ∀q∈S,2^1<q := fun q hq => by
    have := (hp q hq).1.two_le; have := (hp q hq).2; omega
  have w := reciprocal_window hp no3 (by decide : Odd 1) floor bal
  let G := ∏ q ∈ S,(1+1/(q:ℚ))
  have g1 : 1≤G := Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  change 1-1/G ≤ 2/(3*(2:ℚ)^1) at w
  norm_num at w
  have rg : 2/3≤1/G := by rw [one_div]; linarith
  have h := (le_div_iff₀ (by linarith : 0<G)).mp rg
  change G≤_
  linarith

/-- For a neutral group, A=2^z V and AG a power of two imply that
VG is itself a dyadic power, also for negative z. -/
theorem normalized_dyadic {S : Finset ℕ} {A : ℕ} {V : ℚ} {z : ℤ}
    (hp : ∀q∈S,q.Prime ∧ q≠2)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q)
    (norm : (A:ℚ)=(2:ℚ)^z*V) :
    ∃ k : ℤ,V*(∏ q ∈ S,(1+1/(q:ℚ)))=(2:ℚ)^k := by
  have h := NinthRouting.group_ratio (A:=A) (d:=1) hp (by simpa only [Nat.add_comm 1,one_mul] using bal)
  simp only [Nat.cast_one,mul_one,norm,mul_assoc] at h
  let j := ∑ q ∈ S,(1+q).factorization 2
  refine ⟨(j:ℤ)-z,?_⟩
  rw [zpow_sub₀ (by norm_num),zpow_natCast]
  apply (eq_div_iff (zpow_ne_zero _ (by norm_num))).mpr
  simpa only [mul_comm ((2:ℚ)^z)] using h

theorem dyadic_between {V G : ℚ} {k : ℤ}
    (eq : V*G=(2:ℚ)^k) (lo : (1:ℚ)/2 < V*G) (hi : V*G<2) : V*G=1 := by
  have kz : k=0 := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with h|h
    · have w := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show k≤(-1:ℤ) by omega)
      norm_num at w; linarith
    · have w := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show (1:ℤ)≤k by omega)
      norm_num at w; linarith
  simpa only [kz,zpow_zero] using eq

end OddNormalizedPaths
namespace FixedCoreOddLayers
open Core1594323Support
open scoped ArithmeticFunction.Omega
/- The normalization and the notation in this section are from @ubuwaits,
OddExponent.lean at 3956165ebdbbe5920bf147a1d571025cce305579.
Their statements for arbitrary positive exponents apply at odd a here. -/





theorem oddPart_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    (fun n : ℕ => ordCompl[2] n) (∏ q ∈ S, f q) = ∏ q ∈ S, (fun n : ℕ => ordCompl[2] n) (f q) := by
  induction S using Finset.induction_on with
  | empty => simp []
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, ← ih]
    exact Nat.ordCompl_mul _ _ 2




theorem abundancy_cross {S : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) :
    (fun S : Finset ℕ => ∏ q∈S,(1+1/(q:ℚ))) S * ((fun S : Finset ℕ => ∏ q∈S,q) S : ℚ) = ((fun S : Finset ℕ => ∏ q∈S,(1+q)) S : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring


theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^a*c) = (2^a+1)*(fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  dsimp only
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem normalize {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0)
    {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hd : (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^a*c)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^a*c)*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S ∧ (∀ q ∈ S, ¬ q ∣ c) ∧ (fun S : Finset ℕ => ∏ q∈S,(1+1/(q:ℚ))) S < 2 ∧
    (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)*(2^a+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S = c*(fun S : Finset ℕ => ∏ q∈S,q) S := by
  have h2d : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hs : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S := fun q hq =>
    ⟨(hp q hq).1, fun he => (hp q hq).2 (he ▸ h2d)⟩
  have hcop (q : ℕ) (hq : q ∈ S) (hu : q ∣ c) : False := (hp q hq).2 (dvd_mul_of_dvd_right hu _)
  rw [sigma_power_two_times ha hc hc0] at hd
  refine ⟨hs,hcop,?_,?_⟩
  · have hsig : c ≤ (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := calc
      c = _ := (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hc0).symm
      _ ≤ _ := Finset.prod_le_prod' (fun q _ => Nat.le_add_left _ _)
    have hcQ : (0:ℚ) < c := by exact_mod_cast (Nat.pos_of_ne_zero hc0)
    have hsQ : (c:ℚ) ≤ (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := by exact_mod_cast hsig
    have hprod : 0 < ((fun S : Finset ℕ => ∏ q∈S,q) S:ℚ) := by exact_mod_cast (Finset.prod_pos fun q hq => (hs q hq).1.pos)
    have hh : ((2:ℚ)^a+1)*((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c:ℚ)*((fun S : Finset ℕ => ∏ q∈S,(1+q)) S:ℚ) =
        2*(2^a*(c:ℚ))*((fun S : Finset ℕ => ∏ q∈S,q) S:ℚ) := by exact_mod_cast hd
    rw [← abundancy_cross hs,← mul_assoc] at hh
    have ht := mul_right_cancel₀ hprod.ne' hh
    by_contra! hn
    have h1 := mul_le_mul_of_nonneg_left hn (show (0:ℚ) ≤ (2^a+1)*((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c:ℚ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsQ (show (0:ℚ) ≤ 2^a by positivity)
    linarith
  · have mult (u v : ℕ) : (fun n : ℕ => ordCompl[2] n) (u*v) = (fun n : ℕ => ordCompl[2] n) u * (fun n : ℕ => ordCompl[2] n) v := Nat.ordCompl_mul _ _ _
    have strip (j u : ℕ) : (fun n : ℕ => ordCompl[2] n) (2^j*u)=(fun n : ℕ => ordCompl[2] n) u := Nat.ordCompl_self_pow_mul _ _ Nat.prime_two
    have hr : 2*(2^a*c)*(fun S : Finset ℕ => ∏ q∈S,q) S = 2^(a+1)*(c*(fun S : Finset ℕ => ∏ q∈S,q) S) := by rw [pow_succ]; ac_rfl
    have H := congrArg (fun n : ℕ => ordCompl[2] n) (hd.trans hr)
    have hM : ¬2 ∣ 2^a+1 := by have := dvd_pow_self 2 ha.ne'; omega
    have hm : (fun n : ℕ => ordCompl[2] n) (2^a+1)=2^a+1 := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr hM)
    have hodd : (fun n : ℕ => ordCompl[2] n) c=c := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      (.inr (by obtain ⟨i,hi⟩ := hc; omega))
    have hpr : (fun n : ℕ => ordCompl[2] n) ((fun S : Finset ℕ => ∏ q∈S,q) S) = (fun S : Finset ℕ => ∏ q∈S,q) S := by
      apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      right
      intro h
      obtain ⟨q,hq,hq2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h
      exact (hs q hq).2 (((hs q hq).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hq2)
    dsimp only at mult strip hm hodd hpr
    rw [mult,mult (2^a+1),strip,mult c,hm,hodd,hpr] at H
    have hop : (fun n : ℕ => ordCompl[2] n) ((fun S : Finset ℕ => ∏ q∈S,(1+q)) S)=(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S := oddPart_prod S _
    simpa only [hop,mul_comm (2^a+1) ((fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c))] using H



end FixedCoreOddLayers
namespace OddCycloNormal
open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem expand_supported {m u : ℕ} (hu : u ≠ 0)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    expand ℤ u (cyclotomic m ℤ) = cyclotomic (u*m) ℤ := by
  induction u using induction_on_primes with
  | zero => exact (hu rfl).elim
  | one => simp
  | prime_mul p v pp ih =>
    have v0 : v ≠ 0 := fun h => hu (by simp [h])
    have vS : ∀ q : ℕ, q.Prime → q ∣ v → q ∣ m := fun q hq qv =>
      support q hq (dvd_mul_of_dvd_right qv _)
    have pm := support p pp (dvd_mul_right p v)
    rw [expand_mul, ih v0 vS, cyclotomic_expand_eq_cyclotomic pp
      (dvd_mul_of_dvd_right pm v)]
    congr 1
    ac_rfl

theorem product_abs {n : ℕ} (hn : Odd n) (b : ℕ) :
    (∏ d∈n.divisors, ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs) = b^n+1 := by
  have s := congrArg (fun f : ℤ[X] => f.eval (-(b:ℤ)))
    (prod_cyclotomic_eq_X_pow_sub_one hn.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at s
  rw [hn.neg_pow, ←neg_add'] at s
  change (∏ d∈n.divisors, Int.natAbsHom ((cyclotomic d ℤ).eval (-(b:ℤ)))) = _
  rw [←map_prod, s]
  change Int.natAbs (-((b:ℤ)^n+1))=b^n+1
  rw [Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (b^n+1)

theorem normalize_at {m b : ℕ} (hm : Odd m) (hb : 0<b) :
    (((cyclotomic m ℤ).eval (-(b:ℤ))).natAbs : ℚ) =
      (b:ℚ)^(m.totient) * ∏ e∈m.divisors,(1 + (1/(b:ℚ))^e)^(μ (m/e)) := by
  let f (d : ℕ) : ℚ := if Odd d then
    ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs / (b:ℚ)^d.totient else 1
  let g (d : ℕ) : ℚ := 1 + (1/(b:ℚ))^d
  have down (j n : ℕ) (dvd : j∣n) (hn : Odd n) : Odd j := by
    obtain ⟨k, rfl⟩ := dvd
    exact (Nat.odd_mul.mp hn).1
  have fn (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    by_cases od : Odd d
    · have dv := Finset.dvd_prod_of_mem (fun j : ℕ => ((cyclotomic j ℤ).eval (-(b:ℤ))).natAbs)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)
      rw [product_abs od] at dv
      have nz : ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs ≠ 0 := by intro h; simp [h] at dv
      rw [show f d = _ from if_pos od]
      exact div_ne_zero (Nat.cast_ne_zero.mpr nz) (pow_ne_zero _ (by exact_mod_cast hb.ne'))
    · simp [f, od]
  have gn (d : ℕ) (_ : 0<d) : g d ≠ 0 := by dsimp [g]; positivity
  have top (n : ℕ) (_ : 0<n) (on : Odd n) : ∏ e∈n.divisors,f e = g n := by
    have eqf : ∀ e∈n.divisors, f e =
        ((cyclotomic e ℤ).eval (-(b:ℤ))).natAbs / (b:ℚ)^e.totient :=
      fun e he => if_pos (down e n (Nat.dvd_of_mem_divisors he) on)
    rw [Finset.prod_congr rfl eqf, Finset.prod_div_distrib, ←Nat.cast_prod,
      product_abs on, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
    dsimp [g]
    push_cast
    rw [div_pow, one_pow]
    field_simp
  have raw := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero
    {d : ℕ | Odd d} down fn gn).mp top m hm.pos hm
  rw [Nat.prod_divisorsAntidiagonal' (fun x y => g y ^ μ x)] at raw
  simp only [f, hm, if_true, g] at raw
  rw [mul_comm]
  exact (div_eq_iff (pow_ne_zero _ (by exact_mod_cast hb.ne'))).mp raw.symm

theorem normalize {m u : ℕ} (hm : Odd m) (hu : Odd u)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    (((cyclotomic (u*m) ℤ).eval (-2)).natAbs : ℚ) = (2:ℚ)^(u*m.totient) *
      ∏ e∈m.divisors,(1+(1/(2:ℚ)^u)^e)^(μ (m/e)) := by
  rw [←expand_supported hu.pos.ne' support, expand_eval, hu.neg_pow]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_mul] using
    (normalize_at (m:=m) (b:=2^u) hm (by positivity))

/-- The normalization in the dyadic notation used by the interval estimates. -/
theorem normalize_dyadic {m u : ℕ} (hm : Odd m) (hu : Odd u)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    ∃ J : ℤ, (((cyclotomic (u*m) ℤ).eval (-2)).natAbs : ℚ) =
      (2:ℚ)^J * ∏ e∈m.divisors,(1+((1/2:ℚ)^u)^e)^(μ (m/e)) := by
  refine ⟨(u*m.totient : ℕ), ?_⟩
  simpa only [zpow_natCast, div_pow, one_pow] using normalize hm hu support

end OddCycloNormal

/- Graham path accounting for neutral groups missing 5 and 7. -/
namespace ScaleTwoNoFiveSeven
open Core1594323Support

private theorem weight_le_generic (p : ℕ) (hp : p.Prime) :
    (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  by_cases e3 : p=3
  · subst p; norm_num []
  by_cases e7 : p=7
  · subst p; norm_num []
  by_cases e11 : p=11
  · subst p; norm_num []
  by_cases e43 : p=43
  · subst p; norm_num []
  by_cases e31 : p=31
  · subst p; norm_num []
  by_cases e61 : p=61
  · subst p; norm_num []
  by_cases e127 : p=127
  · subst p; norm_num []
  simp [e3,e7,e11,e43,e31,e61,e127]

private theorem generic_decreasing {t p : ℕ} (ht : 2 ≤ t) (hp : t ≤ p) :
    ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((t : ℚ) + 1) / ((t : ℚ) - 1) := by
  have ht' : (2 : ℚ) ≤ t := by exact_mod_cast ht
  have hp' : (t : ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem weight_cost (p : ℕ) (hp : p.Prime) (p7 : p≠7) : 1+1/(p:ℚ)≤(fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p := by
  by_cases e3 : p=3
  · subst p; norm_num []
  by_cases e11 : p=11
  · subst p; norm_num []
  by_cases e43 : p=43
  · subst p; norm_num []
  by_cases e31 : p=31
  · subst p; norm_num []
  by_cases e61 : p=61
  · subst p; norm_num []
  by_cases e127 : p=127
  · subst p; norm_num []
  simp only [ if_neg e3,if_neg p7,if_neg e11,if_neg e43,if_neg e31,if_neg e61,if_neg e127]
  have hq : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hE : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [hE, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem weight_step {c p : ℕ} (hc : c.Prime) (hp : p.Prime) (hc2 : c ≠ 2)
    (hp2 : p ≠ 2) (c7 : c≠7) (p5 : p≠5) (hd : c ∣ p+1) : (1 + 1 / (c : ℚ)) * (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p ≤ (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) c := by
  have h2 : 2 ∣ p+1 := by obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2; omega
  have hd2 := ((Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)).mul_dvd_of_dvd_of_dvd h2 hd
  have hl := Nat.le_of_dvd (by omega : 0 < p+1) hd2
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  by_cases h3 : c=3
  · subst c
    by_cases next : p=11
    · subst p; norm_num []
    have floor : 17≤p := by omega
    have bound := (weight_le_generic p hp).trans (generic_decreasing (by decide : 2≤17) floor)
    change (1+1/(3:ℚ))*(fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p≤3/2
    generalize hw : (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p = w at bound ⊢
    norm_num at bound ⊢
    linarith
  by_cases h11 : c=11
  · subst c
    by_cases next : p=43
    · subst p; norm_num []
    have no21 : p≠21 := by rintro rfl; norm_num at hp
    have floor : 65≤p := by omega
    have bound := (weight_le_generic p hp).trans (generic_decreasing (by decide : 2≤65) floor)
    change (1+1/(11:ℚ))*(fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p≤9/8
    generalize hw : (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p = w at bound ⊢
    norm_num at bound ⊢
    linarith
  by_cases h43 : c=43
  · subst c
    have no85 : p≠85 := by rintro rfl; norm_num at hp
    have no171 : p≠171 := by rintro rfl; norm_num at hp
    have floor : 257≤p := by omega
    have bound := (weight_le_generic p hp).trans (generic_decreasing (by decide : 2≤257) floor)
    change (1+1/(43:ℚ))*(fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p≤33/32
    generalize hw : (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p = w at bound ⊢
    norm_num at bound ⊢
    linarith
  by_cases h31 : c=31
  · subst c
    by_cases next : p=61
    · subst p; norm_num []
    have floor : 123≤p := by omega
    have bound := (weight_le_generic p hp).trans (generic_decreasing (by decide : 2≤123) floor)
    change (1+1/(31:ℚ))*(fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p≤256/243
    generalize hw : (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p = w at bound ⊢
    norm_num at bound ⊢
    linarith
  by_cases h61 : c=61
  · subst c
    have no121 : p≠121 := by rintro rfl; norm_num at hp
    have no243 : p≠243 := by rintro rfl; norm_num at hp
    have no365 : p≠365 := by rintro rfl; norm_num at hp
    have floor : 487≤p := by omega
    have bound := (weight_le_generic p hp).trans (generic_decreasing (by decide : 2≤487) floor)
    change (1+1/(61:ℚ))*(fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p≤248/243
    generalize hw : (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p = w at bound ⊢
    norm_num at bound ⊢
    linarith
  by_cases h127 : c=127
  · subst c
    have no253 : p≠253 := by rintro rfl; norm_num at hp
    have no507 : p≠507 := by rintro rfl; norm_num at hp
    have floor : 761≤p := by omega
    have bound := (weight_le_generic p hp).trans (generic_decreasing (by decide : 2≤761) floor)
    change (1+1/(127:ℚ))*(fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p≤96/95
    generalize hw : (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) p = w at bound ⊢
    norm_num at bound ⊢
    linarith
  have hc' : (1 : ℚ) < c := by exact_mod_cast hc.one_lt
  have hl' : 2*(c:ℚ) ≤ p+1 := by exact_mod_cast hl
  apply (mul_le_mul_of_nonneg_left (weight_le_generic p hp) (by positivity : 0 ≤ 1+1/(c:ℚ))).trans
  simp only [if_neg h3,if_neg c7,if_neg h11,if_neg h43,if_neg h31,if_neg h61,if_neg h127]
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2*c)]

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem sharper_root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (h5 : 5∉R) (h7 : 7∉R)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) q := by
  classical
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => weight_cost p (hp p h).1 (fun e => h7 (e ▸ h)))
    (fun p h hg => weight_step (hp _ hg).1 (hp _ h).1 (hp _ hg).2 (hp _ h).2 (fun e => h7 (e ▸ hg)) (fun e => h5 (e ▸ h)) (edge hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  exact hr

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

private theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity

/-- The exact constant from the three small leaves 7, 31, 127 and the
geometric tail from 8191. -/

theorem gain_lt {A : ℕ} {T : Finset ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (h5 : 5∉T) (h7 : 7∉T) (bal : A*(∏q∈T,ordCompl[2](q+1)) = ∏q∈T,q) :
    (∏q∈T,(1+1/(q:ℚ))) < 8/5 := by
  have cap : (∏q∈T,ordCompl[2](q+1))∣1*(∏q∈T,q) := by
    rw [one_mul, ←bal]
    exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  let L := T.filter fun q => ∀ r∈T, ¬r∣q+1
  have pure (q : ℕ) (hq : q∈L) : ∃ k : ℕ,q+1=2^k := by
    obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,ho,form⟩ := Core19181Capacity.root_form cap hp hm hr
    exact ⟨_,by simpa only [Nat.dvd_one.mp ho,mul_one] using form⟩
  have bound := mersenne_bound (fun (p : ℕ) => (if p=3 then 3/2 else if p=7 then 1 else if p=11 then 9/8 else if p=43 then 33/32 else if p=31 then 256/243 else if p=61 then 248/243 else if p=127 then 96/95 else ((p:ℚ)+1)/((p:ℚ)-1) : ℚ)) L (fun q hq => (hp q (Finset.mem_filter.mp hq).1).1) pure
    (fun q hq => by
      have mem := (Finset.mem_filter.mp hq).1
      have pr := (hp q mem).1
      refine ⟨?_,weight_le_generic q pr⟩
      exact lt_of_lt_of_le (by positivity) (weight_cost q pr (fun e => h7 (e ▸ mem))))
    (by norm_num [])
  exact (sharper_root_product hp h5 h7 un).trans_lt (bound.trans_lt (by norm_num []))

end ScaleTwoNoFiveSeven
open Core1594323Support

namespace ScaleTwoSeven
open Core1594323Support

/-- A neutral group whose normalized seed lies in either scale-two first-layer
window consumes the simple prime seven. The even window uses the finite
forest bound for groups omitting five and seven. -/
theorem seven_of_normalized {S : Finset ℕ} {A : ℕ} {V : ℚ} {z : ℤ}
    (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (no5 : 5 ∉ S)
    (bal : A * (∏ q ∈ S, ordCompl[2](q+1)) = ∏ q ∈ S, q)
    (norm : (A:ℚ)=(2:ℚ)^z*V)
    (gain_lt_two : (∏ q ∈ S, (1+1/(q:ℚ))) < 2)
    (cap_no7 : 7 ∉ S → (∏ q ∈ S, (1+1/(q:ℚ))) ≤ 8/5)
    (windows : (1<V ∧ V<5/4) ∨ (0<V ∧ 12/11<1/V ∧ 1/V<5/4)) : 7 ∈ S := by
  by_contra no7
  let G := ∏ q ∈ S, (1+1/(q:ℚ))
  have g1 : 1≤G := Finset.one_le_prod fun q _ => NinthRouting.gain_one_le q
  have gp : 0<G := by linarith
  obtain ⟨k,eq⟩ := OddNormalizedPaths.normalized_dyadic hp bal norm
  change V*G = _ at eq
  change G < 2 at gain_lt_two
  rcases windows with ⟨h1,ht⟩ | ⟨vp,hl,hr⟩
  · have lo : 1<V*G := h1.trans_le (le_mul_of_one_le_right (by linarith) g1)
    have hi : V*G<2 := calc
      _ ≤ V*(8/5) := mul_le_mul_of_nonneg_left (cap_no7 no7) (by linarith)
      _ < 2 := by linarith
    have := OddNormalizedPaths.dyadic_between eq (by linarith) hi
    linarith
  · have small := (lt_div_iff₀ vp).mp hl
    have large := (div_lt_iff₀ vp).mp hr
    have vh : V<1 := by linarith
    have vl : 1/2<V := by linarith
    have lo : 1/2<V*G := vl.trans_le (le_mul_of_one_le_right vp.le g1)
    have hi : V*G<2 := (mul_lt_mul_of_pos_right vh gp).trans_le (by simpa using gain_lt_two.le)
    have lock := OddNormalizedPaths.dyadic_between eq lo hi
    have gain : G=1/V := (eq_div_iff vp.ne').mpr (by simpa [mul_comm] using lock)
    have no3 : 3 ∉ S := by
      intro h3
      have rest : 1 ≤ ∏ q ∈ S.erase 3,(1+1/(q:ℚ)) := Finset.one_le_prod fun q _ => NinthRouting.gain_one_le q
      have forced : 1+1/(3:ℚ)≤G := by
        dsimp only [G]
        rw [← Finset.mul_prod_erase S (fun q:ℕ => 1+1/(q:ℚ)) h3]
        exact le_mul_of_one_le_right (by norm_num) rest
      rw [gain] at forced
      linarith
    have floor (q : ℕ) (hq : q∈S) : 2^3 < q := by
      by_contra! le
      have trial : ∀ w : Fin 9, (w:ℕ).Prime → (w:ℕ)=2 ∨ (w:ℕ)=3 ∨ (w:ℕ)=5 ∨ (w:ℕ)=7 := by decide
      rcases trial ⟨q,by omega⟩ (hp q hq).1 with a|a|a|a
      · exact (hp q hq).2 a
      · exact no3 (a ▸ hq)
      · exact no5 (a ▸ hq)
      · exact no7 (a ▸ hq)
    have w := OddNormalizedPaths.reciprocal_window hp no3 (by decide : Odd 3) floor bal
    change 1-1/G ≤ 2/(3*(2:ℚ)^3) at w
    have rg : 11/12≤1/G := by norm_num at w; rw [one_div]; linarith
    have upper := (le_div_iff₀ gp).mp rg
    rw [gain] at upper
    linarith

end ScaleTwoSeven

/- Möbius correction windows at binary scale four. The parity of the divisor
indices gives the sharp tail bound used at w=1/4. -/

namespace FixedCoreMobiusFour

private theorem geom_tail {y : ℚ} (hy : 0 ≤ y) (h : y < 1) (S : Finset ℕ)
    (k : ℕ) (floor : ∀ e ∈ S, k ≤ e) :
    (∑ e ∈ S, y^e) ≤ y^k/(1-y) := by
  let M := S.sup id + 1
  have sub : S ⊆ Finset.Ico k M := fun e he => Finset.mem_Ico.mpr
    ⟨floor e he, Nat.lt_succ_of_le (Finset.le_sup (f := id) he)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (geom_sum_Ico_le_of_lt_one hy h)

private theorem prod_loss (S : Finset ℕ) {t : ℕ → ℚ}
    (ht : ∀ e ∈ S, 0 ≤ t e ∧ t e ≤ 1) :
    1 - ∑ e ∈ S, t e ≤ ∏ e ∈ S, (1-t e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    have ev := ht e (Finset.mem_insert_self e S)
    have su : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ 1 :=
      fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have sn := Finset.sum_nonneg (fun i hi => (su i hi).1)
    rw [Finset.sum_insert he, Finset.prod_insert he]
    exact (show 1-(t e+∑ i ∈ S,t i) ≤ (1-t e)*(1-∑ i ∈ S,t i) by
      nlinarith [mul_nonneg ev.1 sn]).trans
      (mul_le_mul_of_nonneg_left (ih su) (sub_nonneg.mpr ev.2))

private theorem factor_bounds {z w : ℚ} (hz : 0 ≤ z)
    (hw : w=1+z ∨ w=(1+z)⁻¹) : 1-z ≤ w ∧ 1-z ≤ w⁻¹ ∧ 0<w := by
  have hinv : 1-z ≤ (1+z)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg z]
  rcases hw with rfl | rfl
  · exact ⟨by linarith, hinv, by positivity⟩
  · simpa only [inv_inv] using (show 1-z ≤ (1+z)⁻¹ ∧ 1-z ≤ 1+z ∧
      0<(1+z)⁻¹ from ⟨hinv,by linarith,by positivity⟩)

private theorem signed_lower {y : ℚ} (hy : 0 ≤ y) (h1 : y ≤ 1)
    (S : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ e ∈ S, 1-y^e ≤ w e) :
    1-∑ e ∈ S,y^e ≤ ∏ e ∈ S,w e := by
  have hr (e : ℕ) : 0 ≤ y^e ∧ y^e ≤ 1 := ⟨by positivity,pow_le_one₀ hy h1⟩
  exact (prod_loss S (fun e _ => hr e)).trans (Finset.prod_le_prod
    (fun e _ => sub_nonneg.mpr (hr e).2) hw)


private theorem odd_sum {w : ℚ} (hw : 0<w) (h4 : w≤1/4) (S : Finset ℕ)
    (floor : ∀e∈S,3≤e) (odd : ∀e∈S,Odd e) : (∑e∈S,w^e) ≤ w/15 := by
  let h (e : ℕ) := (e-3)/2
  have eq (e : ℕ) (he : e∈S) : e=3+2*h e := by
    obtain ⟨i,hI⟩ := odd e he
    have := floor e he
    dsimp [h]; omega
  have inj (i : ℕ) (hi : i∈S) (j : ℕ) (hj : j∈S) (hh : h i=h j) : i=j := by
    have := eq i hi; have := eq j hj; omega
  have w2 := mul_self_le_mul_self hw.le h4
  have wgt : w^2<1 := by nlinarith
  have ss : (∑e∈S,w^e)=w^3*(∑j∈S.image h,(w^2)^j) := by
    rw [Finset.mul_sum,Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro i hi
    calc w^i=w^(3+2*h i) := congrArg (w^·) (eq i hi)
         _ = _ := by rw [pow_add,pow_mul]
  rw [ss]
  have g := geom_tail (sq_nonneg w) wgt (S.image h) 0 (fun _ _ => Nat.zero_le _)
  rw [pow_zero] at g
  refine (mul_le_mul_of_nonneg_left g (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left w2 hw.le]

private theorem four_bounds {y : ℚ} (hy : 0 < y) (h4 : y ≤ 1/4) (S : Finset ℕ)
    (w : ℕ → ℚ) (floor : ∀ e ∈ S, 3 ≤ e) (odd : ∀e∈S,Odd e)
    (sign : ∀ e ∈ S, w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1-y/15 ≤ ∏ e ∈ S,w e ∧ (∏ e ∈ S,w e) ≤ 1/(1-y/15) := by
  have h1 : y<1 := by linarith
  have hs := odd_sum hy h4 S floor odd
  have b (e : ℕ) (he : e∈S) := factor_bounds (pow_nonneg hy.le e) (sign e he)
  have low := signed_lower hy.le h1.le S w (fun e he => (b e he).1)
  have invlow := signed_lower hy.le h1.le S (fun e => (w e)⁻¹)
    (fun e he => (b e he).2.1)
  rw [Finset.prod_inv_distrib] at invlow
  have pos := Finset.prod_pos (fun e he => (b e he).2.2)
  refine ⟨by linarith, ?_⟩
  have he : 1-y/15 ≤ 1/(∏ e ∈ S,w e) := by rw [one_div]; linarith
  rw [le_div_iff₀ (by linarith : 0<1-y/15)]
  simpa only [mul_comm] using (le_div_iff₀ pos).mp he

private theorem first_positive {y : ℚ} (hy : 0<y) (h4 : y≤1/4) (S : Finset ℕ)
    (w : ℕ → ℚ) {r : ℕ} (hr : r∈S) (least : ∀ e∈S,r≤e) (pos : w r=1+y^r)
    (sign : ∀ e∈S,w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1 < ∏ e∈S,w e := by
  have h1 : y<1 := by linarith
  have sub (e : ℕ) (he : e∈S.erase r) : r+1 ≤ e :=
    Nat.succ_le_iff.mpr (lt_of_le_of_ne (least e (Finset.mem_of_mem_erase he))
      (Finset.ne_of_mem_erase he).symm)
  have hs := geom_tail hy.le h1 (S.erase r) (r+1) sub
  have hm : y^(r+1)/(1-y) ≤ y^r/3 := by
    rw [pow_succ, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg hy.le r) (sub_nonneg.mpr h4)]
  have lower := signed_lower hy.le h1.le (S.erase r) w
    (fun e he => (factor_bounds (pow_nonneg hy.le e) (sign e (Finset.mem_of_mem_erase he))).1)
  have hb : 1-y^r/3 ≤ ∏ i∈S.erase r,w i := by linarith
  rw [← Finset.mul_prod_erase S w hr, pos]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb (by positivity))
  have yp := pow_pos hy r
  have y1 : y^r ≤ 1 := pow_le_one₀ hy.le h1.le
  nlinarith [mul_nonneg yp.le (sub_nonneg.mpr y1)]

open scoped ArithmeticFunction.Moebius

private theorem correction_floor {m e : ℕ} (odd : Odd m)
    (he : e∈m.divisors.erase 1) : 3≤e := by
  have eh := Finset.mem_erase.mp he
  obtain ⟨k, hk⟩ := odd.of_dvd_nat (Nat.dvd_of_mem_divisors eh.2)
  omega

private theorem correction_sign {m e : ℕ} (sq : Squarefree m)
    (he : e∈m.divisors.erase 1) (y : ℚ) :
    (1+y^e)^(μ (m/e))=1+y^e ∨ (1+y^e)^(μ (m/e))=(1+y^e)⁻¹ := by
  have ed := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2
  have sq' := sq.squarefree_of_dvd (Nat.div_dvd_of_dvd ed)
  rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq') with h|h
  · left; simp [h]
  · right; simp [h]

/-- For either Möbius sign, normalize by the appropriate leading 1+w factor.
The odd-parity reciprocal is at least 59/48 at the endpoint 1/4. -/
theorem windows {w : ℚ} (hw : 0<w) (h4 : w≤1/4) {m : ℕ} (hm : 1< m)
    (odd : Odd m) (sq : Squarefree m) :
    let C := ∏ e∈m.divisors.erase 1,(1+w^e)^(μ (m/e))
    (μ m=1 → 1<(1+w)*C ∧ (1+w)*C<1+w) ∧
      (μ m= -1 → 1/2<C/(1+w) ∧ C/(1+w)<1 ∧
        1+11*w/12≤(1+w)/C ∧ (1+w)/C<1+w) := by
  let S := m.divisors.erase 1
  let f (e : ℕ) : ℚ := (1+w^e)^(μ (m/e))
  let C := ∏e∈S,f e
  have fl (e : ℕ) (he : e∈S) := correction_floor odd he
  have sg (e : ℕ) (he : e∈S) := correction_sign sq he w
  have od (e : ℕ) (he : e∈S) : Odd e := odd.of_dvd_nat (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2)
  obtain ⟨lo,up⟩ := four_bounds hw h4 S f fl od sg
  change 1-w/15≤C at lo
  change C≤1/(1-w/15) at up
  have cp : 0<C := by linarith
  have sl : 0<1-w/15 := by linarith
  have wp : 0<1+w := by linarith
  have wq := mul_nonneg hw.le (sub_nonneg.mpr h4)
  have csmall : C<1+w := up.trans_lt (by rw [div_lt_iff₀ sl]; nlinarith)
  let r := m.minFac
  have rp : Nat.Prime r := Nat.minFac_prime (by omega)
  have rd : r∣m := Nat.minFac_dvd m
  have hr : r∈S := Finset.mem_erase.mpr ⟨rp.ne_one,Nat.mem_divisors.mpr ⟨rd,by omega⟩⟩
  have least (e : ℕ) (he : e∈S) : r≤e := Nat.minFac_le_of_dvd (by have := fl e he; omega)
    (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2)
  have de : m/r*r=m := Nat.div_mul_cancel rd
  have co := Nat.coprime_of_squarefree_mul (show Squarefree (m/r*r) by rw [de]; exact sq)
  have mu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime co
  rw [de,ArithmeticFunction.moebius_apply_prime rp] at mu
  change (μ m=1 → 1<(1+w)*C ∧ (1+w)*C<1+w) ∧ _
  constructor
  · intro ht
    have fr : μ (m/r)= -1 := by linarith
    have invsign (e : ℕ) (h : e∈S) : (f e)⁻¹=1+w^e ∨ (f e)⁻¹=(1+w^e)⁻¹ := by
      rcases sg e h with hp|hn
      · exact Or.inr (congrArg Inv.inv hp)
      · exact Or.inl (by change ((1+w^e)^(μ (m/e)))⁻¹=_; rw [hn,inv_inv])
    have p := first_positive hw h4 S (fun e => (f e)⁻¹) hr least (by simp [f,fr]) invsign
    rw [Finset.prod_inv_distrib] at p
    change 1<C⁻¹ at p
    rw [←one_div,lt_div_iff₀ cp,one_mul] at p
    refine ⟨?_,by simpa only [mul_one] using mul_lt_mul_of_pos_left p wp⟩
    exact lt_of_lt_of_le (by nlinarith : 1<(1+w)*(1-w/15)) (mul_le_mul_of_nonneg_left lo wp.le)
  · intro ht
    have fr : μ (m/r)=1 := by linarith
    have p := first_positive hw h4 S f hr least (by simp [f,fr]) sg
    change 1<C at p
    have lo' : 1-w/15≤1/C := by
      rw [le_div_iff₀ cp]; simpa only [mul_comm] using (le_div_iff₀ sl).mp up
    have u := mul_le_mul_of_nonneg_left lo' wp.le
    rw [←mul_div_assoc,mul_one] at u
    change 1/2<C/(1+w) ∧ C/(1+w)<1 ∧ 1+11*w/12≤(1+w)/C ∧ (1+w)/C<1+w
    refine ⟨(lt_div_iff₀ wp).mpr (by linarith), (div_lt_one wp).mpr csmall,
      (by nlinarith : 1+11*w/12≤(1+w)*(1-w/15)).trans u, (div_lt_iff₀ cp).mpr ?_⟩
    exact lt_mul_of_one_lt_right wp p

end FixedCoreMobiusFour
namespace ScaleTwoAllocation
open scoped ArithmeticFunction.Omega

/-- A neutral factor must use the specific prime q₀. Across all the factors
in a disjoint routing this gives only one possible extra unit of budget. -/
theorem count {q₀ : ℕ} (layers : List ℕ) (R : Finset ℕ) (D : ℕ)
    (hD : D ≠ 0) (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hbal : layers.prod * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * ∏ q ∈ R, q)
    (cost : ∀ A ∈ layers, ∀ T ⊆ R,
       A * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ) = ∏ q ∈ T, q → q₀ ∈ T) :
    layers.length ≤ Ω D + (if q₀∈R then 1 else 0) := by
  induction layers generalizing R D with
  | nil => simp
  | cons A tail ih =>
    obtain ⟨T,U,d,e,dis,cover,hde,hT,hU⟩ :=
      Core1594323Support.NinthRouting.split_support R hR (by simpa using hbal)
    have st : T ⊆ R := cover ▸ Finset.subset_union_left
    have su : U ⊆ R := cover ▸ Finset.subset_union_right
    have hd : d ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have he : e ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have rest := ih U e he (fun q hq => hR q (su hq)) hU
      (fun B hB V hV => cost B (by simp [hB]) V (hV.trans su))
    rw [←hde, ArithmeticFunction.cardFactors_mul hd he, List.length_cons]
    by_cases one : d=1
    · have mem := cost A (by simp) T st (by simpa [one] using hT)
      have absent : q₀∉U := Finset.disjoint_left.mp dis mem
      rw [if_neg absent] at rest
      rw [if_pos (st mem)]
      omega
    · have pos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1<d by omega)
      by_cases mem : q₀∈U
      · rw [if_pos mem] at rest
        rw [if_pos (su mem)]
        omega
      · rw [if_neg mem] at rest
        omega
end ScaleTwoAllocation
namespace ScaleTwoCore
open FixedCoreOddLayers Core1594323Support UniqueFactorizationMonoid
open scoped ArithmeticFunction.Omega

/-- Count the selected factors of 4ᵇ+1 after reserving the base factor 5 and
the odd core shifts. A single exceptional group can use simple prime 7. -/
theorem selected {b c C : ℕ} {S I : Finset ℕ} (ob : Odd b)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (bal : C*(4^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S)
    (indices : I⊆b.divisors.erase 1)
    (neutral : ∀ i∈I, ∀ T⊆S, 5∉T →
      ((Polynomial.cyclotomic i ℤ).eval (-4)).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T → 7∈T) :
    I.card ≤ Ω (c / c.gcd (5*C)) + (if 7∣c ∨ 7∣C then 0 else 1) := by
  classical
  let F (i:ℕ) := ((Polynomial.cyclotomic i ℤ).eval (-4)).natAbs
  let J := b.divisors \ I
  have inc : I ⊆ b.divisors := indices.trans (Finset.erase_subset _ _)
  have base : 1 ∈ J := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,ob.pos.ne'⟩,?_⟩
    intro hm
    exact (Finset.mem_erase.mp (indices hm)).1 rfl
  have f1 : F 1=5 := by norm_num [F,Polynomial.cyclotomic_one]
  let K := C * ∏ i∈J,F i
  have tK : 5*C ∣ K := by
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem F base
    refine ⟨u,?_⟩
    change C * (∏ i∈J,F i) = _
    rw [hu,f1]; ring
  have product : ∏ i∈b.divisors,F i=4^b+1 := OddCycloNormal.product_abs ob 4
  have bal2 : K*(∏ i ∈ I,F i)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S := by
    rw [←bal,←product]
    dsimp only [K,J]
    rw [mul_assoc C,Finset.prod_sdiff inc]
  obtain ⟨T,R,d,e,dis,cover,hde,et,er⟩ := NinthRouting.split_support S hS bal2
  have st : T⊆S := cover ▸ Finset.subset_union_left
  have sr : R⊆S := cover ▸ Finset.subset_union_right
  have he : e≠0 := fun h => hc (by simpa [h] using hde.symm)
  have hd : d∣c := ⟨e,hde.symm⟩
  have seed_dvd : 5*C ∣ d*(fun S : Finset ℕ => ∏ q∈S,q) T :=
    (tK.trans (dvd_mul_right K ((fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T))).trans (dvd_of_eq et)
  have used {p:ℕ} (pp : p.Prime) (div : p∣5*C) : p∉R := by
    intro hr
    rcases pp.dvd_mul.mp (div.trans seed_dvd) with dh|ph
    · exact outside p (sr hr) (dh.trans hd)
    · obtain ⟨q,hq,hqp⟩ := (pp.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp ph
      have eq := (Nat.prime_dvd_prime_iff_eq pp (hS q (st hq)).1).mp hqp
      exact Finset.disjoint_left.mp dis (eq ▸ hq) hr
  have no5 : 5∉R := used (by decide) (dvd_mul_right 5 C)
  let L := I.toList.map F
  have lp : L.prod=∏ i∈I,F i := I.prod_map_toList F
  have cnt := ScaleTwoAllocation.count (q₀:=7) L R e he (fun q hq => hS q (sr hq))
    (by simpa only [lp] using er)
    (by
      intro A hA V hV
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp hA
      subst A
      exact neutral i (Finset.mem_toList.mp hi) V (hV.trans sr) (fun h => no5 (hV h)))
  let g := c.gcd (5*C)
  have cp : g.Coprime ((fun S : Finset ℕ => ∏ q∈S,q) T) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
    ((hS q (st hq)).1.coprime_iff_not_dvd.mpr (fun z => outside q (st hq) (z.trans (Nat.gcd_dvd_left _ _)))).symm)
  have gd : g∣d := cp.dvd_of_dvd_mul_right ((Nat.gcd_dvd_right c (5*C)).trans seed_dvd)
  obtain ⟨f,hf⟩ := gd
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)
  have quo : c/g=f*e := by rw [←hde,hf,Nat.mul_assoc,Nat.mul_div_cancel_left _ gp]
  have fn : f≠0 := fun h => hc (by simpa [hf,h] using hde.symm)
  change I.card ≤ Ω (c/g)+_
  rw [quo,ArithmeticFunction.cardFactors_mul fn he]
  simp only [L,List.length_map,Finset.length_toList] at cnt
  by_cases cause : 7∣c ∨ 7∣C
  · have no7 : 7∉R := by
      rcases cause with cv|cc
      · exact fun h => outside 7 (sr h) cv
      · exact used (by decide) (cc.trans (dvd_mul_left C 5))
    rw [if_neg no7] at cnt
    rw [if_pos cause]
    omega
  · rw [if_neg cause]
    split at cnt <;> omega

/-- Squarefree divisors are exactly the divisors of the radical. -/
theorem radical_count {b : ℕ} (ob : Odd b) :
    ((radical b).divisors.erase 1).card = 2^b.primeFactors.card-1 := by
  rw [Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd _,radical_ne_zero⟩),
    OddCyclotomicSeeds.squarefree_card squarefree_radical radical_ne_zero,Nat.primeFactors_radical]

end ScaleTwoCore

namespace ScaleTwoCore
open Core1594323Support FixedCoreOddLayers UniqueFactorizationMonoid Polynomial
open scoped ArithmeticFunction.Omega

theorem squarefree_of_balance {b c C : ℕ} {S : Finset ℕ} (ob : Odd b)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (gainS : (∏ q∈S,(1+1/(q:ℚ)))<2)
    (bal : C*(4^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S)
    (cost : ∀ {d : ℕ}, Odd d → 1<d → Squarefree d → ∀ {T : Finset ℕ}, (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T →
      (∏ q∈T,(1+1/(q:ℚ)))<2 → 5∉T →
      ((cyclotomic d ℤ).eval (-4)).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T → 7∈T) :
    2^b.primeFactors.card-1 ≤ Ω (c/c.gcd (5*C)) + (if 7∣c ∨ 7∣C then 0 else 1) := by
  rw [←radical_count ob]
  have indices : (radical b).divisors.erase 1⊆b.divisors.erase 1 := by
    intro i hi
    obtain ⟨ne,me⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_erase.mpr ⟨ne,Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors me).trans radical_dvd_self,ob.pos.ne'⟩⟩
  apply selected ob hc hS outside bal indices
  intro d hd T hT h5 hbal
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
  have dr := Nat.dvd_of_mem_divisors mem
  have dvd : d∣b := dr.trans radical_dvd_self
  have od : Odd d := by obtain ⟨i,hi⟩ := dvd; exact (Nat.odd_mul.mp (hi ▸ ob)).1
  have gainT : (∏ q∈T,(1+1/(q:ℚ))) ≤ ∏ q∈S,(1+1/(q:ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hT (fun q h => (NinthRouting.gain_one_le q).trans' (by norm_num))
      (fun q _ _ => NinthRouting.gain_one_le q)
  exact cost od (by have := od.pos; omega) (squarefree_radical.squarefree_of_dvd dr)
    (fun q hq => hS q (hT hq)) (gainT.trans_lt gainS) h5 hbal

theorem squarefree_at_perfect {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ob : Odd b) (height : n.factorization 2=2*b)
    (cost : ∀ {d : ℕ}, Odd d → 1<d → Squarefree d → ∀ {T : Finset ℕ}, (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T →
      (∏ q∈T,(1+1/(q:ℚ)))<2 → 5∉T →
      ((cyclotomic d ℤ).eval (-4)).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T → 7∈T) :
    let c := (fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n
    let C := (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)
    2^b.primeFactors.card-1 ≤ Ω (c/c.gcd (5*C)) + (if 7∣c ∨ 7∣C then 0 else 1) := by
  obtain ⟨hc,_,S,_,hp,hb,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd ((fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n) at hc
  change ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n at hp
  change (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,q) S at hb
  have ha : 0<n.factorization 2 := by rw [height]; exact Nat.mul_pos (by decide) ob.pos
  obtain ⟨hS,hout,hB,hd⟩ := normalize ha hc hc.pos.ne' hp hb
  rw [height,pow_mul] at hd
  exact squarefree_of_balance ob hc.pos.ne' hS hout hB hd cost
end ScaleTwoCore

namespace ScaleTwoCore
open Core1594323Support FixedCoreOddLayers UniqueFactorizationMonoid Polynomial
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega

/-- The neutral group of every squarefree index, and of every index with an
even positive number of distinct primes, must contain seven. -/
theorem seven_at_index {d : ℕ} (od : Odd d) (gt : 1<d)
    (eligible : Squarefree d ∨ μ (radical d)=1)
    {T : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T) (gainT : (∏ q∈T,(1+1/(q:ℚ)))<2)
    (no5 : 5∉T) (bal : ((cyclotomic d ℤ).eval (-4)).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T) :
    7∈T := by
  let m := radical d
  let u := d/m
  have sq : Squarefree m := squarefree_radical
  have um : u*m=d := Nat.div_mul_cancel radical_dvd_self
  have m1 : 1< m := Nat.one_lt_radical_iff.mpr gt
  have om : Odd m := (Nat.odd_mul.mp (um ▸ od)).2
  have ou : Odd u := (Nat.odd_mul.mp (um ▸ od)).1
  have supp (p : ℕ) (pp : p.Prime) (pu : p∣u) : p∣m := by
    have hd := pu.trans (dvd_mul_right u m)
    rw [um] at hd
    have pm := Nat.mem_primeFactors.mpr ⟨pp,hd,od.pos.ne'⟩
    rw [←Nat.primeFactors_radical d] at pm
    exact Nat.dvd_of_mem_primeFactors pm
  let w := 1/(4:ℚ)^u
  let C := ∏ i∈m.divisors.erase 1,(1+w^i)^(μ (m/i))
  have wp : 0<w := by dsimp [w]; positivity
  have w4 : w≤1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤4) ou.pos
  have pos : 0<C := Finset.prod_pos fun i _ => zpow_pos (by positivity) _
  have normalized := OddCycloNormal.normalize_at (b:=4^u) om (by positivity)
  rw [←Finset.mul_prod_erase m.divisors
    (fun i => (1+(1/((4^u:ℕ):ℚ))^i)^(μ (m/i))) (Nat.mem_divisors.mpr ⟨one_dvd _,om.pos.ne'⟩)] at normalized
  have poly : ((cyclotomic d ℤ).eval (-4)).natAbs =
      ((cyclotomic m ℤ).eval (-((4^u:ℕ):ℤ))).natAbs := by
    rw [←um,←OddCycloNormal.expand_supported ou.pos.ne' supp,expand_eval,ou.neg_pow]
    push_cast
    rfl
  simp only [Nat.cast_pow,Nat.cast_ofNat,pow_one,Nat.div_one] at normalized
  change _ = ((4:ℚ)^u)^m.totient*((1+w)^(μ m)*C) at normalized
  simp only [Nat.cast_pow,Nat.cast_ofNat] at poly
  rw [←poly] at normalized
  let P := (2*u*m.totient : ℕ)
  have power : ((4:ℚ)^u)^m.totient=(2:ℚ)^((P:ℕ):ℤ) := by
    rw [zpow_natCast]
    dsimp [P]
    rw [pow_mul,pow_mul]
    norm_num
  rw [power] at normalized
  have bal' : ((cyclotomic d ℤ).eval (-4)).natAbs*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q := by
    simpa only [Nat.add_comm 1] using bal
  have cap := fun h7 => (ScaleTwoNoFiveSeven.gain_lt hp no5 h7 bal').le
  apply ScaleTwoSeven.seven_of_normalized hp no5 bal' normalized gainT cap
  have bounds := FixedCoreMobiusFour.windows wp w4 m1 om sq
  change (μ m=1 → 1<(1+w)*C ∧ (1+w)*C<1+w) ∧
    (μ m= -1 → 1/2<C/(1+w) ∧ C/(1+w)<1 ∧
      1+11*w/12≤(1+w)/C ∧ (1+w)/C<1+w) at bounds
  rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq) with h|h
  · left
    rw [h,zpow_one]
    exact ⟨(bounds.1 h).1,(bounds.1 h).2.trans_le (by linarith)⟩
  · right
    have sd : Squarefree d := eligible.resolve_right
      (fun y => by change μ m=1 at y; rw [h] at y; norm_num at y)
    have md : m=d := Nat.dvd_antisymm radical_dvd_self (sd.isRadical.dvd_radical od.pos.ne')
    have hu : u=1 := by dsimp only [u]; rw [md,Nat.div_self od.pos]
    have wval : w=1/4 := by simp [w,hu]
    rw [h,zpow_neg_one]
    have eq : 1/((1+w)⁻¹*C)=(1+w)/C := by field_simp
    rw [eq]
    have bnd := bounds.2 h
    refine ⟨by positivity,?_,?_⟩ <;> rw [wval] at * <;> linarith [bnd.2.2.1,bnd.2.2.2]

end ScaleTwoCore

namespace ScaleTwoCore
open Core1594323Support FixedCoreOddLayers UniqueFactorizationMonoid Polynomial
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega

open Classical in
/-- This form also counts nonsquarefree divisors with evenly many distinct
prime factors, increasing the bound's left side when b has repeated primes. -/
theorem count_from_balance {b c C : ℕ} {S : Finset ℕ} (ob : Odd b)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (gainS : (∏ q∈S,(1+1/(q:ℚ)))<2)
    (bal : C*(4^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    ((b.divisors.erase 1).filter (fun d => Squarefree d ∨ μ (radical d)=1)).card ≤
    Ω (c/c.gcd (5*C)) + (if 7∣c ∨ 7∣C then 0 else 1) := by
  apply selected ob hc hS outside bal (Finset.filter_subset _ _)
  intro d hd T hT no5 eq
  obtain ⟨mem,scope⟩ := Finset.mem_filter.mp hd
  obtain ⟨ne,dv⟩ := Finset.mem_erase.mp mem
  have od : Odd d := by
    obtain ⟨k,h⟩ := Nat.dvd_of_mem_divisors dv
    exact (Nat.odd_mul.mp (h ▸ ob)).1
  apply seven_at_index od (by have := od.pos; omega) scope (fun q hq => hS q (hT hq)) _ no5 eq
  apply lt_of_le_of_lt _ gainS
  exact Finset.prod_le_prod_of_subset_of_one_le hT
    (fun q _ => (NinthRouting.gain_one_le q).trans' (by norm_num)) (fun q _ _ => NinthRouting.gain_one_le q)

open Classical in
/-- The scale-two count for the odd powerful core of an actual unitary-perfect
integer. Only a single neutral group can use 7 and the initial seed also reserves
7 whenever it divides the odd part of the core's unitary sum. -/
theorem count_at_perfect {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ob : Odd b) (height : n.factorization 2=2*b) :
    let c := (fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n
    let C := (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)
    ((b.divisors.erase 1).filter (fun d => Squarefree d ∨ μ (radical d)=1)).card ≤
    Ω (c/c.gcd (5*C)) + (if 7∣c ∨ 7∣C then 0 else 1) := by
  obtain ⟨hc,_,S,_,hp,hb,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd ((fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n) at hc
  change ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n at hp
  change (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,q) S at hb
  have ha : 0<n.factorization 2 := by rw [height]; exact Nat.mul_pos (by decide) ob.pos
  obtain ⟨hS,hout,hB,hd⟩ := normalize ha hc hc.pos.ne' hp hb
  rw [height,pow_mul] at hd
  exact count_from_balance ob hc.pos.ne' hS hout hB hd

/-- All nontrivial squarefree divisors are included, giving the closed form
2^ω(b)−1 on the left. The indicator can equal one at the known solution 87360. -/
theorem squarefree_count_at_perfect {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ob : Odd b) (height : n.factorization 2=2*b) :
    let c := (fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n
    let C := (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)
    2^b.primeFactors.card-1 ≤ Ω (c/c.gcd (5*C)) + (if 7∣c ∨ 7∣C then 0 else 1) :=
  squarefree_at_perfect hn ob height
    (fun {d} od gt sq {T} hp gainT no5 bal => seven_at_index od gt (Or.inl sq) hp gainT no5 bal)
end ScaleTwoCore

namespace ScaleTwoFirstRoot
open Core1594323Support

/-- A neutral gain of the size required by an odd-parity cyclotomic index
forces the very first Mersenne root above the even power-of-two cutoff. -/
theorem first_root {T : Finset ℕ} {A k : ℕ} (ek : Even k) (k2 : 2≤k)
    (hp : ∀ q∈T, q.Prime ∧ q≠2)
    (bal : A*(∏ q∈T,ordCompl[2](q+1))=∏ q∈T,q)
    (lo : 1+11/(12*(2:ℚ)^k) ≤ ∏q∈T,(1+1/(q:ℚ)))
    (hi : (∏q∈T,(1+1/(q:ℚ))) < 1+1/(2:ℚ)^k) :
    2^(k+1)-1∈T := by
  classical
  let G := ∏q∈T,(1+1/(q:ℚ))
  let x := (2:ℚ)^k
  change 1+11/(12*x)≤G at lo
  change G<1+1/x at hi
  have four : (4:ℚ)≤x := (show (2:ℚ)^2≤2^k from pow_le_pow_right₀ (by norm_num) k2)
  have xp : 0<x := by linarith
  have g1 : 1<G := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) lo
  have nonempty : T.Nonempty := by
    by_contra h
    have emp : T=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [G,emp] at g1
  let r := T.min' nonempty
  have hr : r∈T := T.min'_mem nonempty
  have ltq {q : ℕ} (hq : q∈T) : 2^k<q := by
    have per := Finset.one_le_prod (s:=T.erase q) (fun z _ => NinthRouting.gain_one_le z)
    have gq : 1+1/(q:ℚ)≤G := by
      dsimp only [G]
      rw [←Finset.mul_prod_erase T (fun z : ℕ => 1+1/(z:ℚ)) hq]
      exact le_mul_of_one_le_right (by positivity) per
    have qpos : 0<(q:ℚ) := by exact_mod_cast (hp q hq).1.pos
    have w := (div_lt_div_iff₀ qpos xp).mp (show 1/(q:ℚ)<1/x by linarith)
    have v : (2:ℚ)^k<(q:ℚ) := by change x<_; linarith
    exact_mod_cast v
  have no3 : 3∉T := by
    intro hm
    have := ltq hm
    have b := Nat.pow_le_pow_right (by decide : 0<2) k2
    omega
  have cap : (∏q∈T,ordCompl[2](q+1))∣1*(∏q∈T,q) := by
    rw [one_mul,←bal]; exact dvd_mul_left _ _
  have root : ∀ q∈T,¬q∣r+1 := by
    intro q hq dv
    have le := Nat.le_of_dvd (by omega : 0<r+1) dv
    have min := T.min'_le q hq
    have qr := (hp q hq).1
    have rr := (hp r hr).1
    have neq := (hp r hr).2
    have qne := (hp q hq).2
    have l := qr.two_le
    have b := rr.odd_of_ne_two neq
    rcases (show q=r ∨ q=r+1 by omega) with e|e
    · subst q
      have w : r∣1 := by simpa using Nat.dvd_sub dv (dvd_refl r)
      exact rr.ne_one (Nat.dvd_one.mp w)
    · have oq := qr.odd_of_ne_two qne
      have := Nat.odd_iff.mp b
      have := Nat.odd_iff.mp oq
      omega
  obtain ⟨_,hodd,form⟩ := Core19181Capacity.root_form cap hp hr root
  let j := (r+1).factorization 2
  have peq : r+1=2^j := by simpa only [Nat.dvd_one.mp hodd,mul_one] using form
  have kj : k<j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    have := ltq hr
    omega
  by_contra absent
  have ge : k+1<j := by
    by_contra! h
    have e : j=k+1 := by omega
    have mr : 2^(k+1)-1=r := by rw [←e,←peq]; omega
    exact absent (mr ▸ hr)
  have m : mersenne j=r := by unfold mersenne; omega
  have jp := Nat.Prime.of_mersenne (m ▸ (hp r hr).1)
  have jo := jp.odd_of_ne_two (by omega)
  have ko : Odd (k+1) := ek.add_odd (by decide : Odd 1)
  have farther : k+3≤j := by have := Nat.odd_iff.mp ko; have := Nat.odd_iff.mp jo; omega
  have rootpow : 2^(k+1)<r := by
    have b:= Nat.pow_le_pow_right (by decide : 0<2) farther
    rw [show k+3=k+1+2 by omega,pow_add] at b
    have z : 0<(2:ℕ)^(k+1) := by positivity
    omega
  have ha := OddNormalizedPaths.reciprocal_window hp no3 ko
    (fun q hq => lt_of_lt_of_le rootpow (T.min'_le q hq)) bal
  change 1-1/G ≤ 2/(3*(2:ℚ)^(k+1)) at ha
  rw [pow_succ] at ha
  change 1-1/G≤2/(3*(x*2)) at ha
  have upper := (le_div_iff₀ (by linarith : 0<G)).mp
    (show 1-2/(3*(x*2))≤1/G by linarith)
  field_simp [xp.ne'] at upper lo
  nlinarith [mul_nonneg (sub_nonneg.mpr four) (show 0≤G-1 by linarith)]
end ScaleTwoFirstRoot

namespace ScaleTwoAllocation
open scoped ArithmeticFunction.Omega

/-- A fixed finite set of distinguished simple primes acts as an extra
budget. Each one can occur in at most one neutral group. -/
theorem finite_budget (credits : Finset ℕ) (layers : List ℕ) (R : Finset ℕ) (D : ℕ)
    (hD : D ≠ 0) (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hbal : layers.prod * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * ∏ q ∈ R, q)
    (cost : ∀ A ∈ layers, ∀ T ⊆ R,
       A * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ) = ∏ q ∈ T, q → ∃ q∈credits,q∈T) :
    layers.length ≤ Ω D + (credits ∩ R).card := by
  classical
  induction layers generalizing R D with
  | nil => simp
  | cons A tail ih =>
    obtain ⟨T,U,d,e,dis,cover,hde,hT,hU⟩ :=
      Core1594323Support.NinthRouting.split_support R hR (by simpa using hbal)
    have st : T ⊆ R := cover ▸ Finset.subset_union_left
    have su : U ⊆ R := cover ▸ Finset.subset_union_right
    have hd : d ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have he : e ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have rest := ih U e he (fun q hq => hR q (su hq)) hU
      (fun B hB V hV => cost B (by simp [hB]) V (hV.trans su))
    rw [←hde, ArithmeticFunction.cardFactors_mul hd he, List.length_cons]
    have sub : credits ∩ U ⊆ credits ∩ R := Finset.inter_subset_inter_left su
    by_cases one : d=1
    · obtain ⟨q,marked,here⟩ := cost A (by simp) T st (by simpa [one] using hT)
      have diff : credits ∩ U ⊂ credits ∩ R := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
        intro eq
        have mem : q∈credits ∩ U := eq ▸ Finset.mem_inter.mpr ⟨marked,st here⟩
        exact Finset.disjoint_left.mp dis here (Finset.mem_inter.mp mem).2⟩
      have lt := Finset.card_lt_card diff
      omega
    · have pos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1<d by omega)
      have le := Finset.card_le_card sub
      omega
end ScaleTwoAllocation

namespace ScaleTwoCore
open Core1594323Support FixedCoreOddLayers UniqueFactorizationMonoid Polynomial
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega

theorem seven_or_root {d : ℕ} (od : Odd d) (gt : 1<d)
    {T : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T) (gainT : (∏ q∈T,(1+1/(q:ℚ)))<2)
    (no5 : 5∉T) (bal : ((cyclotomic d ℤ).eval (-4)).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T) :
    7∈T ∨ (1<d/radical d ∧ 2^(2*(d/radical d)+1)-1∈T) := by
  by_cases el : Squarefree d ∨ μ (radical d)=1
  · exact Or.inl (seven_at_index od gt el hp gainT no5 bal)
  let m := radical d
  let u := d/m
  have sq : Squarefree m := squarefree_radical
  have um : u*m=d := Nat.div_mul_cancel radical_dvd_self
  have m1 : 1< m := Nat.one_lt_radical_iff.mpr gt
  have om : Odd m := (Nat.odd_mul.mp (um ▸ od)).2
  have ou : Odd u := (Nat.odd_mul.mp (um ▸ od)).1
  have supp (p : ℕ) (pp : p.Prime) (pu : p∣u) : p∣m := by
    have hd := pu.trans (dvd_mul_right u m)
    rw [um] at hd
    have pm := Nat.mem_primeFactors.mpr ⟨pp,hd,od.pos.ne'⟩
    rw [←Nat.primeFactors_radical d] at pm
    exact Nat.dvd_of_mem_primeFactors pm
  let w := 1/(4:ℚ)^u
  let C := ∏ i∈m.divisors.erase 1,(1+w^i)^(μ (m/i))
  have wp : 0<w := by dsimp [w]; positivity
  have w4 : w≤1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤4) ou.pos
  have pos : 0<C := Finset.prod_pos fun i _ => zpow_pos (by positivity) _
  have normalized := OddCycloNormal.normalize_at (b:=4^u) om (by positivity)
  rw [←Finset.mul_prod_erase m.divisors
    (fun i => (1+(1/((4^u:ℕ):ℚ))^i)^(μ (m/i))) (Nat.mem_divisors.mpr ⟨one_dvd _,om.pos.ne'⟩)] at normalized
  have poly : ((cyclotomic d ℤ).eval (-4)).natAbs =
      ((cyclotomic m ℤ).eval (-((4^u:ℕ):ℤ))).natAbs := by
    rw [←um,←OddCycloNormal.expand_supported ou.pos.ne' supp,expand_eval,ou.neg_pow]
    push_cast
    rfl
  simp only [Nat.cast_pow,Nat.cast_ofNat,pow_one,Nat.div_one] at normalized
  change _ = ((4:ℚ)^u)^m.totient*((1+w)^(μ m)*C) at normalized
  simp only [Nat.cast_pow,Nat.cast_ofNat] at poly
  rw [←poly] at normalized
  let P := (2*u*m.totient : ℕ)
  have power : ((4:ℚ)^u)^m.totient=(2:ℚ)^((P:ℕ):ℤ) := by
    rw [zpow_natCast]
    dsimp [P]
    rw [pow_mul,pow_mul]
    norm_num
  rw [power] at normalized
  have bal' : ((cyclotomic d ℤ).eval (-4)).natAbs*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q := by
    simpa only [Nat.add_comm 1] using bal

  have neg : μ m= -1 := (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq)).resolve_left
    (fun h => el (Or.inr h))
  have notone : u≠1 := by intro e; apply el; left; simpa [←um,e] using sq
  have bound := (FixedCoreMobiusFour.windows wp w4 m1 om sq).2 neg
  change 1/2<C/(1+w) ∧ C/(1+w)<1 ∧ 1+11*w/12≤(1+w)/C ∧ (1+w)/C<1+w at bound
  let G := ∏q∈T,(1+1/(q:ℚ))
  have g1 : 1≤G := Finset.one_le_prod fun q _ => NinthRouting.gain_one_le q
  have gp : 0<G := by linarith
  rw [neg,zpow_neg_one] at normalized
  obtain ⟨k,hk⟩ := OddNormalizedPaths.normalized_dyadic hp bal' normalized
  have ratio : (1+w)⁻¹*C=C/(1+w) := by ring
  rw [ratio] at hk
  change (C/(1+w))*G=(2:ℚ)^k at hk
  have vg : C/(1+w)*G=1 := OddNormalizedPaths.dyadic_between hk
    (bound.1.trans_le (le_mul_of_one_le_right (by positivity) g1))
    ((mul_lt_mul_of_pos_right bound.2.1 gp).trans (by simpa only [one_mul] using gainT))
  have gg : G=(1+w)/C := by
    apply (eq_div_iff pos.ne').mpr
    field_simp at vg
    linarith [vg]
  have k2 : 2≤2*u := by have := ou.pos; omega
  have scale : w=1/(2:ℚ)^(2*u) := by dsimp [w]; rw [pow_mul]; norm_num
  right
  refine ⟨by change 1<u; have := ou.pos; omega, ?_⟩
  apply ScaleTwoFirstRoot.first_root (even_two.mul_right _) k2 hp bal'
  · change _ ≤ G
    calc 1+11/(12*(2:ℚ)^(2*u))=1+11*w/12 := by rw [scale]; ring
         _ ≤ G := by rw [gg]; exact bound.2.2.1
  · change G < _
    rw [gg,←scale]
    exact bound.2.2.2
end ScaleTwoCore

namespace ScaleTwoCore
open FixedCoreOddLayers Core1594323Support UniqueFactorizationMonoid
open scoped ArithmeticFunction.Omega

/-- Count the selected factors of 4ᵇ+1 after reserving the base factor 5 and
the odd core shifts. A single exceptional group can use simple prime 7. -/
theorem selected_credits {b c C : ℕ} {S I : Finset ℕ} (credits : Finset ℕ) (ob : Odd b)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (bal : C*(4^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S)
    (indices : I⊆b.divisors.erase 1)
    (neutral : ∀ i∈I, ∀ T⊆S, 5∉T →
      ((Polynomial.cyclotomic i ℤ).eval (-4)).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T → ∃ q∈credits,q∈T) :
    I.card ≤ Ω (c / c.gcd (5*C)) + (credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣5*C)).card := by
  classical
  let F (i:ℕ) := ((Polynomial.cyclotomic i ℤ).eval (-4)).natAbs
  let J := b.divisors \ I
  have inc : I ⊆ b.divisors := indices.trans (Finset.erase_subset _ _)
  have base : 1 ∈ J := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,ob.pos.ne'⟩,?_⟩
    intro hm
    exact (Finset.mem_erase.mp (indices hm)).1 rfl
  have f1 : F 1=5 := by norm_num [F,Polynomial.cyclotomic_one]
  let K := C * ∏ i∈J,F i
  have tK : 5*C ∣ K := by
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem F base
    refine ⟨u,?_⟩
    change C * (∏ i∈J,F i) = _
    rw [hu,f1]; ring
  have product : ∏ i∈b.divisors,F i=4^b+1 := OddCycloNormal.product_abs ob 4
  have bal2 : K*(∏ i ∈ I,F i)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S := by
    rw [←bal,←product]
    dsimp only [K,J]
    rw [mul_assoc C,Finset.prod_sdiff inc]
  obtain ⟨T,R,d,e,dis,cover,hde,et,er⟩ := NinthRouting.split_support S hS bal2
  have st : T⊆S := cover ▸ Finset.subset_union_left
  have sr : R⊆S := cover ▸ Finset.subset_union_right
  have he : e≠0 := fun h => hc (by simpa [h] using hde.symm)
  have hd : d∣c := ⟨e,hde.symm⟩
  have seed_dvd : 5*C ∣ d*(fun S : Finset ℕ => ∏ q∈S,q) T :=
    (tK.trans (dvd_mul_right K ((fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T))).trans (dvd_of_eq et)
  have used {p:ℕ} (pp : p.Prime) (div : p∣5*C) : p∉R := by
    intro hr
    rcases pp.dvd_mul.mp (div.trans seed_dvd) with dh|ph
    · exact outside p (sr hr) (dh.trans hd)
    · obtain ⟨q,hq,hqp⟩ := (pp.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp ph
      have eq := (Nat.prime_dvd_prime_iff_eq pp (hS q (st hq)).1).mp hqp
      exact Finset.disjoint_left.mp dis (eq ▸ hq) hr
  have no5 : 5∉R := used (by decide) (dvd_mul_right 5 C)
  let L := I.toList.map F
  have lp : L.prod=∏ i∈I,F i := I.prod_map_toList F
  have cnt := ScaleTwoAllocation.finite_budget credits L R e he (fun q hq => hS q (sr hq))
    (by simpa only [lp] using er)
    (by
      intro A hA V hV
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp hA
      subst A
      exact neutral i (Finset.mem_toList.mp hi) V (hV.trans sr) (fun h => no5 (hV h)))
  let g := c.gcd (5*C)
  have cp : g.Coprime ((fun S : Finset ℕ => ∏ q∈S,q) T) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
    ((hS q (st hq)).1.coprime_iff_not_dvd.mpr (fun z => outside q (st hq) (z.trans (Nat.gcd_dvd_left _ _)))).symm)
  have gd : g∣d := cp.dvd_of_dvd_mul_right ((Nat.gcd_dvd_right c (5*C)).trans seed_dvd)
  obtain ⟨f,hf⟩ := gd
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)
  have quo : c/g=f*e := by rw [←hde,hf,Nat.mul_assoc,Nat.mul_div_cancel_left _ gp]
  have fn : f≠0 := fun h => hc (by simpa [hf,h] using hde.symm)
  change I.card ≤ Ω (c/g)+_
  rw [quo,ArithmeticFunction.cardFactors_mul fn he]
  simp only [L,List.length_map,Finset.length_toList] at cnt
  have sub : credits ∩ R ⊆ credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣5*C) := by
    intro q hq
    obtain ⟨cr,qr⟩ := Finset.mem_inter.mp hq
    have pp := (hS q (sr qr)).1
    exact Finset.mem_filter.mpr ⟨cr,pp,outside q (sr qr),fun h => used pp h qr⟩
  have le := Finset.card_le_card sub
  omega

open Classical in
/-- Bound the full divisor count at scale two. The only extra primes are
7 and the first Mersenne roots for later odd-parity divisor indices.
Every listed prime is counted just once even when multiple indices give it. -/
theorem all_from_balance {b c C : ℕ} {S : Finset ℕ} (ob : Odd b)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (gainS : (∏ q∈S,(1+1/(q:ℚ)))<2)
    (bal : C*(4^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    let indices := b.divisors.erase 1
    let later := indices.filter (fun d => ¬Squarefree d ∧ ArithmeticFunction.moebius (radical d)= -1)
    let credits := insert 7 (later.image (fun d => 2^(2*(d/radical d)+1)-1))
    b.divisors.card-1 ≤ Ω (c/c.gcd (5*C)) +
      (credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣5*C)).card := by
  classical
  intro indices later credits
  rw [←Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd b,ob.pos.ne'⟩)]
  apply selected_credits credits ob hc hS outside bal (by rfl)
  intro d hd T hT no5 eq
  have od : Odd d := by
    obtain ⟨j,h⟩ := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
    exact (Nat.odd_mul.mp (h ▸ ob)).1
  have gt : 1<d := by have := (Finset.mem_erase.mp hd).1; have := od.pos; omega
  have hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T := fun q hq => hS q (hT hq)
  have gainT : (∏ q∈T,(1+1/(q:ℚ)))<2 := lt_of_le_of_lt
    (Finset.prod_le_prod_of_subset_of_one_le hT (fun q _ => (NinthRouting.gain_one_le q).trans' (by norm_num)) (fun q _ _ => NinthRouting.gain_one_le q)) gainS
  have seven (h : 7∈T) : ∃ q∈credits,q∈T := ⟨7,Finset.mem_insert_self _ _,h⟩
  by_cases ok : Squarefree d ∨ ArithmeticFunction.moebius (radical d)=1
  · exact seven (seven_at_index od gt ok hp gainT no5 eq)
  · rcases seven_or_root od gt hp gainT no5 eq with h|⟨_,h⟩
    · exact seven h
    · have neg := (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
          (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr (squarefree_radical (a:=d)))).resolve_left
          (fun e => ok (Or.inr e))
      have dm : d∈later := Finset.mem_filter.mpr ⟨hd,fun s => ok (Or.inl s),neg⟩
      exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ dm),h⟩
open Classical in
/-- A necessary bound for the entire divisor count of an odd multiplier at
binary scale two, including its higher prime powers. -/
theorem all_at_perfect {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ob : Odd b)
    (height : n.factorization 2=2*b) :
    let c := (fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n
    let C := (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)
    let indices := b.divisors.erase 1
    let later := indices.filter (fun d => ¬Squarefree d ∧ ArithmeticFunction.moebius (radical d)= -1)
    let credits := insert 7 (later.image (fun d => 2^(2*(d/radical d)+1)-1))
    b.divisors.card-1 ≤ Ω (c/c.gcd (5*C)) +
      (credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣5*C)).card := by
  obtain ⟨hc,_,S,_,hp,hb,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd ((fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n) at hc
  change ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n at hp
  change (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,q) S at hb
  have ha : 0<n.factorization 2 := by rw [height]; exact Nat.mul_pos (by decide) ob.pos
  obtain ⟨hS,hout,hB,hd⟩ := normalize ha hc hc.pos.ne' hp hb
  rw [height,pow_mul] at hd
  exact all_from_balance ob hc.pos.ne' hS hout hB hd
end ScaleTwoCore


/- Repeated prime divisors at scale two and the resulting composite Mersenne roots. -/

namespace ScaleTwoRepeated

open UniqueFactorizationMonoid

/-- If every repeated prime of b is 1 modulo 3, then any nonsquarefree divisor
has a radical quotient 1 modulo 3 and gives a composite Mersenne root. -/
theorem later_composite {b d : ℕ} (ob : Odd b)
    (repeats : ∀ p : ℕ, p.Prime → p^2 ∣ b → p%3=1)
    (db : d ∣ b) (ns : ¬ Squarefree d) :
    let u := d / radical d
    1<u ∧ u%3=1 ∧ ¬(2*u+1).Prime ∧ ¬(2^(2*u+1)-1).Prime := by
  let u := d / radical d
  have split : u * radical d = d := Nat.div_mul_cancel radical_dvd_self
  have od : Odd d := ob.of_dvd_nat db
  have ou : Odd u := (Nat.odd_mul.mp (split ▸ od)).1
  have u1 : u ≠ 1 := by
    intro e
    apply ns
    have eq : radical d = d := by simpa only [e,one_mul] using split
    exact eq ▸ squarefree_radical
  have gt : 1<u := by have := ou.pos; omega
  have residue : u ≡ 1 [MOD 3] := by
    rw [←Nat.prod_primeFactorsList ou.pos.ne']
    apply Nat.ModEq.listProd_one
    intro p hp
    obtain ⟨pp,pu⟩ := (Nat.mem_primeFactorsList ou.pos.ne').mp hp
    have pd : p ∣ d := split ▸ pu.trans (dvd_mul_right u _)
    have pr : p ∣ radical d := (dvd_radical_iff_of_irreducible pp od.pos.ne').mpr pd
    have pb : p^2 ∣ b := by rw [pow_two]; exact (split ▸ Nat.mul_dvd_mul pu pr).trans db
    exact repeats p pp pb
  have ur : u%3=1 := residue
  have three : 3 ∣ 2*u+1 := by omega
  have ne : ¬(2*u+1).Prime := fun h => by
    have := h.eq_one_or_self_of_dvd 3 three
    omega
  exact ⟨gt,ur,ne,fun h => ne (Nat.prime_of_pow_sub_one_prime (by omega) h).2⟩

/-- Filtering candidate root credits by primality leaves exactly the singleton
7 when the core and its odd supply leave that prime available. -/
theorem root_credit_count {b c C : ℕ} {I : Finset ℕ} (ob : Odd b)
    (repeats : ∀ p : ℕ, p.Prime → p^2 ∣ b → p%3=1)
    (indices : ∀ d ∈ I, d ∣ b ∧ ¬ Squarefree d) :
    ((insert 7 (I.image fun d => 2^(2*(d/radical d)+1)-1)).filter
      (fun q => q.Prime ∧ ¬q ∣ c ∧ ¬q ∣ 5*C)).card = if 7 ∣ c*C then 0 else 1 := by
  classical
  let pred (q : ℕ) := q.Prime ∧ ¬q ∣ c ∧ ¬q ∣ 5*C
  let root (d : ℕ) := 2^(2*(d/radical d)+1)-1
  have no_root : ∀ d∈I, ¬(root d).Prime := fun d hd =>
    (later_composite ob repeats (indices d hd).1 (indices d hd).2).2.2.2
  have eq : (insert 7 (I.image root)).filter pred = ({7}:Finset ℕ).filter pred := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h7|hr,hp⟩
      · exact ⟨h7,hp⟩
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hr
        exact (no_root d hd hp.1).elim
    · rintro ⟨h7,hp⟩; exact ⟨Or.inl h7,hp⟩
  change ((insert 7 (I.image root)).filter pred).card = _
  rw [eq]
  have p7 : Nat.Prime 7 := by decide
  have n75 : ¬7 ∣ 5 := by decide
  rw [Finset.filter_singleton]
  by_cases h : 7 ∣ c*C
  · have absent : ¬pred 7 := fun hp => ((p7.dvd_mul.mp h).elim hp.2.1
        (fun hC => hp.2.2 (hC.trans (dvd_mul_left _ _))))
    simp [h,absent]
  · have ok : pred 7 := ⟨p7,fun z => h (z.trans (dvd_mul_right _ _)),
        fun z => h (((p7.dvd_mul.mp z).resolve_left n75).trans (dvd_mul_left _ _))⟩
    simp [h,ok]

end ScaleTwoRepeated


namespace ScaleTwoCore
open FixedCoreOddLayers Core1594323Support UniqueFactorizationMonoid
open scoped ArithmeticFunction.Omega

open Classical in
/-- If every prime repeated in the odd half of the binary exponent is 1 modulo
3, the only possible credit for a neutral divisor index is the simple prime 7. -/
theorem repeated_count_from_balance {b c C : ℕ} {S : Finset ℕ} (ob : Odd b)
    (repeats : ∀ p : ℕ, p.Prime → p^2 ∣ b → p%3=1)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (gainS : (∏ q∈S,(1+1/(q:ℚ)))<2)
    (bal : C*(4^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    b.divisors.card-1 ≤ Ω (c/c.gcd (5*C)) + (if 7∣c*C then 0 else 1) := by
  let I := (b.divisors.erase 1).filter fun d =>
    ¬Squarefree d ∧ ArithmeticFunction.moebius (radical d)= -1
  have indices : ∀ d∈I, d∣b ∧ ¬Squarefree d := by
    intro d hd
    obtain ⟨mem,ns,_⟩ := Finset.mem_filter.mp hd
    exact ⟨Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase mem),ns⟩
  have cost := ScaleTwoRepeated.root_credit_count (c:=c) (C:=C) ob repeats indices
  exact (all_from_balance ob hc hS outside gainS bal).trans_eq
    (congrArg (fun k => Ω (c/c.gcd (5*C))+k) cost)

/-- Full divisor count in the scale-two branch of a unitary-perfect number
when every squared prime divisor of the odd half-exponent is 1 modulo 3. -/
theorem repeated_count_at_perfect {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ob : Odd b) (height : n.factorization 2=2*b)
    (repeats : ∀ p : ℕ, p.Prime → p^2 ∣ b → p%3=1) :
    let c := (fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n
    let C := (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)
    b.divisors.card-1 ≤ Ω (c/c.gcd (5*C)) + (if 7∣c*C then 0 else 1) := by
  obtain ⟨hc,_,S,_,hp,hb,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd ((fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n) at hc
  change ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n at hp
  change (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,q) S at hb
  have ha : 0<n.factorization 2 := by rw [height]; exact Nat.mul_pos (by decide) ob.pos
  obtain ⟨hS,hout,hB,hd⟩ := normalize ha hc hc.pos.ne' hp hb
  rw [height,pow_mul] at hd
  exact repeated_count_from_balance ob repeats hc.pos.ne' hS hout hB hd

end ScaleTwoCore

namespace HeightTwoNeutralCost
open Core1594323Support
/-- Assign each summand to one member of a finite budget. The assignment
may depend on the member whose cost is being bounded. -/
theorem charge_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (D : Finset β) (cost : α → ℚ) (budget : β → ℚ)
    (uses : α → β → Prop) (nonneg : ∀p∈D,0≤budget p)
    (unique : ∀i∈I,∀j∈I,∀p∈D,uses i p → uses j p → i=j)
    (charge : ∀i∈I,∃p∈D,uses i p ∧ cost i≤budget p) :
    ∑i∈I,cost i ≤ ∑p∈D,budget p := by
  classical
  induction I using Finset.induction_on generalizing D with
  | empty => simpa using Finset.sum_nonneg nonneg
  | @insert i I mem ih =>
    obtain ⟨p,hp,hi,hc⟩ := charge i (Finset.mem_insert_self _ _)
    have others (j : α) (hj : j∈I) : ∃q∈D.erase p,uses j q ∧ cost j≤budget q := by
      obtain ⟨q,hq,hj',hb⟩ := charge j (Finset.mem_insert_of_mem hj)
      have hn : q≠p := by
        rintro rfl
        have eq := unique i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) q hq hi hj'
        exact mem (eq.symm ▸ hj)
      exact ⟨q,Finset.mem_erase.mpr ⟨hn,hq⟩,hj',hb⟩
    have rest := ih (D.erase p) (fun q h => nonneg q (Finset.mem_of_mem_erase h))
      (fun j hj k hk q hq => unique j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
        q (Finset.mem_of_mem_erase hq)) others
    rw [Finset.sum_insert mem,←Finset.add_sum_erase D budget hp]
    exact add_le_add hc rest

/-- Splitting a prefix need only account for its reciprocal losses and the
remaining roots. Prefix and donor weights carry their own finite witnesses. -/
theorem total_loss {T P : Finset ℕ} (pref donors : Finset (ℕ×ℚ)) {y : ℕ}
    (hp : ∀p∈T,p.Prime ∧ p≠2) (sub : P⊆T)
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (hpre : ∀p∈P,∃v∈pref,v.1=p ∧ 1/((p:ℚ)+1)≤v.2)
    (hprepos : ∀v∈pref,0≤v.2) (hpos : ∀v∈donors,0≤v.2)
    (hdon : ∀v∈donors,v.1∈T) (hy : 0<y)
    (shape : ∀q∈T\P,(∀r∈T\P,¬r∣q+1) →
      (y≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k) ∨
      ∃v∈donors,v.1∣q+1 ∧ 2/((q:ℚ)+1)≤v.2) :
    1 - 1/(∏q∈T,(1+1/(q:ℚ))) ≤ (∑v∈pref,v.2)+(∑v∈donors,v.2)+8/(3*(y:ℚ)) := by
  classical
  let R := T\P
  let L := R.filter fun q => ∀r∈R,¬r∣q+1
  let pure (q : ℕ) := y≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k
  have actual {p : ℕ} (m : p∈R) : p∈T := (Finset.mem_sdiff.mp m).1
  have sparse := OddNormalizedPaths.pure_tail (L.filter pure) y hy
    (fun _ m => (Finset.mem_filter.mp m).2.1) (fun _ m => (Finset.mem_filter.mp m).2.2)
  have mixed : ∑q∈L.filter (fun q => ¬pure q),2/((q:ℚ)+1) ≤ ∑v∈donors,v.2 := by
    apply charge_sum _ _ _ _ (fun q v => v.1∣q+1) hpos
    · intro i hi j hj v hv
      exact uniq v.1 (hdon v hv) i (actual (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
        j (actual (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
    · intro i hi
      obtain ⟨m,hnot⟩ := Finset.mem_filter.mp hi
      obtain ⟨mi,hr⟩ := Finset.mem_filter.mp m
      exact (shape i mi hr).resolve_left hnot
  have rootloss : ∑q∈L,2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) + ∑v∈donors,v.2 := by
    rw [←Finset.sum_filter_add_sum_filter_not L pure]
    exact add_le_add sparse mixed
  have rem := OddNormalizedPaths.reciprocal_bound R (fun p h => hp p (actual h))
    (fun r hr p hs q hq => uniq r (actual hr) p (actual hs) q (actual hq))
  change 1-(∑q∈L,2/((q:ℚ)+1)) ≤ 1/(∏q∈R,(1+1/(q:ℚ))) at rem
  have pc : ∑p∈P,1/((p:ℚ)+1) ≤ ∑v∈pref,v.2 := by
    apply charge_sum _ _ _ _ (fun p v => v.1=p) hprepos _ hpre
    intro i _ j _ v _ h1 h2
    exact h1.symm.trans h2
  have invpre := OddNormalizedPaths.loss_product P (fun p => 1/((p:ℚ)+1)) (fun _ _ => by positivity)
    (fun q _ => (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg q)))
  have ie (p : ℕ) (h : p∈T) : (1-1/((p:ℚ)+1))=(1+1/(p:ℚ))⁻¹ := by
    have lo : 0<(p:ℚ) := by exact_mod_cast (hp p h).1.pos
    field_simp [show (p:ℚ)≠0 by positivity,show (p:ℚ)+1≠0 by positivity]
    ring
  have ip : (∏q∈P,(1-1/((q:ℚ)+1))) = 1/(∏q∈P,(1+1/(q:ℚ))) := by
    rw [one_div,←Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl (fun q m => ie q (sub m))
  rw [ip] at invpre
  have low (U : Finset ℕ) : 1 ≤ ∏q∈U,(1+1/(q:ℚ)) :=
    Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  have de : (∏q∈P,(1+1/(q:ℚ)))*(∏q∈R,(1+1/(q:ℚ))) = ∏q∈T,(1+1/(q:ℚ)) := by
    rw [mul_comm]
    exact Finset.prod_sdiff sub
  have a0 := low P
  have b0 := low R
  have ia := one_div_le_one_div_of_le (by decide : (0:ℚ)<1) a0
  have ib := one_div_le_one_div_of_le (by decide : (0:ℚ)<1) b0
  rw [div_one] at ia ib
  rw [←de,←one_div_mul_one_div]
  nlinarith [mul_nonneg (sub_nonneg.mpr ia) (sub_nonneg.mpr ib)]

private theorem neutral_capacity {T : Finset ℕ} {K : ℕ}
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) :
    (∏q∈T,ordCompl[2](q+1)) ∣ 1*∏q∈T,q :=
  ⟨K,by simpa only [one_mul,mul_comm] using cap.symm⟩

theorem neutral_unique {T : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) :
    ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q :=
  Sparse139.unique_consumers (fun r h => ⟨(hp r h).1,(hp r h).2,(hp r h).1.not_dvd_one⟩)
    (neutral_capacity cap)

theorem neutral_pure {T : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) (q : ℕ) (hq : q∈T)
    (hroot : ∀r∈T,¬r∣q+1) : ∃k:ℕ,k.Prime ∧ q+1=2^k := by
  obtain ⟨_,dvd,eq⟩ := Core19181Capacity.root_form (neutral_capacity cap) hp hq hroot
  have one := Nat.eq_one_of_dvd_one dvd
  rw [one,mul_one] at eq
  have mq : mersenne ((q+1).factorization 2)=q := by unfold mersenne; omega
  exact ⟨_,Nat.Prime.of_mersenne (by rw [mq]; exact (hp q hq).1),eq⟩

theorem shift_member {T : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) {q p : ℕ} (hq : q∈T)
    (pp : p.Prime) (p2 : p≠2) (h : p∣q+1) : p∈T := by
  have dn : ¬2∣p := fun hd => p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hd).symm
  have od := Nat.dvd_ordCompl_of_dvd_not_dvd h dn
  have all := dvd_mul_of_dvd_right (od.trans (Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2](q+1)) hq)) K
  rw [cap] at all
  obtain ⟨r,hr,hd⟩ := (pp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp all
  rwa [(Nat.prime_dvd_prime_iff_eq pp (hp r hr).1).mp hd]

theorem root_alternative {T P : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) (q : ℕ) (hq : q∈T\P)
    (hroot : ∀r∈T\P,¬r∣q+1) : (∃k:ℕ,k.Prime ∧ q+1=2^k) ∨ ∃p∈P,p∣q+1 := by
  classical
  by_cases bare : ∀r∈T,¬r∣q+1
  · exact Or.inl (neutral_pure hp cap q (Finset.mem_sdiff.mp hq).1 bare)
  · push Not at bare
    obtain ⟨p,pt,pd⟩ := bare
    exact Or.inr ⟨p,by by_contra h; exact hroot p (Finset.mem_sdiff.mpr ⟨pt,h⟩) pd,pd⟩

end HeightTwoNeutralCost

namespace ScaleTwoSecondRoot
open HeightTwoNeutralCost Core1594323Support

private theorem tag_sum (N : ℕ) (L : List (ℕ×ℕ)) :
    (∑v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L,v.2) ≤ (((L.map Prod.snd).sum:ℕ):ℚ)/N := by
  classical
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [show (fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N (v::L)=insert (v.1,(v.2:ℚ)/N) ((fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L) by simp]
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    by_cases h : (v.1,(v.2:ℚ)/N)∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (by positivity))
    · rw [Finset.sum_insert h]; exact add_le_add le_rfl ih

private theorem row {T P : Finset ℕ} {u x K : ℕ} (u3 : 3≤u) (xval : x=2^(2*u)) (xl : 64≤x)
    (hp : ∀q∈T,q.Prime ∧ q≠2) (floor : ∀q∈T,x<q)
    (bal : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (lo : 1+11/(12*(x:ℚ)) ≤ ∏q∈T,(1+1/(q:ℚ)))
    (sub : P⊆T) (pre donor : List (ℕ×ℕ))
    (first : 2*x-1∈P) (second : 8*x-1∉T)
    (pre_fit : ∀p∈P,∃c:ℕ,(p,c)∈pre ∧ 1000*x≤c*(p+1))
    (inT : ∀v∈donor,v.1∈T)
    (mix : ∀q∈T\P,∀r∈P,r∣q+1 → ∃v∈donor,v.1∣q+1 ∧ 2*(1000*x)≤v.2*(q+1))
    (cost : (pre.map Prod.snd).sum+(donor.map Prod.snd).sum≤816) : False := by
  classical
  let N := 1000*x
  have npos : (0:ℚ)<N := by exact_mod_cast (by dsimp [N]; omega : 0<N)
  have tagmem (L : List (ℕ×ℕ)) (v : ℕ×ℕ) (h : v∈L) : (v.1,(v.2:ℚ)/N)∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,h,rfl⟩)
  have pos (L : List (ℕ×ℕ)) : ∀v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L, 0≤v.2 := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv); positivity
  have pbound (p : ℕ) (h : p∈P) : ∃v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N pre,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
    obtain ⟨c,hc,le⟩ := pre_fit p h
    refine ⟨_,tagmem pre (p,c) hc,rfl,(div_le_div_iff₀ (by positivity) npos).mpr ?_⟩
    simp only [one_mul]; exact_mod_cast le
  have dbound : ∀v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N donor,v.1∈T := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv); exact inT w hw
  have shape (q : ℕ) (hq : q∈T\P) (hroot : ∀r∈T\P,¬r∣q+1) :
      (32*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k) ∨ ∃v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N donor,v.1∣q+1 ∧ 2/((q:ℚ)+1)≤v.2 := by
    rcases root_alternative hp bal q hq hroot with ⟨k,pk,eqn⟩|⟨r,hr,hd⟩
    · obtain ⟨qt,notP⟩ := Finset.mem_sdiff.mp hq
      have big := floor q qt
      have prior : 2*u<k := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have ko := pk.odd_of_ne_two (by omega)
      have ne1 : k≠2*u+1 := by
        intro e; rw [e,pow_succ,←xval] at eqn
        exact notP ((show 2*x-1=q by omega) ▸ first)
      have ne3 : k≠2*u+3 := by
        intro e; rw [e,pow_add,←xval] at eqn
        exact second ((show q=8*x-1 by omega) ▸ qt)
      have kg : 2*u+5≤k := by have := Nat.odd_iff.mp ko; omega
      have l := Nat.pow_le_pow_right (by decide : 0<2) kg
      rw [pow_add,←xval,←eqn] at l
      exact Or.inl ⟨by omega,k,ko,eqn⟩
    · obtain ⟨v,hv,vd,le⟩ := mix q hq r hr hd
      exact Or.inr ⟨_,tagmem donor v hv,vd,(div_le_div_iff₀ (by positivity) npos).mpr (by exact_mod_cast le)⟩
  have up := total_loss ((fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N pre) ((fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N donor) hp sub (neutral_unique hp bal)
    pbound (pos pre) (pos donor) dbound (y:=32*x) (by omega) shape
  have charge : ((∑v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N pre,v.2)+(∑v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N donor,v.2)) ≤ 816/(N:ℚ) := by
    refine (add_le_add (tag_sum N pre) (tag_sum N donor)).trans ?_
    rw [←add_div]; apply div_le_div_of_nonneg_right _ npos.le; exact_mod_cast cost
  let G := ∏q∈T,(1+1/(q:ℚ))
  change 1+11/(12*(x:ℚ))≤G at lo
  have xq : (64:ℚ)≤x := by exact_mod_cast xl
  have xp : (0:ℚ)<x := by linarith
  have gm : 0<G := lt_of_lt_of_le (by positivity) lo
  have small : 1-1/G ≤ 9/(10*(x:ℚ)) := by
    refine up.trans ((add_le_add charge le_rfl).trans ?_)
    dsimp [N]; push_cast
    field_simp; linarith
  have inv : (1-9/(10*(x:ℚ)))*G≤1 := (le_div_iff₀ gm).mp (by linarith)
  have posFactor : 0≤1-9/(10*(x:ℚ)) := by
    apply sub_nonneg.mpr; rw [div_le_one (by positivity)]; linarith
  have bad := (mul_le_mul_of_nonneg_left lo posFactor).trans inv
  field_simp at bad
  nlinarith

private theorem eight_gap {p q : ℕ} (pp : p.Prime ∧ p≠2) (qp : q.Prime ∧ q≠2)
    (pr : p%3=1) (qr : q%3=1) (hd : p∣q+1) (miss : q+1≠2*p) : 8*p≤q+1 := by
  have odd := Nat.odd_iff.mp (qp.1.odd_of_ne_two qp.2)
  have cp := (Nat.coprime_primes Nat.prime_two pp.1).mpr pp.2.symm
  obtain ⟨j,eq⟩ := cp.mul_dvd_of_dvd_of_dvd (show 2∣q+1 by omega) hd
  by_cases big : 4≤j
  · have := Nat.mul_le_mul_left (2*p) big; omega
  · interval_cases j <;> (try simp at eq) <;> omega

/-- The later odd-parity gain window forces both first Mersenne roots. In
particular both 2u+1 and 2u+3 are prime, so an odd u>1 is 2 modulo 3. -/
theorem two_roots {T : Finset ℕ} {K u : ℕ} (ou : Odd u) (u1 : 1<u)
    (hp : ∀q∈T,q.Prime ∧ q≠2)
    (bal : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (lo : 1+11/(12*(4:ℚ)^u) ≤ ∏q∈T,(1+1/(q:ℚ)))
    (hi : (∏q∈T,(1+1/(q:ℚ))) < 1+1/(4:ℚ)^u) :
    2^(2*u+1)-1∈T ∧ 2^(2*u+3)-1∈T ∧ u%3=2 := by
  classical
  let x := 4^u
  let A := 2*x-1
  let B := 4*x-3
  let D := 8*x-1
  have u3 : 3≤u := by have := Nat.odd_iff.mp ou; omega
  have xl : 64≤x := Nat.pow_le_pow_right (by decide : 0<4) u3
  have xval : x=2^(2*u) := by rw [pow_mul]; rfl
  have eA : A+1=2*x := by dsimp [A]; omega
  have eB : B+1=2*A := by dsimp [A,B]; omega
  have ae : 2^(2*u+1)-1=A := by rw [pow_succ,←xval]; dsimp [A]; omega
  have de : 2^(2*u+3)-1=D := by rw [pow_add,←xval]; dsimp [D]; omega
  have scale : (2:ℚ)^(2*u)=(4:ℚ)^u := by rw [pow_mul]; norm_num
  have am := ScaleTwoFirstRoot.first_root (even_two.mul_right u) (by omega : 2≤2*u) hp bal
    (by simpa only [scale] using lo) (by simpa only [scale] using hi)
  have hA : A∈T := ae ▸ am
  have lox : 1+11/(12*(x:ℚ))≤∏q∈T,(1+1/(q:ℚ)) := by simpa [x] using lo
  have floor (q : ℕ) (hq : q∈T) : x<q := by
    have per := Finset.one_le_prod (s:=T.erase q) (fun z _ => NinthRouting.gain_one_le z)
    have lower : 1+1/(q:ℚ)≤∏p∈T,(1+1/(p:ℚ)) := by
      rw [←Finset.mul_prod_erase T (fun p : ℕ => 1+1/(p:ℚ)) hq]
      exact le_mul_of_one_le_right (by positivity) per
    have xhi : (∏p∈T,(1+1/(p:ℚ)))<1+1/(x:ℚ) := by simpa [x] using hi
    have qpos : (0:ℚ)<q := by exact_mod_cast (hp q hq).1.pos
    have xp : (0:ℚ)<x := by exact_mod_cast (by omega : 0<x)
    have w := (div_lt_div_iff₀ qpos xp).mp (show 1/(q:ℚ)<1/(x:ℚ) by linarith)
    exact_mod_cast (show (x:ℚ)<q by linarith)
  have res (q : ℕ) (hq : q∈T) : q%3=1 := by
    have large := floor q hq
    have n3 : ¬3∣q := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hq).1).mp d; omega
    have n3s : ¬3∣q+1 := fun d => by
      have sm := shift_member hp bal hq Nat.prime_three (by decide) d
      have := floor 3 sm; omega
    omega
  have xm5 : x%5=4 := by
    obtain ⟨j,ej⟩ := ou
    have mod := ((show (4:ℕ)^2 ≡ 1 [MOD 5] by decide).pow j).mul_right 4
    change ((4^2)^j*4)%5=(1^j*4)%5 at mod
    dsimp [x]; rw [ej,pow_add,pow_mul]; simpa using mod
  have dm : D∈T := by
    by_contra missing
    by_cases bm : B∈T
    · apply row u3 xval xl hp floor bal lox (P:={A,B}) (by
        intro p m; simp only [Finset.mem_insert,Finset.mem_singleton] at m; rcases m with rfl|rfl <;> assumption)
        [(A,500),(B,252)] [(B,64)] (by simp [A]) missing
      · intro p h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl
        · exact ⟨500,by simp,by omega⟩
        · exact ⟨252,by simp,by dsimp [B]; omega⟩
      · intro v h; simp only [List.mem_singleton] at h; subst v; exact bm
      · intro q hq r hr dv
        obtain ⟨qt,notP⟩ := Finset.mem_sdiff.mp hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl
        · have eq := neutral_unique hp bal A hA q qt B bm dv (by rw [eB]; exact dvd_mul_left A 2)
          exact (notP (by rw [eq]; simp)).elim
        · have miss : q+1≠2*B := by
            intro e
            have d : 5∣q := by dsimp [B] at e; omega
            have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (hp q qt).1).mp d
            have := floor q qt; omega
          have big := eight_gap (hp B bm) (hp q qt) (res B bm) (res q qt) dv miss
          exact ⟨(B,64),by simp,dv,by change 2*(1000*x)≤64*(q+1); dsimp [B] at big; omega⟩
      · norm_num
    · apply row u3 xval xl hp floor bal lox (P:={A}) (Finset.singleton_subset_iff.mpr hA)
        [(A,500)] [(A,252)] (by simp [A]) missing
      · intro p h; simp only [Finset.mem_singleton] at h; subst p
        exact ⟨500,by simp,by omega⟩
      · intro v h; simp only [List.mem_singleton] at h; subst v; exact hA
      · intro q hq r hr dv
        obtain ⟨qt,notP⟩ := Finset.mem_sdiff.mp hq
        simp only [Finset.mem_singleton] at hr; subst r
        have miss : q+1≠2*A := fun eq => bm ((show q=B by omega) ▸ qt)
        have big := eight_gap (hp A hA) (hp q qt) (res A hA) (res q qt) dv miss
        exact ⟨(A,252),by simp,dv,by change 2*(1000*x)≤252*(q+1); omega⟩
      · norm_num
  have p1 := Nat.Prime.of_mersenne (show (mersenne (2*u+1)).Prime by simpa only [mersenne,ae] using (hp A hA).1)
  have p3 := Nat.Prime.of_mersenne (show (mersenne (2*u+3)).Prime by simpa only [mersenne,de] using (hp D dm).1)
  have n1 : ¬3∣2*u+1 := fun h => by have := (Nat.dvd_prime p1).mp h; omega
  have n3 : ¬3∣2*u+3 := fun h => by have := (Nat.dvd_prime p3).mp h; omega
  refine ⟨am,de.symm ▸ dm,?_⟩
  have decomp := Nat.mod_add_div u 3
  rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with r|r|r
  · exact (n3 ⟨2*(u/3)+1,by omega⟩).elim
  · exact (n1 ⟨2*(u/3)+1,by omega⟩).elim
  · exact r

end ScaleTwoSecondRoot

namespace ScaleTwoCore
open Core1594323Support FixedCoreOddLayers UniqueFactorizationMonoid Polynomial
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega

theorem seven_or_two_roots {d : ℕ} (od : Odd d) (gt : 1<d)
    {T : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T) (gainT : (∏ q∈T,(1+1/(q:ℚ)))<2)
    (no5 : 5∉T) (bal : ((cyclotomic d ℤ).eval (-4)).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T) :
    7∈T ∨ (1<d/radical d ∧ 2^(2*(d/radical d)+1)-1∈T ∧
      2^(2*(d/radical d)+3)-1∈T ∧ (d/radical d)%3=2) := by
  by_cases el : Squarefree d ∨ μ (radical d)=1
  · exact Or.inl (seven_at_index od gt el hp gainT no5 bal)
  let m := radical d
  let u := d/m
  have sq : Squarefree m := squarefree_radical
  have um : u*m=d := Nat.div_mul_cancel radical_dvd_self
  have m1 : 1 < m := Nat.one_lt_radical_iff.mpr gt
  have om : Odd m := (Nat.odd_mul.mp (um ▸ od)).2
  have ou : Odd u := (Nat.odd_mul.mp (um ▸ od)).1
  have supp (p : ℕ) (pp : p.Prime) (pu : p∣u) : p∣m := by
    have hd := pu.trans (dvd_mul_right u m)
    rw [um] at hd
    have pm := Nat.mem_primeFactors.mpr ⟨pp,hd,od.pos.ne'⟩
    rw [←Nat.primeFactors_radical d] at pm
    exact Nat.dvd_of_mem_primeFactors pm
  let w := 1/(4:ℚ)^u
  let C := ∏ i∈m.divisors.erase 1,(1+w^i)^(μ (m/i))
  have wp : 0<w := by dsimp [w]; positivity
  have w4 : w≤1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤4) ou.pos
  have pos : 0<C := Finset.prod_pos fun i _ => zpow_pos (by positivity) _
  have normalized := OddCycloNormal.normalize_at (b:=4^u) om (by positivity)
  rw [←Finset.mul_prod_erase m.divisors
    (fun i => (1+(1/((4^u:ℕ):ℚ))^i)^(μ (m/i))) (Nat.mem_divisors.mpr ⟨one_dvd _,om.pos.ne'⟩)] at normalized
  have poly : ((cyclotomic d ℤ).eval (-4)).natAbs =
      ((cyclotomic m ℤ).eval (-((4^u:ℕ):ℤ))).natAbs := by
    rw [←um,←OddCycloNormal.expand_supported ou.pos.ne' supp,expand_eval,ou.neg_pow]
    push_cast
    rfl
  simp only [Nat.cast_pow,Nat.cast_ofNat,pow_one,Nat.div_one] at normalized
  change _ = ((4:ℚ)^u)^m.totient*((1+w)^(μ m)*C) at normalized
  simp only [Nat.cast_pow,Nat.cast_ofNat] at poly
  rw [←poly] at normalized
  let P := (2*u*m.totient : ℕ)
  have power : ((4:ℚ)^u)^m.totient=(2:ℚ)^((P:ℕ):ℤ) := by
    rw [zpow_natCast]
    dsimp [P]
    rw [pow_mul,pow_mul]
    norm_num
  rw [power] at normalized
  have bal' : ((cyclotomic d ℤ).eval (-4)).natAbs*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q := by
    simpa only [Nat.add_comm 1] using bal

  have neg : μ m= -1 := (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq)).resolve_left
    (fun h => el (Or.inr h))
  have notone : u≠1 := by intro e; apply el; left; simpa [←um,e] using sq
  have bound := (FixedCoreMobiusFour.windows wp w4 m1 om sq).2 neg
  change 1/2<C/(1+w) ∧ C/(1+w)<1 ∧ 1+11*w/12≤(1+w)/C ∧ (1+w)/C<1+w at bound
  let G := ∏q∈T,(1+1/(q:ℚ))
  have g1 : 1≤G := Finset.one_le_prod fun q _ => NinthRouting.gain_one_le q
  have gp : 0<G := by linarith
  rw [neg,zpow_neg_one] at normalized
  obtain ⟨k,hk⟩ := OddNormalizedPaths.normalized_dyadic hp bal' normalized
  have ratio : (1+w)⁻¹*C=C/(1+w) := by ring
  rw [ratio] at hk
  change (C/(1+w))*G=(2:ℚ)^k at hk
  have vg : C/(1+w)*G=1 := OddNormalizedPaths.dyadic_between hk
    (bound.1.trans_le (le_mul_of_one_le_right (by positivity) g1))
    ((mul_lt_mul_of_pos_right bound.2.1 gp).trans (by simpa only [one_mul] using gainT))
  have gg : G=(1+w)/C := by
    apply (eq_div_iff pos.ne').mpr
    field_simp at vg
    linarith [vg]
  have u1 : 1<u := by have := ou.pos; omega
  right
  refine ⟨u1,ScaleTwoSecondRoot.two_roots ou u1 hp bal' ?_ ?_⟩
  · change _ ≤ G
    calc 1+11/(12*(4:ℚ)^u)=1+11*w/12 := by dsimp [w]; ring
         _ ≤ G := by rw [gg]; exact bound.2.2.1
  · change G < 1+w
    rw [gg]; exact bound.2.2.2
end ScaleTwoCore

namespace ScaleTwoCore
open FixedCoreOddLayers Core1594323Support UniqueFactorizationMonoid
open scoped ArithmeticFunction.Omega

open Classical in
/-- Bound the full divisor count at scale two. The only extra primes are
7 and the first Mersenne roots for later odd-parity divisor indices whose
radical quotient is 2 modulo 3.
Every listed prime is counted just once even when multiple indices give it. -/
theorem residue_from_balance {b c C : ℕ} {S : Finset ℕ} (ob : Odd b)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (gainS : (∏ q∈S,(1+1/(q:ℚ)))<2)
    (bal : C*(4^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    let indices := b.divisors.erase 1
    let later := indices.filter (fun d => ¬Squarefree d ∧ ArithmeticFunction.moebius (radical d)= -1 ∧ (d/radical d)%3=2)
    let credits := insert 7 (later.image (fun d => 2^(2*(d/radical d)+1)-1))
    b.divisors.card-1 ≤ Ω (c/c.gcd (5*C)) +
      (credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣5*C)).card := by
  classical
  intro indices later credits
  rw [←Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd b,ob.pos.ne'⟩)]
  apply selected_credits credits ob hc hS outside bal (by rfl)
  intro d hd T hT no5 eq
  have od : Odd d := by
    obtain ⟨j,h⟩ := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
    exact (Nat.odd_mul.mp (h ▸ ob)).1
  have gt : 1<d := by have := (Finset.mem_erase.mp hd).1; have := od.pos; omega
  have hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T := fun q hq => hS q (hT hq)
  have gainT : (∏ q∈T,(1+1/(q:ℚ)))<2 := lt_of_le_of_lt
    (Finset.prod_le_prod_of_subset_of_one_le hT (fun q _ => (NinthRouting.gain_one_le q).trans' (by norm_num)) (fun q _ _ => NinthRouting.gain_one_le q)) gainS
  have seven (h : 7∈T) : ∃ q∈credits,q∈T := ⟨7,Finset.mem_insert_self _ _,h⟩
  by_cases ok : Squarefree d ∨ ArithmeticFunction.moebius (radical d)=1
  · exact seven (seven_at_index od gt ok hp gainT no5 eq)
  · rcases seven_or_two_roots od gt hp gainT no5 eq with h|⟨_,h,_,res⟩
    · exact seven h
    · have neg := (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
          (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr (squarefree_radical (a:=d)))).resolve_left
          (fun e => ok (Or.inr e))
      have dm : d∈later := Finset.mem_filter.mpr ⟨hd,fun s => ok (Or.inl s),neg,res⟩
      exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ dm),h⟩
open Classical in
/-- A necessary bound for the entire divisor count of an odd multiplier at
binary scale two, including its higher prime powers. -/
theorem residue_at_perfect {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ob : Odd b)
    (height : n.factorization 2=2*b) :
    let c := (fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n
    let C := (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)
    let indices := b.divisors.erase 1
    let later := indices.filter (fun d => ¬Squarefree d ∧ ArithmeticFunction.moebius (radical d)= -1 ∧ (d/radical d)%3=2)
    let credits := insert 7 (later.image (fun d => 2^(2*(d/radical d)+1)-1))
    b.divisors.card-1 ≤ Ω (c/c.gcd (5*C)) +
      (credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣5*C)).card := by
  obtain ⟨hc,_,S,_,hp,hb,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd ((fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n) at hc
  change ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n at hp
  change (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,q) S at hb
  have ha : 0<n.factorization 2 := by rw [height]; exact Nat.mul_pos (by decide) ob.pos
  obtain ⟨hS,hout,hB,hd⟩ := normalize ha hc hc.pos.ne' hp hb
  rw [height,pow_mul] at hd
  exact residue_from_balance ob hc.pos.ne' hS hout hB hd
end ScaleTwoCore


namespace ScaleTwoDivisorResidues
open ArithmeticFunction Finset
open scoped ArithmeticFunction


private theorem chi_mul (m n : ℕ) : (fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) (m*n)=(fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) m*(fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) n := by
  dsimp only
  rw [Nat.mul_mod]
  have hm := Nat.mod_lt m (by decide : 0<3)
  have hn := Nat.mod_lt n (by decide : 0<3)
  generalize m%3=i at *
  generalize n%3=j at *
  interval_cases i <;> interval_cases j <;> decide

private theorem chi_pow (p n : ℕ) : (fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) (p^n)=((fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) p)^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ,pow_succ,chi_mul,ih]


private theorem sum_nonneg (m : ℕ) : 0 ≤ ∑ d∈m.divisors,(fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) d := by
  let localChar : ArithmeticFunction ℤ := ⟨(fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)),by decide⟩
  have hm : IsMultiplicative localChar := ⟨by decide,fun {a b} _ => chi_mul a b⟩
  have hs := hm.mul (isMultiplicative_zeta.natCast (R:=ℤ))
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n pp =>
    rw [Nat.sum_divisors_prime_pow pp]
    simp only [chi_pow]
    have val : (fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) p = 0 ∨ (fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) p = 1 ∨ (fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) p = -1 := by
      dsimp only
      split_ifs <;> norm_num
    dsimp only at val
    rcases val with h|h|h
    · rw [h]; positivity
    · rw [h]; positivity
    · rw [h,neg_one_geom_sum]; split <;> norm_num
  | coprime a b _ _ hab ha hb =>
    have h := hs.map_mul_of_coprime hab
    simp only [coe_mul_zeta_apply] at h
    exact (show (0:ℤ) ≤ (∑ d∈a.divisors,(fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) d)*(∑ d∈b.divisors,(fun d : ℕ => ((if d%3=1 then 1 else 0) - (if d%3=2 then 1 else 0) : ℤ)) d) from mul_nonneg ha hb).trans_eq h.symm

/-- At most half the divisors of any positive integer are 2 modulo 3. -/
theorem half (m : ℕ) : 2*(m.divisors.filter (fun d => d%3=2)).card ≤ m.divisors.card := by
  classical
  have h := sum_nonneg m
  simp only [Finset.sum_sub_distrib,Finset.sum_ite,Finset.sum_const_zero,Finset.sum_const,
    nsmul_eq_mul,mul_one,add_zero] at h
  have hd : Disjoint (m.divisors.filter (fun d => d%3=1)) (m.divisors.filter (fun d => d%3=2)) := by
    apply Finset.disjoint_left.mpr
    intro x h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have incl : (m.divisors.filter (fun d => d%3=1)) ∪ (m.divisors.filter (fun d => d%3=2)) ⊆ m.divisors :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have le := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint hd] at le
  omega
end ScaleTwoDivisorResidues

namespace ScaleTwoDivisorResidues
open UniqueFactorizationMonoid Finset

theorem quotient_dvd {d b : ℕ} (db : d∣b) : d/radical d ∣ b/radical b := by
  obtain ⟨k,rfl⟩ := db
  have dr : radical (d*k) ∣ radical d*k :=
    radical_mul_dvd.trans (Nat.mul_dvd_mul_left _ radical_dvd_self)
  obtain ⟨j,hj⟩ := dr
  refine ⟨j,?_⟩
  have hr := Nat.radical_pos (d*k)
  apply Nat.eq_of_mul_eq_mul_right hr
  rw [Nat.div_mul_cancel radical_dvd_self]
  calc
    d*k = (d/radical d*radical d)*k := by rw [Nat.div_mul_cancel radical_dvd_self]
    _ = (d/radical d*j)*radical (d*k) := by rw [Nat.mul_assoc,hj]; ring

/-- Bound the number of different available Mersenne starts by the number
of radical quotients that are two modulo three. -/
theorem credit_bound {b c C : ℕ} {I : Finset ℕ} (hb : b≠0)
    (idx : ∀ d∈I,d∣b ∧ (d/radical d)%3=2) :
    let credits := insert 7 (I.image (fun d => 2^(2*(d/radical d)+1)-1))
    2*(credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣5*C)).card ≤
      2*(if 7∣c*C then 0 else 1)+(b/radical b).divisors.card := by
  classical
  let m := b/radical b
  let U := m.divisors.filter (fun u => u%3=2)
  let M (u:ℕ) := 2^(2*u+1)-1
  let P (q:ℕ) := q.Prime ∧ ¬q∣c ∧ ¬q∣5*C
  let R := I.image (fun d => M (d/radical d))
  have mr : m*radical b=b := Nat.div_mul_cancel radical_dvd_self
  have m0 : m≠0 := fun h => hb (by simpa only [h,zero_mul] using mr.symm)
  have sub : R⊆U.image M := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨quotient_dvd (idx d hd).1,m0⟩,(idx d hd).2⟩)
  have bound : (R.filter P).card ≤ U.card :=
    (Finset.card_filter_le _ _).trans ((Finset.card_le_card sub).trans Finset.card_image_le)
  have proportion := half m
  change 2*U.card ≤ m.divisors.card at proportion
  change 2*((insert 7 R).filter P).card ≤ 2*(if 7∣c*C then 0 else 1)+m.divisors.card
  rw [Finset.filter_insert]
  split_ifs with hP h7 h7
  · obtain z|z := (show Nat.Prime 7 by decide).dvd_mul.mp h7
    · exact (hP.2.1 z).elim
    · exact (hP.2.2 (z.trans (dvd_mul_left _ _))).elim
  · have := Finset.card_insert_le 7 (R.filter P); omega
  · omega
  · omega

theorem absorb {b K : ℕ} (hb : b≠0)
    (bound : 2*(b.divisors.card-1) ≤ 2*K+(b/radical b).divisors.card) :
    b.divisors.card ≤ 2*K+1 := by
  by_cases one : b=1
  · subst b; simp
  have rg : 1<radical b := by
    have := Nat.radical_pos b
    have n : radical b ≠ 1 := fun z => one (by have := Nat.radical_eq_one_iff.mp z; omega)
    omega
  have pos : 0<b := Nat.pos_of_ne_zero hb
  have lt := Nat.div_lt_self pos rg
  have inc := Nat.divisors_subset_properDivisors hb (Nat.div_dvd_of_dvd (radical_dvd_self (a:=b))) (Nat.ne_of_lt lt)
  have le := card_le_card inc
  have eq := Nat.cons_self_properDivisors hb
  have cc := congrArg Finset.card eq
  simp at cc
  omega
end ScaleTwoDivisorResidues

namespace ScaleTwoCore
open FixedCoreOddLayers Core1594323Support UniqueFactorizationMonoid
open scoped ArithmeticFunction.Omega

/-- Every scale-two exponent satisfies a linear bound on its full divisor count. -/
theorem uniform_from_balance {b c C : ℕ} {S : Finset ℕ} (ob : Odd b)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (gainS : (∏ q∈S,(1+1/(q:ℚ)))<2)
    (bal : C*(4^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    let K := Ω (c/c.gcd (5*C)) + (if 7∣c*C then 0 else 1)
    2*(b.divisors.card-1) ≤ 2*K+(b/radical b).divisors.card ∧
      b.divisors.card ≤ 2*K+1 := by
  classical
  intro K
  let I := (b.divisors.erase 1).filter (fun d => ¬Squarefree d ∧
    ArithmeticFunction.moebius (radical d)= -1 ∧ (d/radical d)%3=2)
  have idx : ∀ d∈I,d∣b ∧ (d/radical d)%3=2 := by
    intro d hd
    obtain ⟨mem,_,_,h⟩ := Finset.mem_filter.mp hd
    exact ⟨Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase mem),h⟩
  let E := (insert 7 (I.image (fun d => 2^(2*(d/radical d)+1)-1))).filter
    (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣5*C)
  have cnt : b.divisors.card-1 ≤ Ω (c/c.gcd (5*C))+E.card := residue_from_balance ob hc hS outside gainS bal
  have cap : 2*E.card ≤ 2*(if 7∣c*C then 0 else 1)+(b/radical b).divisors.card :=
    ScaleTwoDivisorResidues.credit_bound ob.pos.ne' idx
  have bound : 2*(b.divisors.card-1) ≤ 2*K+(b/radical b).divisors.card := by dsimp [K]; omega
  exact ⟨bound,ScaleTwoDivisorResidues.absorb ob.pos.ne' bound⟩

/-- For a unitary-perfect integer with binary exponent 2b, the full divisor
count of b is at most twice the core budget plus one. -/
theorem uniform_at_perfect {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ob : Odd b) (height : n.factorization 2=2*b) :
    let c := (fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n
    let C := (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)
    let K := Ω (c/c.gcd (5*C)) + (if 7∣c*C then 0 else 1)
    2*(b.divisors.card-1) ≤ 2*K+(b/radical b).divisors.card ∧
      b.divisors.card ≤ 2*K+1 := by
  obtain ⟨hc,_,S,_,hp,hb,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd ((fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n) at hc
  change ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n at hp
  change (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,q) S at hb
  have ha : 0<n.factorization 2 := by rw [height]; exact Nat.mul_pos (by decide) ob.pos
  obtain ⟨hS,hout,hB,hd⟩ := normalize ha hc hc.pos.ne' hp hb
  rw [height,pow_mul] at hd
  exact uniform_from_balance ob hc.pos.ne' hS hout hB hd

end ScaleTwoCore
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15
open UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega

/-- The exponents outside the scale-two class at a fixed powerful core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors,2≤c.factorization p) →
    {a : ℕ | let b := 2^a*c
             let u := ∏ q∈b.primeFactors,(1+q^b.factorization q)
             (¬∃ k : ℕ, Odd k ∧ a=2*k) ∧ 5≤a ∧ ∃ S : Finset ℕ,4≤S.card ∧ S⊆Finset.Icc 3 u ∧
               (∀p∈S,p.Prime ∧ ¬p∣b) ∧ u*(∏p∈S,(1+p))=(2*b)*∏p∈S,p}.Finite

open Classical in
/-- At scale two the common-seven and full divisor counts both restrict the residual exponents. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors,2≤c.factorization p) →
    {a : ℕ | let b := 2^a*c
             let u := ∏ q∈b.primeFactors,(1+q^b.factorization q)
             let C := ordCompl[2] (∏ q∈c.primeFactors,(1+q^c.factorization q))
             (∃ k : ℕ, Odd k ∧ a=2*k ∧
               ((k.divisors.erase 1).filter (fun d => Squarefree d ∨ μ (radical d)=1)).card ≤
               Ω (c/c.gcd (5*C)) + (if 7∣c ∨ 7∣C then 0 else 1) ∧
               (let later := (k.divisors.erase 1).filter (fun d => ¬Squarefree d ∧ μ (radical d)= -1)
                let credits := insert 7 (later.image (fun d => 2^(2*(d/radical d)+1)-1))
                k.divisors.card-1 ≤ Ω (c/c.gcd (5*C)) +
                  (credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣5*C)).card) ∧
               k.divisors.card ≤ 2*(Ω (c/c.gcd (5*C))+(if 7∣c*C then 0 else 1))+1) ∧ 5≤a ∧
               ∃ S : Finset ℕ,4≤S.card ∧ S⊆Finset.Icc 3 u ∧
                 (∀p∈S,p.Prime ∧ ¬p∣b) ∧ u*(∏p∈S,(1+p))=(2*b)*∏p∈S,p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  classical
  intro other two c odd powerful
  apply ((other c odd powerful).union (two c odd powerful)).subset
  intro a ha
  by_cases h : ∃ k : ℕ, Odd k ∧ a=2*k
  · right
    obtain ⟨k,ok,hk⟩ := h
    refine ⟨⟨k,ok,hk,?_⟩,ha⟩
    obtain ⟨_,S,_,_,hp,bal⟩ := ha
    have ap : 0<a := by rw [hk]; exact Nat.mul_pos (by decide) ok.pos
    obtain ⟨hS,hout,hB,hd⟩ := FixedCoreOddLayers.normalize ap odd odd.pos.ne' hp bal
    rw [hk,pow_mul] at hd
    exact ⟨ScaleTwoCore.count_from_balance ok odd.pos.ne' hS hout hB hd,
      ScaleTwoCore.all_from_balance ok odd.pos.ne' hS hout hB hd,
      (ScaleTwoCore.uniform_from_balance ok odd.pos.ne' hS hout hB hd).2⟩
  · exact Or.inl ⟨h,ha⟩
end OMA.R_Erdos1052_erdos_1052_R2_H2_R15
