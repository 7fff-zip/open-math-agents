import OMAStatements.S_oeis_a352824
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Disproof of the proposed mean for fixed points of Heinz partitions

A decreasing partition has at most one fixed point. If its fixed point is
the index of a prime p, delete one occurrence of p from the factorization.
This compression is injective: equal compressed integers for p < q would
force primeCounting q <= primeCounting p. For p >= 5 it maps into [1,N/5].

If the fixed-point prime is 2 or 3, at most one prime factor exceeds 3.
The original integer is therefore 2^a * 3^b * q, where q is 1 or prime.
Cover exponents at least 6 by multiples of 64 or 729; the other 36 exponent
pairs contribute at most 36*(primeCounting N+1) integers. Consequently

  sum_{n=1}^N a(n) <= N/5 + 2*(N/64) + 36*(primeCounting N+1).

Chebyshev's bound gives primeCounting N/N -> 0, so the upper bound tends
to 1/5 + 1/32 = 37/160 < 1/4. This contradicts the stated limit.
No claim about the actual limiting value is needed.
-/

section

namespace OEISA352824Proof

open Finset Classical

abbrev part := OMA.S_oeis_a352824.part
abbrev a := OMA.S_oeis_a352824.a

def gtFactors (n p : ℕ) : List ℕ := n.primeFactorsList.filter (fun q => p < q)
def geFactors (n p : ℕ) : List ℕ := n.primeFactorsList.filter (fun q => p ≤ q)
def bigFactors (n : ℕ) : List ℕ := n.primeFactorsList.filter (fun p => 3 < p)
def Small (n : ℕ) : Prop := (bigFactors n).length ≤ 1

def Fixed (n p : ℕ) : Prop :=
  p.Prime ∧ (gtFactors n p).length < p.primeCounting ∧
    p.primeCounting ≤ (geFactors n p).length

def Good (n : ℕ) : Prop := 0 < a n

def High (n : ℕ) : Prop := ∃ p, 5 ≤ p ∧ Fixed n p

noncomputable def fixedPrime (n : ℕ) : ℕ :=
  if h : ∃ p, Fixed n p then Classical.choose h else 0

noncomputable def compress (n : ℕ) : ℕ := n / fixedPrime n

end OEISA352824Proof

end

section

namespace OEISA352824Proof
open Finset Classical

lemma primeCounting_strict {p q : ℕ} (hpq : p < q) (hq : q.Prime) :
    p.primeCounting < q.primeCounting := by
  unfold Nat.primeCounting Nat.primeCounting'
  exact (Nat.count_monotone Nat.Prime (by omega : p + 1 ≤ q)).trans_lt
    (Nat.count_lt_count_succ_iff.mpr hq)

lemma primeCounting_pos {p : ℕ} (hp : p.Prime) : 0 < p.primeCounting := by
  have h := primeCounting_strict (show 1 < p from hp.one_lt) hp
  simpa using h

lemma part_sorted (n : ℕ) : (part n).SortedGE := by
  apply List.sortedGE_iff_pairwise.mpr
  apply List.Pairwise.map
  · intro x y hxy
    exact Nat.monotone_primeCounting hxy
  · exact (Nat.primeFactorsList_sorted n).reverse.pairwise

lemma sorted_count_bounds (l : List ℕ) (hs : l.SortedGE) (i : ℕ) (hi : i < l.length) :
    (l.filter (fun q => l.getD i 0 < q)).length ≤ i ∧
      i + 1 ≤ (l.filter (fun q => l.getD i 0 ≤ q)).length := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : ∀ y ∈ xs, y ≤ x := (List.pairwise_cons.mp hs.pairwise).1
    have hxs : xs.SortedGE := List.sortedGE_iff_pairwise.mpr
      (List.pairwise_cons.mp hs.pairwise).2
    cases i with
    | zero =>
      have hz : xs.filter (fun q => x < q) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [Bool.not_eq_true, decide_eq_false_iff_not]
        exact not_lt_of_ge (hx y hy)
      simp [hz]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hy : xs.getD i 0 ≤ x := hx _ (by
        rw [List.getD_eq_getElem xs 0 hi']
        exact List.getElem_mem hi')
      obtain ⟨h₁,h₂⟩ := ih hxs i hi'
      simp only [List.getD_cons_succ, List.filter_cons, decide_eq_true_eq]
      by_cases hlt : xs.getD i 0 < x
      · simp only [if_pos hlt, if_pos hy, List.length_cons]
        omega
      · simp only [if_neg hlt, if_pos hy, List.length_cons]
        omega

lemma a_le_one (n : ℕ) : a n ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  have hs := part_sorted n
  rcases le_total i j with hij | hji
  · have h := hs.getElem_ge_getElem_of_le (hi := hj.1) (hj := hi.1) hij
    rw [← List.getD_eq_getElem (part n) 0 hi.1, ← List.getD_eq_getElem (part n) 0 hj.1,hi.2,hj.2] at h
    omega
  · have h := hs.getElem_ge_getElem_of_le (hi := hi.1) (hj := hj.1) hji
    rw [← List.getD_eq_getElem (part n) 0 hi.1, ← List.getD_eq_getElem (part n) 0 hj.1,hi.2,hj.2] at h
    omega

lemma good_exists_index {n : ℕ} (hg : Good n) :
    ∃ i, i < (part n).length ∧ (part n).getD i 0 = i + 1 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hg
  exact ⟨i,by simpa [OMA.S_oeis_a352824.a] using hi⟩

lemma good_exists_fixed {n : ℕ} (hg : Good n) : ∃ p, Fixed n p := by
  obtain ⟨i,hi,hfix⟩ := good_exists_index hg
  have hil : i < n.primeFactorsList.reverse.length := by simpa [OMA.S_oeis_a352824.part] using hi
  let p := n.primeFactorsList.reverse.getD i 0
  have hpmem : p ∈ n.primeFactorsList := by
    rw [← List.mem_reverse]
    dsimp [p]
    rw [List.getD_eq_getElem n.primeFactorsList.reverse 0 hil]
    exact List.getElem_mem hil
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hpmem
  have hpi : p.primeCounting = i + 1 := by
    change (n.primeFactorsList.reverse.map Nat.primeCounting).getD i 0 = i + 1 at hfix
    rw [List.getD_eq_getElem _ _ (by simpa using hil), List.getElem_map] at hfix
    dsimp only [p]
    rw [List.getD_eq_getElem _ _ hil]
    exact hfix
  obtain ⟨hgt,hge⟩ := sorted_count_bounds n.primeFactorsList.reverse
    (Nat.primeFactorsList_sorted n).reverse i hil
  change ((n.primeFactorsList.reverse).filter (fun q => p < q)).length ≤ i at hgt
  change i + 1 ≤ ((n.primeFactorsList.reverse).filter (fun q => p ≤ q)).length at hge
  simp only [List.filter_reverse,List.length_reverse] at hgt hge
  refine ⟨p,hp,?_,?_⟩
  · change (n.primeFactorsList.filter (fun q => p < q)).length < p.primeCounting
    omega
  · change p.primeCounting ≤ (n.primeFactorsList.filter (fun q => p ≤ q)).length
    omega

lemma geFactors_length_eq_gt_add_count (n p : ℕ) :
    (geFactors n p).length = (gtFactors n p).length + n.primeFactorsList.count p := by
  unfold geFactors gtFactors
  induction n.primeFactorsList with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = p
    · subst x; simp [ih]; omega
    · rcases lt_or_gt_of_ne h with hxp | hpx
      · simp [ih,not_le_of_gt hxp,not_lt_of_ge (Nat.le_of_lt hxp),h]
      · simp [ih,hpx,Nat.le_of_lt hpx,h]; omega

lemma fixed_dvd {n p : ℕ} (hf : Fixed n p) : p ∣ n := by
  have hp : 0 < n.primeFactorsList.count p := by
    have he := geFactors_length_eq_gt_add_count n p
    obtain ⟨_,h₁,h₂⟩ := hf
    omega
  exact Nat.dvd_of_mem_primeFactorsList (List.count_pos_iff.mp hp)

lemma fixed_unique {n p q : ℕ} (hp : Fixed n p) (hq : Fixed n q) : p = q := by
  by_contra hne
  wlog hpq : p < q generalizing p q
  · exact this hq hp (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hpq) (Ne.symm hne))
  have hlen : (geFactors n q).length ≤ (gtFactors n p).length := by
    unfold geFactors gtFactors
    simp only [← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    omega
  have hcount := primeCounting_strict hpq hq.1
  obtain ⟨_,h₁,h₂⟩ := hp
  obtain ⟨_,h₃,h₄⟩ := hq
  omega

lemma fixedPrime_fixed {n : ℕ} (hg : Good n) : Fixed n (fixedPrime n) := by
  have he := good_exists_fixed hg
  simpa [fixedPrime,he] using Classical.choose_spec he

lemma fixedPrime_eq {n p : ℕ} (hg : Good n) (hf : Fixed n p) : fixedPrime n = p :=
  fixed_unique (fixedPrime_fixed hg) hf

lemma good_small_or_high {n : ℕ} (hg : Good n) : Small n ∨ High n := by
  obtain ⟨p,hp⟩ := good_exists_fixed hg
  by_cases h5 : 5 ≤ p
  · exact Or.inr ⟨p,h5,hp⟩
  · left
    have hp3 : p ≤ 3 := by have := hp.1; interval_cases p <;> norm_num at *
    have hc : p.primeCounting ≤ 2 := by
      have hm := Nat.monotone_primeCounting hp3
      have h3 : Nat.primeCounting 3 = 2 := by decide
      omega
    have hlen : (bigFactors n).length ≤ (gtFactors n p).length := by
      unfold bigFactors gtFactors
      simp only [← List.countP_eq_length_filter]
      apply List.countP_mono_left
      intro x _ hx
      simp only [decide_eq_true_eq] at hx ⊢
      omega
    have := hp.2.1
    exact show (bigFactors n).length ≤ 1 by omega

lemma fixed_pos {n p : ℕ} (hf : Fixed n p) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst n
  have hp := hf.1.two_le
  have hle := hf.2.2
  simp [geFactors] at hle
  omega

lemma ge_length_le_gt {n p q : ℕ} (hpq : p < q) :
    (geFactors n q).length ≤ (gtFactors n p).length := by
  unfold geFactors gtFactors
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

lemma reduced_fixed_bounds {n p : ℕ} (hf : Fixed n p) :
    (gtFactors (n / p) p).length < p.primeCounting ∧
      p.primeCounting ≤ (geFactors (n / p) p).length + 1 := by
  have hdiv := fixed_dvd hf
  have hn := fixed_pos hf
  have hq : n / p ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn hdiv) hf.1.pos)
  have he : p * (n / p) = n := Nat.mul_div_cancel' hdiv
  have hperm := Nat.perm_primeFactorsList_mul hf.1.ne_zero hq
  rw [he,Nat.primeFactorsList_prime hf.1] at hperm
  have hgt := (hperm.filter (fun q => p < q)).length_eq
  have hge := (hperm.filter (fun q => p ≤ q)).length_eq
  simp only [List.filter_append,List.filter_cons,List.filter_nil,lt_self_iff_false,
    decide_false,Bool.false_eq_true,ite_false,List.nil_append] at hgt
  simp only [List.filter_cons,le_refl,
    decide_true,ite_true,List.cons_append,List.nil_append,List.length_cons] at hge
  obtain ⟨_,hf1,hf2⟩ := hf
  dsimp [gtFactors] at hf1
  dsimp [geFactors] at hf2
  dsimp [gtFactors,geFactors]
  omega

lemma quotient_injective {n m p q : ℕ} (hp : Fixed n p) (hq : Fixed m q)
    (he : n / p = m / q) : n = m := by
  have hp' := reduced_fixed_bounds hp
  have hq' := reduced_fixed_bounds hq
  have heq : p = q := by
    rcases lt_trichotomy p q with hlt | heq | hgt
    · have hlen := ge_length_le_gt (n := n / p) hlt
      have hcount := primeCounting_strict hlt hq.1
      rw [he] at hlen hp'
      omega
    · exact heq
    · have hlen := ge_length_le_gt (n := m / q) hgt
      have hcount := primeCounting_strict hgt hp.1
      rw [← he] at hlen hq'
      omega
  subst q
  have hn := Nat.mul_div_cancel' (fixed_dvd hp)
  have hm := Nat.mul_div_cancel' (fixed_dvd hq)
  rw [he] at hn
  omega

lemma fixedPrime_fixed_of_high {n : ℕ} (hh : High n) : Fixed n (fixedPrime n) := by
  have he : ∃ p, Fixed n p := by obtain ⟨p,_,hp⟩ := hh; exact ⟨p,hp⟩
  simpa [fixedPrime,he] using Classical.choose_spec he

lemma fixedPrime_ge_five {n : ℕ} (hh : High n) : 5 ≤ fixedPrime n := by
  obtain ⟨p,hp,hfix⟩ := hh
  have he := fixed_unique (fixedPrime_fixed_of_high ⟨p,hp,hfix⟩) hfix
  omega

lemma compress_inj {n m : ℕ} (hn : High n) (hm : High m)
    (he : compress n = compress m) : n = m :=
  quotient_injective (fixedPrime_fixed_of_high hn) (fixedPrime_fixed_of_high hm) he

lemma high_compress_pos {n : ℕ} (hn : High n) : 0 < compress n := by
  have hf := fixedPrime_fixed_of_high hn
  exact Nat.div_pos (Nat.le_of_dvd (fixed_pos hf) (fixed_dvd hf)) hf.1.pos

lemma high_mul_compress_le {n : ℕ} (hn : High n) : 5 * compress n ≤ n := by
  have hf := fixedPrime_fixed_of_high hn
  calc
    5 * compress n ≤ fixedPrime n * compress n := Nat.mul_le_mul_right _ (fixedPrime_ge_five hn)
    _ = n := Nat.mul_div_cancel' (fixed_dvd hf)

end OEISA352824Proof

end

section

namespace OEISA352824Proof

theorem prime_eq_two_or_three {p : ℕ} (hp : p.Prime) (hle : p ≤ 3) :
    p = 2 ∨ p = 3 := by
  have := hp.two_le
  omega

theorem prod_two_three (l : List ℕ) (hl : ∀ p ∈ l, p = 2 ∨ p = 3) :
    ∃ a b : ℕ, l.prod = 2 ^ a * 3 ^ b := by
  induction l with
  | nil => exact ⟨0, 0, by simp⟩
  | cons p l ih =>
    obtain ⟨a, b, hab⟩ := ih (fun q hq => hl q (by simp [hq]))
    rcases hl p (by simp) with rfl | rfl
    · exact ⟨a + 1, b, by simp [hab, pow_succ]; ring⟩
    · exact ⟨a, b + 1, by simp [hab, pow_succ]; ring⟩

theorem small_list_factorization (l : List ℕ) (hp : ∀ p ∈ l, p.Prime)
    (hl : (l.filter (fun p => 3 < p)).length ≤ 1) :
    ∃ a b q : ℕ, l.prod = 2 ^ a * 3 ^ b * q ∧ (q = 1 ∨ q.Prime) := by
  induction l with
  | nil => exact ⟨0, 0, 1, by simp⟩
  | cons p l ih =>
    have hpl : ∀ q ∈ l, q.Prime := fun q hq => hp q (by simp [hq])
    by_cases hbig : 3 < p
    · have hz : l.filter (fun q => 3 < q) = [] := by
        simpa [hbig] using hl
      have hsmall : ∀ q ∈ l, q = 2 ∨ q = 3 := by
        intro q hq
        apply prime_eq_two_or_three (hpl q hq)
        by_contra h
        have hmem : q ∈ l.filter (fun q => 3 < q) := by simp [hq, show 3 < q by omega]
        simp [hz] at hmem
      obtain ⟨a, b, hab⟩ := prod_two_three l hsmall
      exact ⟨a, b, p, by simp [hab, Nat.mul_comm], Or.inr (hp p (by simp))⟩
    · have htail : (l.filter (fun q => 3 < q)).length ≤ 1 := by
        simpa [List.filter_cons, hbig] using hl
      obtain ⟨a, b, q, hab, hq⟩ := ih hpl htail
      rcases prime_eq_two_or_three (hp p (by simp)) (by omega) with rfl | rfl
      · refine ⟨a + 1, b, q, ?_, hq⟩
        simp [hab, pow_succ]
        ring
      · refine ⟨a, b + 1, q, ?_, hq⟩
        simp [hab, pow_succ]
        ring

theorem small_factorization {n : ℕ} (hn : 0 < n) (h : Small n) :
    ∃ a b q : ℕ, n = 2 ^ a * 3 ^ b * q ∧ (q = 1 ∨ q.Prime) := by
  obtain ⟨a, b, q, hab, hq⟩ := small_list_factorization n.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) h
  exact ⟨a, b, q, (Nat.prod_primeFactorsList hn.ne').symm.trans hab, hq⟩

theorem small_factorization_bounded {n : ℕ} (hn : 0 < n) (h : Small n)
    (h64 : ¬64 ∣ n) (h729 : ¬729 ∣ n) :
    ∃ a b q : ℕ, a < 6 ∧ b < 6 ∧
      n = 2 ^ a * 3 ^ b * q ∧ (q = 1 ∨ q.Prime) := by
  obtain ⟨a, b, q, hab, hq⟩ := small_factorization hn h
  have ha : a < 6 := by
    by_contra hle
    have hd : (2 : ℕ) ^ 6 ∣ 2 ^ a := pow_dvd_pow 2 (by omega)
    apply h64
    rw [hab]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simpa using hd) _) _
  have hb : b < 6 := by
    by_contra hle
    have hd : (3 : ℕ) ^ 6 ∣ 3 ^ b := pow_dvd_pow 3 (by omega)
    apply h729
    rw [hab]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa using hd) _) _
  exact ⟨a, b, q, ha, hb, hab, hq⟩

end OEISA352824Proof

end

section

open scoped BigOperators
namespace OEISA352824Proof

private def multiples (N d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => d ∣ n)

private lemma multiples_card (N d : ℕ) : (multiples N d).card = N / d := by
  have h : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [multiples, h, Nat.Ioc_filter_dvd_card_eq_div]

private def boundedProducts (N : ℕ) : Finset ℕ :=
  (((Finset.range 6) ×ˢ (Finset.range 6)) ×ˢ
    insert 1 (Nat.primesLE N)).image
    (fun x => 2 ^ x.1.1 * 3 ^ x.1.2 * x.2)

private lemma boundedProducts_card (N : ℕ) :
    (boundedProducts N).card ≤ 36 * (Nat.primeCounting N + 1) := by
  calc
    (boundedProducts N).card ≤
        (((Finset.range 6) ×ˢ (Finset.range 6)) ×ˢ
          insert 1 (Nat.primesLE N)).card := Finset.card_image_le
    _ ≤ 36 * (Nat.primeCounting N + 1) := by
      simp only [Finset.card_product, Finset.card_range]
      have h := Finset.card_insert_le 1 (Nat.primesLE N)
      simpa using Nat.mul_le_mul_left 36 h

private lemma low_mem_cover (N n : ℕ) (hn : n ∈ Finset.Icc 1 N)
    (hrep : ∃ a b q : ℕ, n = 2 ^ a * 3 ^ b * q ∧ (q = 1 ∨ q.Prime)) :
    n ∈ multiples N 64 ∪ multiples N 729 ∪ boundedProducts N := by
  rcases hrep with ⟨a, b, q, heq, hq⟩
  by_cases ha : 6 ≤ a
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨hn, ?_⟩
    have hpow : 2 ^ 6 ∣ 2 ^ a := pow_dvd_pow 2 ha
    rw [heq]
    exact (show 64 ∣ 2 ^ a by norm_num at hpow ⊢; exact hpow).trans
      (dvd_mul_of_dvd_left (dvd_mul_right (2 ^ a) (3 ^ b)) q)
  by_cases hb : 6 ≤ b
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨hn, ?_⟩
    have hpow : 3 ^ 6 ∣ 3 ^ b := pow_dvd_pow 3 hb
    rw [heq]
    exact (show 729 ∣ 3 ^ b by norm_num at hpow ⊢; exact hpow).trans
      (dvd_mul_of_dvd_left (dvd_mul_left (3 ^ b) (2 ^ a)) q)
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨((a, b), q), ?_, heq.symm⟩
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_insert]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases hq with rfl | hq
  · exact Or.inl rfl
  · right
    apply Nat.mem_primesLE.mpr
    refine ⟨?_, hq⟩
    have hfac : 1 ≤ 2 ^ a * 3 ^ b := by
      have hpos : 0 < 2 ^ a * 3 ^ b := by positivity
      omega
    have hqn : q ≤ n := by
      rw [heq]
      simpa using Nat.mul_le_mul_right q hfac
    exact hqn.trans (Finset.mem_Icc.mp hn).2

/-- A finite bound for the integers expressible as a power of two times a power of
three times either one or a prime. -/
theorem low_count_le (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hrep : ∀ n ∈ S, ∃ a b q : ℕ,
      n = 2 ^ a * 3 ^ b * q ∧ (q = 1 ∨ q.Prime)) :
    S.card ≤ 2 * (N / 64) + 36 * (Nat.primeCounting N + 1) := by
  have hsub : S ⊆ multiples N 64 ∪ multiples N 729 ∪ boundedProducts N :=
    fun n hn => low_mem_cover N n (hS hn) (hrep n hn)
  have hd : N / 729 ≤ N / 64 :=
    Nat.div_le_div_left (by norm_num : 64 ≤ 729) (by norm_num)
  calc
    S.card ≤ (multiples N 64 ∪ multiples N 729 ∪ boundedProducts N).card :=
      Finset.card_le_card hsub
    _ ≤ (multiples N 64).card + (multiples N 729).card + (boundedProducts N).card :=
      le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ N / 64 + N / 729 + 36 * (Nat.primeCounting N + 1) := by
      rw [multiples_card, multiples_card]
      exact Nat.add_le_add_left (boundedProducts_card N) _
    _ ≤ 2 * (N / 64) + 36 * (Nat.primeCounting N + 1) := by omega

end OEISA352824Proof

end

section

namespace OEISA352824Proof

open Finset
open scoped Classical

lemma high_card_le (N : ℕ)
    (hinj : Set.InjOn compress {n | High n})
    (hpos : ∀ n, High n → 0 < compress n)
    (hmul : ∀ n, High n → 5 * compress n ≤ n) :
    ((Finset.Icc 1 N).filter High).card ≤ N / 5 := by
  classical
  have h := Finset.card_le_card_of_injOn compress
    (s := (Finset.Icc 1 N).filter High) (t := Finset.Icc 1 (N / 5))
    (by
      intro n hn
      obtain ⟨hn, hhigh⟩ := Finset.mem_filter.mp hn
      have hn' := Finset.mem_Icc.mp hn
      apply Finset.mem_Icc.mpr
      exact ⟨hpos n hhigh, (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).2
        (by simpa [Nat.mul_comm] using (hmul n hhigh).trans hn'.2)⟩)
    (by
      intro n hn m hm he
      exact hinj (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hm).2 he)
  simpa using h

lemma cumulative_bound_of_properties
    (ha : ∀ n, a n ≤ 1)
    (hsplit : ∀ n, Good n → Small n ∨ High n)
    (hsmall : ∀ N, ((Finset.Icc 1 N).filter Small).card ≤
      2 * (N / 64) + 36 * (Nat.primeCounting N + 1))
    (hinj : Set.InjOn compress {n | High n})
    (hpos : ∀ n, High n → 0 < compress n)
    (hmul : ∀ n, High n → 5 * compress n ≤ n) :
    ∀ N, ∑ n ∈ Finset.Icc 1 N, a n ≤
      N / 5 + 2 * (N / 64) + 36 * (Nat.primeCounting N + 1) := by
  classical
  intro N
  have hsum : (∑ n ∈ Finset.Icc 1 N, a n) ≤
      ((Finset.Icc 1 N).filter Small).card + ((Finset.Icc 1 N).filter High).card := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    have han := ha n
    by_cases hg : Good n
    · rcases hsplit n hg with hs | hh
      · simp only [if_pos hs]
        omega
      · simp only [if_pos hh]
        omega
    · have hz : a n = 0 := by unfold Good at hg; omega
      simp only [hz]
      positivity
  have hhi := high_card_le N hinj hpos hmul
  have hlo := hsmall N
  omega

end OEISA352824Proof

end

section

open Filter
open scoped Topology

namespace OEISA352824Proof

lemma prime_density_zero :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hlim := hlog.const_div_atTop (Real.log 4 + 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [hup, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    simp only [Nat.floor_natCast] at hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    apply (div_le_iff₀ hnR).2
    calc
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * n / Real.log n := hn
      _ = ((Real.log 4 + 1) / Real.log n) * n := by ring

lemma density_majorant_limit :
    Tendsto (fun n : ℕ => (1 / 5 + 1 / 32 : ℝ) +
      36 * ((Nat.primeCounting n : ℝ) + 1) / (n : ℝ))
      atTop (𝓝 (1 / 5 + 1 / 32 : ℝ)) := by
  have hsmall : Tendsto (fun n : ℕ => ((Nat.primeCounting n : ℝ) + 1) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [zero_add, add_div] using
      prime_density_zero.add tendsto_one_div_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x := (1 / 5 + 1 / 32 : ℝ))).add (hsmall.const_mul 36)
  simpa only [mul_zero, add_zero, mul_div_assoc] using h

lemma density_le_majorant {s : ℕ → ℕ}
    (h : ∀ n, s n ≤ n / 5 + 2 * (n / 64) + 36 * (Nat.primeCounting n + 1)) :
    ∀ᶠ n : ℕ in atTop, (s n : ℝ) / (n : ℝ) ≤
      (1 / 5 + 1 / 32 : ℝ) + 36 * ((Nat.primeCounting n : ℝ) + 1) / (n : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (s n : ℝ) ≤ ((n / 5 : ℕ) : ℝ) +
      2 * ((n / 64 : ℕ) : ℝ) + 36 * ((Nat.primeCounting n : ℝ) + 1) := by
    exact_mod_cast h n
  have h5 : ((n / 5 : ℕ) : ℝ) ≤ (n : ℝ) / 5 := Nat.cast_div_le
  have h64 : ((n / 64 : ℕ) : ℝ) ≤ (n : ℝ) / 64 := Nat.cast_div_le
  apply (div_le_iff₀ hnR).2
  calc
    (s n : ℝ) ≤ (n : ℝ) / 5 + 2 * ((n : ℝ) / 64) +
        36 * ((Nat.primeCounting n : ℝ) + 1) := by linarith
    _ = ((1 / 5 + 1 / 32 : ℝ) +
        36 * ((Nat.primeCounting n : ℝ) + 1) / (n : ℝ)) * n := by
      field_simp
      ring

theorem not_quarter_of_count_bound (s : ℕ → ℕ)
    (h : ∀ n, s n ≤ n / 5 + 2 * (n / 64) + 36 * (Nat.primeCounting n + 1)) :
    ¬ Tendsto (fun n : ℕ => (s n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 4 : ℝ)) := by
  intro hquarter
  have hle := le_of_tendsto_of_tendsto hquarter density_majorant_limit
    (density_le_majorant h)
  norm_num at hle

end OEISA352824Proof

end

section

namespace OEISA352824Proof

open scoped Classical

theorem cumulative_bound (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n ≤
      N / 5 + 2 * (N / 64) + 36 * (Nat.primeCounting N + 1) := by
  apply cumulative_bound_of_properties a_le_one
    (fun _ h => good_small_or_high h) ?_
    (fun _ hn _ hm h => compress_inj hn hm h)
    (fun _ h => high_compress_pos h)
    (fun _ h => high_mul_compress_le h) N
  intro M
  apply low_count_le M ((Finset.Icc 1 M).filter Small)
    (fun _ h => (Finset.mem_filter.mp h).1)
  intro n hn
  obtain ⟨hn, hs⟩ := Finset.mem_filter.mp hn
  exact small_factorization (Finset.mem_Icc.mp hn).1 hs

theorem disproof : ¬ Filter.Tendsto
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (OMA.S_oeis_a352824.a n : ℝ)) / (N : ℝ))
    Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have h := not_quarter_of_count_bound
    (fun N => ∑ n ∈ Finset.Icc 1 N, a n) cumulative_bound
  simpa only [Nat.cast_sum] using h

end OEISA352824Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352824.main) := by
  exact OEISA352824Proof.disproof
