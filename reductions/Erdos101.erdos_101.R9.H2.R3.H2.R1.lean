import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3
import Mathlib

/-! On a smaller collection of triple columns, enough four-point lines survive
to require all three of their other points to lie outside the selected columns. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1

open Finset
open scoped Classical

/-- Discard every line that fails to contain exactly one red point. At a red
point q we lose at most one line per red point outside q's vertical column. -/
def H1 : Prop :=
  ∀ (R L : Finset (ℝ × ℝ)) (q : ℝ × ℝ), q ∈ R →
    let onLine := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
    let clean := L.filter fun l => (R.filter (onLine l)).card = 1
    (L.filter (fun l => onLine l q)).card ≤
      (clean.filter (fun l => onLine l q)).card + (R.filter (fun r => r.1 ≠ q.1)).card

theorem pencil_loss : H1 := by
  classical
  intro R L q hq
  let onLine := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  let through := L.filter fun l => onLine l q
  let clean := L.filter fun l => (R.filter (onLine l)).card = 1
  let kept := clean.filter fun l => onLine l q
  let other := R.filter fun r => r.1 ≠ q.1
  let joinPoints := fun r : ℝ × ℝ =>
    let m := (r.2 - q.2) / (r.1 - q.1)
    (m, q.2 - m * q.1)
  change through.card ≤ kept.card + other.card
  have cover : through ⊆ kept ∪ other.image joinPoints := by
    intro l hl
    obtain ⟨hlL, hlq⟩ := mem_filter.mp hl
    by_cases good : (R.filter (onLine l)).card = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hlL, good⟩, hlq⟩)
    · have second : ∃ r ∈ R, onLine l r ∧ r ≠ q := by
        by_contra! no
        apply good
        have only : R.filter (onLine l) = {q} := by
          ext r
          simp only [mem_filter, mem_singleton]
          exact ⟨fun h => no r h.1 h.2, fun h => h ▸ ⟨hq, hlq⟩⟩
        rw [only, card_singleton]
      obtain ⟨r, hr, hlr, hrq⟩ := second
      change q.2 = l.1 * q.1 + l.2 at hlq
      change r.2 = l.1 * r.1 + l.2 at hlr
      have ne : r.1 ≠ q.1 := fun e => hrq (Prod.ext e (by simpa [e, hlq] using hlr))
      have slope : (r.2-q.2)/(r.1-q.1) = l.1 := by
        apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
        rw [hlr, hlq]
        ring
      apply mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨hr, ne⟩, ?_⟩)
      apply Prod.ext
      · exact slope
      · change q.2 - (r.2-q.2)/(r.1-q.1) * q.1 = l.2
        rw [slope, hlq]
        ring
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

/-- A point outside a set E meeting every selected line lies on at most |E|
selected lines. Thus every column with a point above this threshold contains
a member of E. This handles the small-transversal case for every density. -/
theorem columns_of_transversal (S L : Finset (ℝ × ℝ)) (C : Finset ℝ)
    (E : Finset (ℝ × ℝ)) (a : ℝ) (size : (E.card : ℝ) ≤ a)
    (marked : ∀ x ∈ C, ∃ q ∈ S, q.1 = x)
    (hit : ∀ l ∈ L, ∃ p ∈ E, p.2 = l.1*p.1+l.2)
    (rich : ∀ q ∈ S, q.1 ∈ C → a < ((L.filter
      (fun l => q.2 = l.1*q.1+l.2)).card : ℝ)) : (C.card : ℝ) ≤ a := by
  classical
  have subset : C ⊆ E.image Prod.fst := by
    intro x hx
    obtain ⟨q, hqS, rfl⟩ := marked x hx
    by_contra outside
    have qout : q ∉ E := fun h => outside (mem_image_of_mem _ h)
    let onLine := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1+l.2
    let R := insert q E
    let clean := L.filter fun l => (R.filter (onLine l)).card = 1
    have empty : (clean.filter (fun l => onLine l q)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨hc, hq⟩ := mem_filter.mp hl
      obtain ⟨hlL, hone⟩ := mem_filter.mp hc
      obtain ⟨p, hp, hpl⟩ := hit l hlL
      have qp : q ≠ p := fun e => qout (e ▸ hp)
      have both : ({q,p} : Finset (ℝ × ℝ)) ⊆ R.filter (onLine l) := by
        apply insert_subset
        · exact mem_filter.mpr ⟨mem_insert_self .., hq⟩
        · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_insert_of_mem hp, hpl⟩)
      have := card_le_card both
      rw [card_pair qp, hone] at this
      omega
    have other : (R.filter (fun p => p.1 ≠ q.1)) ⊆ E := by
      intro p hp
      obtain ⟨hr, diff⟩ := mem_filter.mp hp
      exact (mem_insert.mp hr).resolve_left (fun e => diff (congrArg Prod.fst e))
    have loss := pencil_loss R L q (mem_insert_self ..)
    change (L.filter (fun l => onLine l q)).card ≤
      (clean.filter (fun l => onLine l q)).card + (R.filter (fun p => p.1 ≠ q.1)).card at loss
    rw [empty, card_empty, zero_add] at loss
    have bound := loss.trans (card_le_card other)
    exact (not_lt_of_ge ((Nat.cast_le.mpr bound : ((L.filter (fun l => onLine l q)).card : ℝ) ≤ E.card).trans size)) (rich q hqS hx)
  exact (Nat.cast_le.mpr ((card_le_card subset).trans card_image_le)).trans size

namespace CubicSecants
open Finset
open scoped Classical

private theorem integral_slope (l : ℝ × ℝ) (a b : ℤ) (hne : a ≠ b)
    (ha : (a:ℝ)^3 = l.1*(a:ℝ)+l.2) (hb : (b:ℝ)^3 = l.1*(b:ℝ)+l.2) :
    ∃ m : ℤ, (m:ℝ)=l.1 := by
  refine ⟨a^2+a*b+b^2,?_⟩
  push_cast
  have ne : (a:ℝ)-(b:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply mul_right_cancel₀ ne
  calc
    ((a:ℝ)^2 + a*b + b^2) * (a-b) = (a:ℝ)^3 - (b:ℝ)^3 := by ring
    _ = l.1 * (a-b) := by rw [ha,hb]; ring

private theorem signed_divisor (u v a : ℤ) (l : ℝ × ℝ) (m : ℤ) (hm : (m:ℝ)=l.1)
    (hq : (v:ℝ) = l.1*(u:ℝ)+l.2) (ha : (a:ℝ)^3 = l.1*(a:ℝ)+l.2) :
    u-a ∣ u^3-v := by
  refine ⟨u^2+u*a+a^2-m, ?_⟩
  have eqR : (v:ℝ) - (a:ℝ)^3 = (m:ℝ)*((u:ℝ)-a) := by rw [hm,hq,ha]; ring
  have eq : v-a^3=m*(u-a) := by exact_mod_cast eqR
  linear_combination -eq

/-- All upper and lower signed divisors of u³-v account for the entire set of
cubic points hit by the lines. Distinct lines through (u,v) have disjoint
cubic supports when v differs from u³. -/
theorem cubic_secant_budget (U : Finset ℤ) (L : Finset (ℝ × ℝ)) (u v : ℤ)
    (off : u^3 ≠ v) (through : ∀ l ∈ L, (v:ℝ)=l.1*(u:ℝ)+l.2)
    (three : ∀ l ∈ L, 3 ≤ (U.filter (fun (a : ℤ) => (a:ℝ)^3 = l.1*(a:ℝ)+l.2)).card) :
    3*L.card ≤ 2*(u^3-v).natAbs.divisors.card := by
  classical
  let F := fun l : ℝ × ℝ => U.filter (fun (a : ℤ) => (a:ℝ)^3=l.1*(a:ℝ)+l.2)
  let D := (u^3-v).natAbs.divisors
  have reserve : L.biUnion F ⊆ (D.image fun (d : ℕ) => u+(d:ℤ)) ∪ (D.image fun (d : ℕ) => u-(d:ℤ)) := by
    intro a ha
    obtain ⟨l,hl,ha⟩ := mem_biUnion.mp ha
    obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1<3) (three l hl))
    obtain ⟨m,hm⟩ := integral_slope l b c ne (mem_filter.mp hb).2 (mem_filter.mp hc).2
    obtain ⟨q, hq⟩ := signed_divisor u v a l m hm (through l hl) (mem_filter.mp ha).2
    have hd : (u-a).natAbs ∈ D := Nat.mem_divisors.mpr ⟨⟨q.natAbs,by rw [hq,Int.natAbs_mul]⟩,
      Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr off)⟩
    by_cases le : u ≤ a
    · exact mem_union_left _ (mem_image.mpr ⟨(u-a).natAbs,hd,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(u-a).natAbs,hd,by omega⟩)
  have dis : (L : Set (ℝ × ℝ)).PairwiseDisjoint F := by
    intro l hl m hm ne
    apply disjoint_left.mpr
    intro a hal ham
    have xl := (mem_filter.mp hal).2
    have xm := (mem_filter.mp ham).2
    have ul := through l hl
    have um := through m hm
    have neq : (u:ℝ)-(a:ℝ)≠0 := by
      apply sub_ne_zero.mpr
      intro h
      have e : u=a := by exact_mod_cast h
      subst a
      apply off
      exact_mod_cast xl.trans ul.symm
    have slopes : l.1=m.1 := by
      apply mul_right_cancel₀ neq
      calc
        l.1*((u:ℝ)-a) = (v:ℝ)-(a:ℝ)^3 := by rw [xl,ul]; ring
        _ = m.1*((u:ℝ)-a) := by rw [xm,um]; ring
    exact ne (Prod.ext slopes (by rw [slopes] at ul; linarith))
  calc
    3*L.card = ∑ _l ∈ L, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ l ∈ L, (F l).card := sum_le_sum fun l hl => three l hl
    _ = (L.biUnion F).card := (card_biUnion dis).symm
    _ ≤ _ := (card_le_card reserve).trans <| (card_union_le ..).trans <| by
      have hp : (D.image fun (d : ℕ) => u+(d:ℤ)).card ≤ D.card := card_image_le
      have hn : (D.image fun (d : ℕ) => u-(d:ℤ)).card ≤ D.card := card_image_le
      change _ ≤ 2*D.card
      omega

end CubicSecants

namespace CubicSecants
open Finset Filter

private theorem polynomial_absorption (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ e : ℕ, (e+1)^k ≤ C*2^e := by
  have asym := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) k
    (by norm_num : (1:ℝ)<2)).bound zero_lt_one
  obtain ⟨M, hM⟩ := eventually_atTop.1 asym
  refine ⟨(M+2)^k+2, by omega, ?_⟩
  intro e
  by_cases h : M ≤ e+1
  · have h' := hM (e+1) h
    change ‖((e+1:ℕ):ℝ)^k‖ ≤ 1*‖(2:ℝ)^(e+1)‖ at h'
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h'
    have hn : (e+1)^k ≤ 2^(e+1) := by exact_mod_cast h'
    rw [pow_succ, Nat.mul_comm] at hn
    exact hn.trans (Nat.mul_le_mul_right _ (by omega))
  · have hp : (e+1)^k ≤ (M+2)^k := Nat.pow_le_pow_left (by omega) _
    have hpos : 0 < 2^e := by positivity
    exact hp.trans ((by omega : (M+2)^k ≤ (M+2)^k+2).trans
      (Nat.le_mul_of_pos_right _ hpos))

/-- Each fixed positive power of the divisor count is bounded by a constant
times the input. The constant is independent of its factorization. -/
theorem divisor_powers (k : ℕ) : ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 →
    n.divisors.card^k ≤ C*n := by
  classical
  obtain ⟨c, hc, exps⟩ := polynomial_absorption k
  refine ⟨c^(2^k), ?_⟩
  intro n hn
  let bound (p : ℕ) := if p < 2^k then c else 1
  have component (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p+1)^k ≤ bound p * p^n.factorization p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    change (e+1)^k ≤ bound p * p^e
    by_cases small : p < 2^k
    · simpa [bound,small] using (exps e).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left prime.two_le e))
    · simp only [bound,if_neg small,one_mul]
      have ee : e+1 ≤ 2^e := by
        induction e with
        | zero => decide
        | succ e ih => rw [pow_succ]; omega
      calc
        (e+1)^k ≤ (2^e)^k := Nat.pow_le_pow_left ee _
        _ = (2^k)^e := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
        _ ≤ p^e := Nat.pow_le_pow_left (Nat.le_of_not_gt small) _
  have coeff : (∏ p ∈ n.primeFactors, bound p) ≤ c^(2^k) := by
    let t := n.primeFactors.filter (fun p => p < 2^k)
    have hcard : t.card ≤ 2^k := by
      have ht : t ⊆ range (2^k) := fun _ h => mem_range.mpr (mem_filter.mp h).2
      simpa using card_le_card ht
    have eq : (∏ p ∈ n.primeFactors, bound p) = ∏ _p ∈ t, c := by
      change _ = ∏ _p ∈ n.primeFactors.filter (fun p => p<2^k), c
      rw [Finset.prod_filter]
    rw [eq,prod_const]
    exact Nat.pow_le_pow_right hc hcard
  calc
    n.divisors.card^k = ∏ p ∈ n.primeFactors, (n.factorization p+1)^k := by
      rw [Nat.card_divisors hn,prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (bound p * p^n.factorization p) := prod_le_prod' component
    _ = (∏ p ∈ n.primeFactors, bound p)*n := by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right n coeff

end CubicSecants

namespace CubicSecants
open Finset

/-- For every integer B and positive J, a single off-cubic center whose
vertical displacement from y = x³ is at most n^B lies on fewer than n/J
three-point secants of the integer cubic once n is large enough. -/
theorem few_secants_of_polynomial_height (B J : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (U : Finset ℤ) (L : Finset (ℝ × ℝ)) (u v : ℤ),
      u^3 ≠ v → (u^3-v).natAbs ≤ n^B →
      (∀ l ∈ L, (v:ℝ)=l.1*(u:ℝ)+l.2) →
      (∀ l ∈ L, 3 ≤ (U.filter (fun (a : ℤ) => (a:ℝ)^3 = l.1*(a:ℝ)+l.2)).card) →
      J*L.card < n := by
  obtain ⟨C,hC⟩ := divisor_powers (B+1)
  let A := (2*J)^(B+1)*C
  refine ⟨A+1, ?_⟩
  intro n hn U L u v hoff hheight hthrough hthree
  let d := (u^3-v).natAbs
  have hd : d ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hoff)
  have sec := cubic_secant_budget U L u v hoff hthrough hthree
  change 3*L.card ≤ 2*d.divisors.card at sec
  by_contra! contra
  have hL : L.card ≤ 2*d.divisors.card := by omega
  have hN : n ≤ (2*J)*d.divisors.card := by
    calc
      n ≤ J*L.card := contra
      _ ≤ J*(2*d.divisors.card) := Nat.mul_le_mul_left J hL
      _ = _ := by ring
  have bound : n^(B+1) ≤ A*n^B := calc
    n^(B+1) ≤ ((2*J)*d.divisors.card)^(B+1) := Nat.pow_le_pow_left hN _
    _ = (2*J)^(B+1)*d.divisors.card^(B+1) := mul_pow _ _ _
    _ ≤ (2*J)^(B+1)*(C*n^B) := Nat.mul_le_mul_left _ ((hC d hd).trans (Nat.mul_le_mul_left _ hheight))
    _ = A*n^B := by simp only [A]; ring
  rw [pow_succ,mul_comm (n^B) n] at bound
  have np : 0<n := by omega
  have h := Nat.le_of_mul_le_mul_right bound (pow_pos np _)
  omega

/-- Real-density version of the same estimate, uniform in the cubic support. -/
theorem secants_sublinear (B : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (U : Finset ℤ) (L : Finset (ℝ × ℝ)) (u v : ℤ),
      u^3 ≠ v → (u^3-v).natAbs ≤ n^B →
      (∀ l ∈ L, (v:ℝ)=l.1*(u:ℝ)+l.2) →
      (∀ l ∈ L, 3 ≤ (U.filter (fun (a : ℤ) => (a:ℝ)^3 = l.1*(a:ℝ)+l.2)).card) →
      (L.card : ℝ) < δ*n := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/δ)
  have hscale : 1 ≤ δ*J := by
    have h := (div_lt_iff₀ hδ).mp hJ
    linarith
  obtain ⟨N,hN⟩ := few_secants_of_polynomial_height B J
  refine ⟨N, ?_⟩
  intro n hn U L u v hoff hheight hthrough hthree
  have small := hN n hn U L u v hoff hheight hthrough hthree
  have realLt : (J:ℝ)*L.card<n := by exact_mod_cast small
  have hs := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg L.card : (0:ℝ)≤_)
  nlinarith [mul_lt_mul_of_pos_left realLt hδ]

end CubicSecants

/-- The residual geometry only involves four-point lines with one point on the
selected columns and the other three on unselected columns. Every small
set of marked or unmarked points also misses a selected line. The solver may
choose any fixed exponent B: the three other points cannot all lie on one
integer cubic model in every line through a marked integral center of height n^B. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 35*(8*ε)^2 < 3 → ∃ B K : ℕ, ∀ (S L : Finset (ℝ × ℝ)) (D : Finset ℝ),
    (∀ x : ℝ, (S.filter (fun q => q.1 = x)).card ≤ 3) →
    (∀ x ∈ D, (S.filter (fun q => q.1 = x)).card = 3) →
    (∀ m b : ℝ, (S.filter (fun q => q.2 = m * q.1 + b)).card ≤ 4) →
    (∀ l ∈ L, (S.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4) →
    (∀ l ∈ L, (S.filter (fun q => q.1 ∈ D ∧ q.2 = l.1 * q.1 + l.2)).card = 1) →
    (∀ q ∈ S, q.1 ∈ D → ε * S.card + K <
      ((L.filter (fun l => q.2 = l.1 * q.1 + l.2)).card : ℝ)) →
    (∀ E ⊆ S, (E.card : ℝ) ≤ ε * S.card + K → ∃ l ∈ L,
      ∀ p ∈ E, p.2 ≠ l.1 * p.1 + l.2) →
    (∀ B ⊆ S, 5 ≤ B.card → ∀ M ⊆ L,
      8 * (∑ l ∈ M, (B.filter fun p => p.2=l.1*p.1+l.2).card) ≤ 18*M.card+B.card^2) →
    (∀ (u v : ℤ), ((u:ℝ),(v:ℝ)) ∈ S → (u:ℝ) ∈ D → u^3 ≠ v →
      (u^3-v).natAbs ≤ S.card^B → ∀ U : Finset ℤ,
      ∃ l ∈ L, (v:ℝ)=l.1*(u:ℝ)+l.2 ∧
        (U.filter (fun (a : ℤ) => (a:ℝ)^3=l.1*(a:ℝ)+l.2)).card < 3) →
    (D.card : ℝ) ≤ ε * S.card + K

/-- A weighted incidence bound for arbitrary affine graphs and a point set with
no five collinear. It applies to every subfamily and every point subset of size
at least five. Lines carrying three points still contribute to the estimate. -/
def H3 : Prop :=
  ∀ (B M : Finset (ℝ × ℝ)), 5 ≤ B.card →
    (∀ x : ℝ, (B.filter (fun p => p.1=x)).card ≤ 3) →
    (∀ m b : ℝ, (B.filter (fun p => p.2=m*p.1+b)).card ≤ 4) →
    8 * (∑ l ∈ M, (B.filter fun p => p.2=l.1*p.1+l.2).card) ≤ 18*M.card+B.card^2

/-- The weighted estimate settles the original column problem for
every positive density at least sqrt(3/35), with the uniform constant 5. -/
theorem improved_density (weightBound : H3) (δ : ℝ) (hδ : 0 < δ) (enough : 3 ≤ 35*δ^2)
    (S L : Finset (ℝ × ℝ)) (C : Finset ℝ)
    (cap : ∀ x : ℝ, (S.filter (fun q => q.1=x)).card ≤ 3)
    (columns : ∀ x ∈ C, (S.filter (fun q => q.1=x)).card = 3)
    (graphs : ∀ m b : ℝ, (S.filter (fun q => q.2=m*q.1+b)).card ≤ 4)
    (four : ∀ l ∈ L, (S.filter fun q => q.2=l.1*q.1+l.2).card = 4)
    (rich : ∀ q ∈ S, q.1 ∈ C → δ*S.card+5 < ((L.filter fun l => q.2=l.1*q.1+l.2).card : ℝ)) :
    (C.card : ℝ) ≤ δ*S.card+5 := by
  classical
  let R := S.filter fun q => q.1 ∈ C
  let F := fun x : ℝ => S.filter fun q => q.1=x
  have same : C.biUnion F = R := by ext p; simp [F,R,and_comm]
  have dis : (C : Set ℝ).PairwiseDisjoint F := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro p hp hq
    exact ne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  have rc : R.card=3*C.card := by
    rw [← same, card_biUnion dis, sum_congr rfl (fun x hx => columns x hx)]
    simp [Nat.mul_comm]
  have sub : R ⊆ S := filter_subset ..
  have dn : 0 ≤ δ*(S.card:ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
  by_contra! many
  have c5 : 5 < C.card := by exact_mod_cast (show (5:ℝ)<C.card by linarith)
  have rs := card_le_card sub
  have r5 : 5 ≤ R.card := by omega
  have s5 : 5 ≤ S.card := by omega
  let deg := fun p : ℝ × ℝ => (L.filter fun l => p.2=l.1*p.1+l.2).card
  let k := fun l : ℝ × ℝ => (R.filter fun p => p.2=l.1*p.1+l.2).card
  have incid : ∑ p ∈ R, deg p = ∑ l ∈ L, k l := by simp only [deg,k,card_filter]; rw [sum_comm]
  have fb := weightBound S L s5 cap graphs
  have allFour : (∑ l ∈ L, (S.filter fun p => p.2=l.1*p.1+l.2).card) = 4*L.card := by
    rw [sum_congr rfl (fun l hl => four l hl)]
    simp [Nat.mul_comm]
  rw [allFour, pow_two] at fb
  have big : 14*L.card ≤ S.card*S.card := by omega
  have lower : (R.card:ℝ)*(δ * S.card+5) ≤ ∑ p ∈ R, (deg p : ℝ) := by
    calc
      _ = ∑ _p ∈ R, (δ * S.card+5) := by simp [mul_add]
      _ ≤ _ := sum_le_sum fun p hp => (rich p (mem_filter.mp hp).1 (mem_filter.mp hp).2).le
  have vertR (x : ℝ) : (R.filter fun p => p.1=x).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ sub)).trans (cap x)
  have graphsR (m b : ℝ) : (R.filter fun p => p.2=m*p.1+b).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ sub)).trans (graphs m b)
  have weight := weightBound R L r5 vertR graphsR
  change 8 * ∑ l ∈ L, k l ≤ _ at weight
  rw [← incid] at weight
  have wr : 8 * ∑ p ∈ R, (deg p:ℝ) ≤ 18*(L.card:ℝ)+(R.card:ℝ)^2 := by exact_mod_cast weight
  have br : 14*(L.card:ℝ) ≤ (S.card:ℝ)*(S.card:ℝ) := by exact_mod_cast big
  have rb : (R.card:ℝ) ≤ S.card := by exact_mod_cast rs
  have rcR : (R.card:ℝ)=3*C.card := by exact_mod_cast rc
  have hi : 3*δ*(S.card:ℝ) ≤ R.card := by linarith
  have quarter : 1/4 ≤ δ := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0<(1:ℝ)/4+δ by linarith)]
  have slope : 0 ≤ 56*δ*(S.card:ℝ)-7*((R.card:ℝ)+3*δ*(S.card:ℝ)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr quarter) (Nat.cast_nonneg S.card : (0:ℝ)≤_)]
  have growth := mul_nonneg (sub_nonneg.mpr hi) slope
  have scaled := mul_le_mul_of_nonneg_right enough (sq_nonneg (S.card:ℝ))
  have rp : 0 < (R.card:ℝ) := by exact_mod_cast (by omega : 0<R.card)
  nlinarith

private theorem other_rows (S : Finset (ℝ × ℝ)) (D : Finset ℝ) (q : ℝ × ℝ)
    (cap : ∀ x : ℝ, (S.filter (fun r => r.1 = x)).card ≤ 3) :
    ((S.filter (fun r => r.1 ∈ D)).filter (fun r => r.1 ≠ q.1)).card ≤ 3 * D.card := by
  classical
  let fiber := fun x : ℝ => S.filter fun r => r.1 = x
  have cover : ((S.filter (fun r => r.1 ∈ D)).filter fun r => r.1 ≠ q.1) ⊆ D.biUnion fiber := by
    intro p hp
    obtain ⟨hs, hd⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_biUnion.mpr ⟨p.1, hd, mem_filter.mpr ⟨hs, rfl⟩⟩
  calc
    _ ≤ (D.biUnion fiber).card := card_le_card cover
    _ ≤ ∑ x ∈ D, (fiber x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ D, 3 := sum_le_sum fun x _ => cap x
    _ = _ := by simp [Nat.mul_comm]

/-- Retain just over an eighth of the original degree threshold in columns.
The three points per selected column remove at most three pencil lines each. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R9_H2_R3.H2 := by
  classical
  intro loss residual weightBound δ hδ
  by_cases high : 3 ≤ 35*δ^2
  · exact ⟨5, improved_density weightBound δ hδ high⟩
  obtain ⟨B, K, bound⟩ := residual (δ / 8) (by positivity) (by
    rw [show 8*(δ/8)=δ by ring]
    exact lt_of_not_ge high)
  obtain ⟨N, sparse⟩ := CubicSecants.secants_sublinear B (δ/8) (by positivity)
  refine ⟨8 * (K+N+1), ?_⟩
  intro S L C cap full nonvert four rich
  by_contra! many
  have large : N ≤ S.card := by
    have colsub : C ⊆ S.image Prod.fst := by
      intro x hx
      have nonempty : 0 < (S.filter (fun q => q.1=x)).card := by rw [full x hx]; decide
      obtain ⟨q,hq⟩ := card_pos.mp nonempty
      obtain ⟨hqS,hqx⟩ := mem_filter.mp hq
      exact mem_image.mpr ⟨q,hqS,hqx⟩
    have cols : C.card ≤ S.card := (card_le_card colsub).trans card_image_le
    have realCols : (C.card:ℝ) ≤ S.card := by exact_mod_cast cols
    have nonneg := mul_nonneg hδ.le (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)
    push_cast at many
    exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N] : (N:ℝ) ≤ S.card)
  let u : ℝ := δ / 8 * S.card + K
  let t := ⌊u⌋₊ + 1
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have lo : u < (t : ℝ) := by simpa [t] using Nat.lt_floor_add_one u
  have hi : (t : ℝ) ≤ u + 1 := by
    simpa [t] using add_le_add_right (Nat.floor_le u0) (1 : ℝ)
  have budget : u + 3 * (t : ℝ) ≤ δ * S.card + (8 * (K+N+1) : ℕ) := by
    dsimp [u] at hi ⊢
    push_cast
    nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg S.card), Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) N]
  have size : t ≤ C.card := by
    have cr : (t : ℝ) ≤ C.card := by linarith
    exact_mod_cast cr
  obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq size
  let R := S.filter fun q => q.1 ∈ D
  let onLine := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  let clean := L.filter fun l => (R.filter (onLine l)).card = 1
  have cleanFour (l) (hl : l ∈ clean) := four l (mem_filter.mp hl).1
  have single (l) (hl : l ∈ clean) :
      (S.filter (fun q => q.1 ∈ D ∧ q.2 = l.1*q.1+l.2)).card = 1 := by
    simpa [R, onLine, Finset.filter_filter, and_comm] using (mem_filter.mp hl).2
  have kept (q) (hq : q ∈ S) (hqD : q.1 ∈ D) :
      u < ((clean.filter (fun l => onLine l q)).card : ℝ) := by
    have before := rich q hq (hDC hqD)
    have diff := loss R L q (mem_filter.mpr ⟨hq, hqD⟩)
    change (L.filter (fun l => onLine l q)).card ≤
      (clean.filter (fun l => onLine l q)).card + (R.filter (fun r => r.1 ≠ q.1)).card at diff
    have after := diff.trans (Nat.add_le_add_left (other_rows S D q cap) _)
    rw [hD] at after
    have afterR : ((L.filter (fun l => onLine l q)).card : ℝ) ≤
        (clean.filter (fun l => onLine l q)).card + 3*(t : ℝ) := by exact_mod_cast after
    change δ * S.card + (8 * (K+N+1) : ℕ) < ((L.filter (fun l => onLine l q)).card : ℝ) at before
    linarith
  have avoid (E : Finset (ℝ × ℝ)) (_ : E ⊆ S) (hE : (E.card : ℝ) ≤ u) :
      ∃ l ∈ clean, ∀ p ∈ E, p.2 ≠ l.1*p.1+l.2 := by
    by_contra! allHit
    have marked (x) (hx : x ∈ D) : ∃ q ∈ S, q.1 = x := by
      have positive : 0 < (S.filter (fun q => q.1=x)).card := by rw [full x (hDC hx)]; decide
      obtain ⟨q, hq⟩ := card_pos.mp positive
      exact ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
    have few := columns_of_transversal S clean D E u hE marked allHit kept
    rw [hD] at few
    exact (not_lt_of_ge few) lo
  have uniform (B : Finset (ℝ × ℝ)) (subB : B ⊆ S) (hB : 5 ≤ B.card)
      (M : Finset (ℝ × ℝ)) (_ : M ⊆ clean) :=
    weightBound B M hB (fun x => (card_le_card (filter_subset_filter _ subB)).trans (cap x))
      (fun m b => (card_le_card (filter_subset_filter _ subB)).trans (nonvert m b))
  have cubic (x y : ℤ) (hxy : ((x:ℝ),(y:ℝ)) ∈ S) (hx : (x:ℝ) ∈ D)
      (off : x^3 ≠ y) (height : (x^3-y).natAbs ≤ S.card^B) (U : Finset ℤ) :
      ∃ l ∈ clean, (y:ℝ)=l.1*(x:ℝ)+l.2 ∧
        (U.filter (fun (a : ℤ) => (a:ℝ)^3=l.1*(a:ℝ)+l.2)).card < 3 := by
    by_contra! allThree
    let M := clean.filter (fun l => (y:ℝ)=l.1*(x:ℝ)+l.2)
    have few := sparse S.card large U M x y off height (fun l hl => (mem_filter.mp hl).2)
      (fun l hl => allThree l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
    have manyThrough := kept ((x:ℝ),(y:ℝ)) hxy hx
    change δ/8*S.card+K < (M.card : ℝ) at manyThrough
    linarith [Nat.cast_nonneg (α:=ℝ) K]
  have small := bound S clean D cap (fun x hx => full x (hDC hx)) nonvert cleanFour single kept avoid uniform cubic
  rw [hD] at small
  exact (not_lt_of_ge small) lo

end OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1
