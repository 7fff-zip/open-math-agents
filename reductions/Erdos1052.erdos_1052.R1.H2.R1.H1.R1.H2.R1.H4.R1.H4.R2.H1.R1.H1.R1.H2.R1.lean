import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Large 13-donors force a small repeated-prime frontier.

The repeated-13 case has binary exponent below 20. For every other repeated
prime, the compulsory 3,5,7,13 paths and the 13-donor floor give a uniform
tail bound. The residual propositions separate absence of 127 from simple
127 and retain only fourteen and thirty-five possible repeated primes.

The path framework and unique-source facts are from @adammcarter's imported
reduction. The registered parent, following @sarrazola's seed restrictions,
supplies the large-donor hypotheses. The finite product and abundance lemmas
reuse our merged thick-kernel proof (#56972); the odd dyadic tail was developed
for #64834. This file proves a reduction, not the two remaining propositions.
-/

open scoped BigOperators

namespace E1052ThickBalance

/-- The exact rational abundance identity from the registered natural-number
balance equation. This follows the algebra in ancestor `Erdos1052C7.masterT`. -/
theorem abundance_identity {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hK : 0 < K)
    (hE : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, p)) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) = 2 := by
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hprod : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hP p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * (∏ p ∈ P, ((p : ℚ) + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, (p : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hE
    push_cast at h
    exact h
  have he : (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpq : (0 : ℚ) < p := by exact_mod_cast hP p hp
    field_simp
  have hpow : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [he]
  field_simp
  rw [pow_succ] at hcast
  linarith


end E1052ThickBalance

namespace No13ElevenCompletion

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

/-- A Mersenne prime larger than 3 has an odd exponent. -/
theorem mersenne_odd_form {p k : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hk : p+1 = 2^k) : ∃ i : ℕ, k=2*i+1 ∧ p+1=2*4^i := by
  rcases Nat.even_or_odd k with even | odd
  · obtain ⟨i, hi⟩ := even
    have he : k = 2*i := by omega
    have hpow : 2^k % 3 = 1 := by
      rw [he, pow_mul]
      norm_num [Nat.pow_mod]
    have hd : 3 ∣ p := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  · obtain ⟨i, hi⟩ := odd
    refine ⟨i, hi, ?_⟩
    rw [hk, hi, pow_succ, pow_mul]
    norm_num [Nat.mul_comm]

/-- The existing geometric product bound, specialized to odd dyadic exponents.
The conclusion is `2^s/(2^s-3)` when `s=2*k₀+1`. -/
theorem odd_dyadic_tail {Q : Finset ℕ} {β : ℕ → ℚ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀)
    (shape : ∀ p ∈ Q, ∃ i : ℕ, k₀ ≤ i ∧ p+1=2*4^i)
    (weights : ∀ p ∈ Q, 0 ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) :
    ∏ p ∈ Q, β p ≤ (2*(4:ℚ)^k₀)/(2*(4:ℚ)^k₀-3) := by
  classical
  let f (p : ℕ) := if h : p ∈ Q then (shape p h).choose else 0
  have hf (p : ℕ) (hp : p ∈ Q) : k₀ ≤ f p ∧ p+1=2*4^(f p) := by
    simpa [f, hp] using (shape p hp).choose_spec
  have inj : Set.InjOn f ↑Q := by
    intro p hp q hq he
    have h1 := (hf p hp).2
    have h2 := (hf q hq).2
    rw [he] at h1
    omega
  let T := Q.image f
  have hlow : 4 ≤ 2*4^k₀ := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 4) hk₀
    norm_num at h
    omega
  have bound := geom_bound (z:=4) (c:=2) (v:=2) (by decide)
    T.card T k₀ rfl hlow (by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact (hf p hp).1)
  have same (p : ℕ) (hp : p ∈ Q) :
      ((p:ℚ)+1)/((p:ℚ)-1) =
        (2*(4:ℚ)^(f p))/(2*(4:ℚ)^(f p)-2) := by
    have he : (p:ℚ)+1 = 2*(4:ℚ)^(f p) := by exact_mod_cast (hf p hp).2
    rw [show (p:ℚ)-1 = ((p:ℚ)+1)-2 by ring, he]
  calc
    ∏ p ∈ Q, β p ≤ ∏ p ∈ Q, ((p:ℚ)+1)/((p:ℚ)-1) :=
      Finset.prod_le_prod (fun p hp => (weights p hp).1)
        (fun p hp => (weights p hp).2)
    _ = ∏ p ∈ Q, (2*(4:ℚ)^(f p))/(2*(4:ℚ)^(f p)-2) :=
      Finset.prod_congr rfl same
    _ = ∏ i ∈ T, (2*(4:ℚ)^i)/(2*(4:ℚ)^i-2) := by
      dsimp only [T]
      rw [Finset.prod_image inj]
    _ ≤ (2*(4:ℚ)^k₀)/(2*(4:ℚ)^k₀-3) := by
      norm_num only at bound
      exact bound

end No13ElevenCompletion

/-
The finite geometric estimate follows E1052ThickFibers.dyadic_stride_sum
from the thick-kernel certificate. Here the second exponent has base 13.
-/

namespace E1052Pure13

open scoped BigOperators

private theorem geometric (b : ℚ) (hb : 1 < b) {S : Finset ℕ} {lo : ℕ}
    (hS : ∀ i ∈ S, lo ≤ i) :
    (∑ i ∈ S, (1 : ℚ) / b^i) ≤ (1/b^lo)/(1-1/b) := by
  let N := S.sup id + 1
  let R := (Finset.range N).image (fun i => lo+i)
  have hsub : S ⊆ R := by
    intro i hi
    refine Finset.mem_image.mpr ⟨i-lo, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le ((Nat.sub_le i lo).trans (Finset.le_sup (f := id) hi))
    · have := hS i hi
      omega
  have hgeom : (∑ i ∈ Finset.range N, (1/b)^i) ≤ 1/(1-1/b) := by
    have hb0 : 0 < b := by linarith
    have hb1 : 1/b < 1 := (div_lt_iff₀ hb0).mpr (by simpa using hb)
    apply (le_div_iff₀ (sub_pos.mpr hb1)).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (by positivity) _)
  have hb0 : 0 ≤ b := le_of_lt (lt_trans zero_lt_one hb)
  calc
    _ ≤ ∑ i ∈ R, (1 : ℚ)/b^i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1/b^lo) * ∑ i ∈ Finset.range N, (1/b)^i := by
      rw [show R = _ from rfl, Finset.sum_image (fun i _ j _ h => Nat.add_left_cancel h),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add, div_pow, one_pow, div_mul_eq_div_mul_one_div]
    _ ≤ (1/b^lo) * (1/(1-1/b)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by rw [mul_one_div]

private theorem slice {T : Finset ℕ} {k j : ℕ → ℕ} {lo : ℕ} {v : ℚ}
    (hEq : ∀ q ∈ T, q+1=2^(k q)*13^(j q))
    (hK : ∀ q ∈ T, lo ≤ k q)
    (hJ : (∑ i ∈ T.image j, (1 : ℚ)/13^i) ≤ v) :
    (∑ q ∈ T, (1 : ℚ)/((q:ℚ)+1)) ≤ ((1/2^lo)/(1-1/2))*v := by
  let f (q : ℕ) := (k q,j q)
  let w (x : ℕ × ℕ) := (1 : ℚ)/2^x.1 * (1/13^x.2)
  have hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x=y := by
    intro x hx y hy hf
    have hx' := hEq x hx
    have hy' := hEq y hy
    have hk := congrArg Prod.fst hf
    have hj := congrArg Prod.snd hf
    change k x = k y at hk
    change j x = j y at hj
    rw [hk,hj,← hy'] at hx'
    omega
  have hsub : T.image f ⊆ (T.image k) ×ˢ (T.image j) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq,Finset.mem_image_of_mem _ hq⟩
  have hk : (∑ i ∈ T.image k, (1 : ℚ)/2^i) ≤ (1/2^lo)/(1-1/2) := by
    apply geometric 2 (by norm_num)
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact hK q hq
  calc
    _ = ∑ q ∈ T, w (f q) := by
      apply Finset.sum_congr rfl
      intro q hq
      have he : (q:ℚ)+1=2^(k q)*13^(j q) := by exact_mod_cast hEq q hq
      rw [he]
      dsimp only [w,f]
      rw [div_mul_eq_div_mul_one_div]
    _ = ∑ p ∈ T.image f, w p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ (T.image k) ×ˢ (T.image j), w p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [w]; positivity)
    _ = (∑ i ∈ T.image k, (1 : ℚ)/2^i) * ∑ i ∈ T.image j, (1 : ℚ)/13^i := by
      rw [Finset.sum_product,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul hk hJ
      (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num; positivity)

private theorem fixed_slice {T : Finset ℕ} {k j : ℕ → ℕ} {lo e : ℕ}
    (hEq : ∀ q ∈ T, q+1=2^(k q)*13^(j q))
    (hK : ∀ q ∈ T, lo ≤ k q) (hJ : ∀ q ∈ T, j q=e) :
    (∑ q ∈ T, (1 : ℚ)/((q:ℚ)+1)) ≤ ((1/2^lo)/(1-1/2))*(1/13^e) := by
  apply slice hEq hK
  have hsub : T.image j ⊆ {e} := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    simpa using hJ q hq
  simpa only [Finset.sum_singleton] using
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i => (1:ℚ)/13^i) (fun _ _ _ => by positivity)

private theorem lower_twos {q k e lo : ℕ} (hq : 4549 ≤ q)
    (he : q+1=2^k*13^e) (hsmall : 2^lo*13^e < 4550) : lo < k := by
  by_contra! hk
  have h := Nat.mul_le_mul_right (13^e) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [← he] at h
  omega

/-- The non-Mersenne terminal paths with odd part a power of 13 have
total geometric path excess at most 1/500. -/
theorem terminal_sum {T : Finset ℕ}
    (hT : ∀ q ∈ T, 4549 ≤ q ∧ ∃ k j : ℕ,
      1 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*13^j) :
    (∑ q ∈ T, (2:ℚ)/((q:ℚ)-1)) ≤ 1/500 := by
  classical
  let k (q : ℕ) := if h : q ∈ T then (hT q h).2.choose else 0
  let j (q : ℕ) := if h : q ∈ T then (hT q h).2.choose_spec.choose else 0
  have data (q : ℕ) (hq : q ∈ T) : 1 ≤ k q ∧ 1 ≤ j q ∧ q+1=2^(k q)*13^(j q) := by
    simpa only [k,j,dif_pos hq] using (hT q hq).2.choose_spec.choose_spec
  let A := T.filter (fun q => j q=1)
  let B := T.filter (fun q => j q=2)
  let C := T.filter (fun q => j q=3)
  let D := T.filter (fun q => 4 ≤ j q)
  let w (q : ℕ) := (1:ℚ)/((q:ℚ)+1)
  have hA : (∑ q ∈ A,w q) ≤ 2/6656 := by
    have hJ (q : ℕ) (hq : q ∈ A) : j q=1 := (Finset.mem_filter.mp hq).2
    have hEq (q : ℕ) (hq : q ∈ A) := (data q (Finset.mem_filter.mp hq).1).2.2
    have hK (q : ℕ) (hq : q ∈ A) : 9 ≤ k q :=
      lower_twos (hT q (Finset.mem_filter.mp hq).1).1
        ((hJ q hq) ▸ hEq q hq) (by decide : 2^8*13^1 < 4550)
    have h := fixed_slice hEq hK hJ
    norm_num [w] at h ⊢
    exact h
  have hB : (∑ q ∈ B,w q) ≤ 2/5408 := by
    have hJ (q : ℕ) (hq : q ∈ B) : j q=2 := (Finset.mem_filter.mp hq).2
    have hEq (q : ℕ) (hq : q ∈ B) := (data q (Finset.mem_filter.mp hq).1).2.2
    have hK (q : ℕ) (hq : q ∈ B) : 5 ≤ k q :=
      lower_twos (hT q (Finset.mem_filter.mp hq).1).1
        ((hJ q hq) ▸ hEq q hq) (by decide : 2^4*13^2 < 4550)
    have h := fixed_slice hEq hK hJ
    norm_num [w] at h ⊢
    exact h
  have hC : (∑ q ∈ C,w q) ≤ 2/8788 := by
    have hJ (q : ℕ) (hq : q ∈ C) : j q=3 := (Finset.mem_filter.mp hq).2
    have hEq (q : ℕ) (hq : q ∈ C) := (data q (Finset.mem_filter.mp hq).1).2.2
    have hK (q : ℕ) (hq : q ∈ C) : 2 ≤ k q :=
      lower_twos (hT q (Finset.mem_filter.mp hq).1).1
        ((hJ q hq) ▸ hEq q hq) (by decide : 2^1*13^3 < 4550)
    have h := fixed_slice hEq hK hJ
    norm_num [w] at h ⊢
    exact h
  have hD : (∑ q ∈ D,w q) ≤ (1:ℚ)/(13^3*12) := by
    have hK (q : ℕ) (hq : q ∈ D) : 1 ≤ k q := (data q (Finset.mem_filter.mp hq).1).1
    have hEq (q : ℕ) (hq : q ∈ D) := (data q (Finset.mem_filter.mp hq).1).2.2
    have hJ : (∑ i ∈ D.image j, (1:ℚ)/13^i) ≤ (1/13^4)/(1-1/13) := by
      apply geometric 13 (by norm_num)
      intro i hi
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hq).2
    have h := slice hEq hK hJ
    norm_num [w] at h ⊢
    exact h
  have hunion : A ∪ B ∪ C ∪ D = T := by
    ext q
    simp only [A,B,C,D,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro hq
      have hj := (data q hq).2.1
      have hcases : j q=1 ∨ j q=2 ∨ j q=3 ∨ 4 ≤ j q := by omega
      tauto
  have hab : Disjoint A B := Finset.disjoint_left.mpr (by
    simp only [A,B,Finset.mem_filter]
    omega)
  have habc : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr (by
    simp only [A,B,C,Finset.mem_union,Finset.mem_filter]
    omega)
  have habcd : Disjoint (A ∪ B ∪ C) D := Finset.disjoint_left.mpr (by
    simp only [A,B,C,D,Finset.mem_union,Finset.mem_filter]
    omega)
  have hSum : (∑ q ∈ T,w q) ≤ 2/6656+2/5408+2/8788+1/(13^3*12) := by
    rw [← hunion,Finset.sum_union habcd,Finset.sum_union habc,Finset.sum_union hab]
    linarith only [hA,hB,hC,hD]
  have hterm (q : ℕ) (hq : q ∈ T) : (2:ℚ)/((q:ℚ)-1) ≤ (9100/4548)*w q := by
    have hq' : (4549:ℚ) ≤ q := by exact_mod_cast (hT q hq).1
    change (2:ℚ)/((q:ℚ)-1) ≤ (9100/4548)*(1/((q:ℚ)+1))
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  calc
    _ ≤ ∑ q ∈ T, (9100/4548)*w q := Finset.sum_le_sum hterm
    _ = (9100/4548)*∑ q ∈ T,w q := (Finset.mul_sum _ _ _).symm
    _ ≤ (9100/4548)*(2/6656+2/5408+2/8788+1/(13^3*12)) :=
      mul_le_mul_of_nonneg_left hSum (by norm_num)
    _ ≤ _ := by norm_num

end E1052Pure13


namespace E1052ThickBudget

open scoped BigOperators

theorem product_majorant (T : Finset ℕ) (f : ℕ → ℚ) :
    (∀ q ∈ T, 0 ≤ f q) → (∑ q ∈ T, f q) < 1 →
      (∏ q ∈ T, (1 + f q)) * (1 - ∑ q ∈ T, f q) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    intro hf hsum
    have hq0 := hf q (Finset.mem_insert_self q T)
    have hT := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    have hs : 0 ≤ ∑ r ∈ T, f r := Finset.sum_nonneg hT
    have hp : 0 ≤ ∏ r ∈ T, (1 + f r) :=
      Finset.prod_nonneg (fun r hr => by linarith [hT r hr])
    rw [Finset.sum_insert hq] at hsum
    have hi := ih hT (by linarith)
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    calc
      _ = (∏ r ∈ T, (1 + f r)) *
          ((1 + f q) * (1 - (f q + ∑ r ∈ T, f r))) := by ring
      _ ≤ (∏ r ∈ T, (1 + f r)) * (1 - ∑ r ∈ T, f r) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hq0 hs, sq_nonneg (f q)]
      _ ≤ 1 := hi

theorem product_bound_of_sum (T : Finset ℕ) (f : ℕ → ℚ) (B : ℚ)
    (hf : ∀ q ∈ T, 0 ≤ f q) (hsum : (∑ q ∈ T, f q) ≤ B) (hB : B < 1) :
    (∏ q ∈ T, (1 + f q)) ≤ 1 / (1 - B) := by
  have hp := product_majorant T f hf (hsum.trans_lt hB)
  have hprod : 0 ≤ ∏ q ∈ T, (1 + f q) :=
    Finset.prod_nonneg (fun q hq => by linarith [hf q hq])
  apply (le_div_iff₀ (sub_pos.mpr hB)).mpr
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 - B ≤ 1 - ∑ q ∈ T, f q)
    hprod).trans hp

end E1052ThickBudget

namespace E1052Pure13

open scoped BigOperators

theorem terminal_product {T : Finset ℕ}
    (hT : ∀ q ∈ T, 4549 ≤ q ∧ ∃ k j : ℕ,
      1 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*13^j) :
    (∏ q ∈ T, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ 500/499 := by
  have hpos (q : ℕ) (hq : q ∈ T) : 0 < (q:ℚ)-1 := by
    have hh : (4549:ℚ) ≤ q := by exact_mod_cast (hT q hq).1
    linarith
  have hprod := E1052ThickBudget.product_bound_of_sum T
    (fun q => (2:ℚ)/((q:ℚ)-1)) (1/500)
    (fun q hq => div_nonneg (by norm_num) (hpos q hq).le)
    (terminal_sum hT) (by norm_num)
  calc
    _ = ∏ q ∈ T, (1+(2:ℚ)/((q:ℚ)-1)) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [show (q:ℚ)+1=(q:ℚ)-1+2 by linarith, add_div, div_self (hpos q hq).ne']
    _ ≤ _ := by
      norm_num at hprod ⊢
      exact hprod

end E1052Pure13

/- Sharper path weights in the repeated-thirteen, large-donor case.
The path framework and unique-source facts are from the imported reduction.
-/

namespace E1052Thirteen

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_anti)


theorem donor_floor {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p+1) : 103 ≤ p := by
  by_contra! small
  have table : ∀ p : Fin 103, p.val.Prime → 13 ∣ p.val+1 → False := by
    decide +kernel
  exact table ⟨p,small⟩ hp hd

theorem first_seven {p : ℕ} (hp : p.Prime) (h13 : p ≠ 13)
    (hd : 7 ∣ p+1) (h3 : ¬3 ∣ p+1) (h5 : ¬5 ∣ p+1)
    (h49 : ¬49 ∣ p+1) (donor : 13 ∣ p+1 → 4549 ≤ p) : 223 ≤ p := by
  by_contra! small
  have table : ∀ p : Fin 223, p.val.Prime → p.val≠13 → 7∣p.val+1 →
      ¬3∣p.val+1 → ¬5∣p.val+1 → ¬49∣p.val+1 →
      (13∣p.val+1 → 4549≤ p.val) → False := by
    decide +kernel
  exact table ⟨p,small⟩ hp h13 hd h3 h5 h49 donor

theorem first_127 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 127 ∣ p+1) : 507 ≤ p := by
  obtain ⟨m,hm⟩ := hd
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hm2 : m%2=0 := by omega
  by_contra! small
  have eq : p=253 := by omega
  subst p
  norm_num at hp

theorem weight_generic {p : ℕ} (h : p∉({3,5,7,127} : Finset ℕ)) :
    (fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p=(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    1+1/(p:ℚ) ≤ (fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p ∧ (fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p ≤ (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p := by
  by_cases h : p∈({3,5,7,127} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  · rw [weight_generic h]
    exact ⟨one_add_le_B hp,le_rfl⟩

theorem weight_transitions {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (onlyThree : ∀ p∈P, 3∣p+1 → p=5)
    (noFive : ∀ p∈P, ¬5∣p+1)
    (noThirteen : 13∉P)
    (noFortynine : ∀ p∈P, ¬49∣p+1)
    (largeDonor : ∀ p∈P, 103≤ p → 13∣p+1 → 4549≤ p)
    (p : ℕ) (hp : p∈P) (c : ℕ) (hc : c∈P) (hd : c∣p+1)
    (different : (fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) c≠(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) c) :
    (1+1/(c:ℚ))*(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p ≤ (fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) c := by
  have exceptional : c∈({3,5,7,127} : Finset ℕ) := by
    by_contra no
    exact different (weight_generic no)
  have pp := (prime p hp).1
  have upper := (weight_bounds pp.two_le).2
  have far (N : ℕ) (hN : 2≤ N) (ge : N≤ p)
      (bound : (1+1/(c:ℚ))*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) N≤(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) c) :
      (1+1/(c:ℚ))*(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p≤(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) c := by
    have anti : (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p≤(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) N := B_anti hN ge
    exact (mul_le_mul_of_nonneg_left (upper.trans anti) (by positivity)).trans bound
  simp only [Finset.mem_insert, Finset.mem_singleton] at exceptional
  rcases exceptional with rfl|rfl|rfl|rfl
  · obtain rfl := onlyThree p hp hd
    norm_num
  · exact False.elim (noFive p hp hd)
  · have p13 : p≠13 := by rintro rfl; exact noThirteen hp
    have p3 : ¬3∣p+1 := by
      intro h
      obtain rfl := onlyThree p hp h
      norm_num at hd
    have ge := first_seven pp p13 hd p3 (noFive p hp) (noFortynine p hp)
      (fun h => largeDonor p hp (donor_floor pp h) h)
    exact far 223 (by decide) ge (by norm_num)
  · exact far 507 (by decide) (first_127 pp (prime p hp).2 hd)
      (by norm_num)

theorem final_margin :
    (1+1/(2:ℚ)^20)*(1+1/(13:ℚ)^8)*
      ((8/5)*((8/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 31*((128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507)*(8192/8189)*(500/499)) < 2 := by
  norm_num

end E1052Thirteen

namespace E1052Thirteen

open Finset
open scoped BigOperators
open No13ElevenCompletion (mersenne_odd_form odd_dyadic_tail)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen prime_dvd_prime_pow two_pow_of_no_odd_prime zleaf_form)

set_option maxRecDepth 10000 in
theorem mersenne_product (V : Finset ℕ)
    (prime : ∀ p∈V, p.Prime)
    (shape : ∀ p∈V, ∃ k : ℕ, p+1=2^k) :
    (∏ p∈V,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p) ≤
      (8/5)*((8/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 31*((128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507)*(8192/8189) := by
  classical
  let K : Finset ℕ := {3,7,31,127}
  let A := V.filter (·∈K)
  let B := V.filter (·∉K)
  have aK : A⊆K := fun p h => (mem_filter.mp h).2
  have bV : B⊆V := filter_subset _ _
  have w1 (p : ℕ) (hp : p∈K) : 1≤(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p := by
    simp only [K, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  have small : (∏ p∈A,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p) ≤
      (8/5)*((8/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 31*((128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507) := by
    calc
      _ ≤ ∏ p∈K,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p := Finset.prod_le_prod_of_subset_of_one_le aK
        (fun p h => le_trans (by norm_num : (0:ℚ)≤1) (w1 p (aK h)))
        (fun p h _ => w1 p h)
      _ = _ := by norm_num [K]
  have large : (∏ p∈B,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p) ≤ (8192/8189:ℚ) := by
    have tailShape (p : ℕ) (hp : p∈B) : ∃ i : ℕ, 6 ≤ i ∧ p + 1 = 2 * 4 ^ i := by
      have pn := (mem_filter.mp hp).2
      have pv := bV hp
      obtain ⟨k,hk⟩ := shape p pv
      have p3 : 3< p := by
        have lower := (prime p pv).two_le
        have n2 : p≠2 := by
          rintro rfl
          cases k with
          | zero => norm_num at hk
          | succ n => rw [pow_succ] at hk; omega
        have n3 : p≠3 := by rintro rfl; exact pn (by decide)
        omega
      obtain ⟨i,_,hi⟩ := mersenne_odd_form (prime p pv) p3 hk
      refine ⟨i,?_,hi⟩
      by_contra! low
      have eq : p=2*4^i-1 := by omega
      have pp := prime p pv
      rw [eq] at pp pn
      interval_cases i <;> first | exact pn (by decide) | norm_num at pp
    have estimate := odd_dyadic_tail (Q:=B) (β:=(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ))) (k₀:=6) (by decide) tailShape
      (fun p hp => ⟨le_trans (by positivity)
        (weight_bounds (prime p (bV hp)).two_le).1,
        (weight_bounds (prime p (bV hp)).two_le).2⟩)
    norm_num at estimate ⊢
    exact estimate
  have split : (∏ p∈V,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p)=(∏ p∈A,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p)*(∏ p∈B,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p) :=
    (prod_filter_mul_prod_filter_not V (·∈K) (fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ))).symm
  rw [split]
  exact mul_le_mul small large
    (prod_nonneg fun p hp => le_trans (by positivity)
      (weight_bounds (prime p (bV hp)).two_le).1)
    (by norm_num)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem no_large_balance {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2 ^ a + 1) * (1 + 13 ^ e) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 13 ^ e * (∏ q ∈ P, q))
    (onlyThree : ∀ p∈P,3∣p+1 → p=5)
    (noFive : ∀ p∈P,¬5∣p+1)
    (noThirteen : 13∉P)
    (largeDonor : ∀ p∈P,103≤ p →13∣p+1 →4549≤ p)
    (ha : 20≤ a) (he : 8≤ e) : False := by
  classical
  have prime13 : Nat.Prime 13 := by norm_num
  have hK := prime_dvd_prime_pow (e:=e) prime13
  obtain ⟨_,_,_,_,_,square,_,_⟩ := facts prime hK balance
  have no49 := square 7 (by norm_num) (by decide) (by decide)
  have bounds (p : ℕ) (hp : p∈P) := weight_bounds (prime p hp).1.two_le
  have transition := weight_transitions prime onlyThree noFive noThirteen no49 largeDonor
  obtain ⟨L,sub,terminal,global⟩ := master_gen prime hK (pow_pos prime13.pos e)
    balance (fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) bounds (fun p hp c hc hd _ different => transition p hp c hc hd different)
  let M := L.filter (fun p => ¬13∣p+1)
  let U := L.filter (fun p => 13∣p+1)
  have mL : M⊆L := filter_subset _ _
  have uL : U⊆L := filter_subset _ _
  have pos (p : ℕ) (hp : p∈L) : 0≤(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p :=
    le_trans (by positivity) (bounds p (sub hp)).1
  have mShape (p : ℕ) (hp : p∈M) : ∃ k : ℕ,p+1=2^k := by
    have no := (mem_filter.mp hp).2
    exact two_pow_of_no_odd_prime (fun r hr hr2 hd =>
      no ((mem_singleton.mp (terminal p (mL hp) r hr hr2 hd)) ▸ hd))
  have mcap := mersenne_product M (fun p hp => (prime p (sub (mL hp))).1) mShape
  have uShape (p : ℕ) (hp : p∈U) :
      4549≤ p ∧ ∃ k j : ℕ,1≤ k ∧1≤ j ∧p+1=2^k*13^j := by
    have pp := prime p (sub (uL hp))
    have divisor := (mem_filter.mp hp).2
    refine ⟨largeDonor p (sub (uL hp)) (donor_floor pp.1 divisor) divisor,?_⟩
    apply zleaf_form prime13 (by decide) pp.1 pp.2 (terminal p (uL hp))
    rintro ⟨k,hk⟩
    rw [hk] at divisor
    exact (by decide : ¬13∣2) (prime13.dvd_of_dvd_pow divisor)
  have ucap : (∏ p∈U,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p) ≤ (500/499:ℚ) := by
    calc
      _ ≤ ∏ p∈U,(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p := prod_le_prod (fun p hp => pos p (uL hp))
        (fun p hp => (bounds p (sub (uL hp))).2)
      _ ≤ _ := E1052Pure13.terminal_product uShape
  have split : (∏ p∈L,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p)=(∏ p∈U,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p)*(∏ p∈M,(fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p) :=
    (prod_filter_mul_prod_filter_not L (fun p =>13∣p+1) (fun p : ℕ => (if p=3 then 8/5 else if p=5 then 6/5 else
  if p=7 then (1+1/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223 else
  if p=127 then (1+1/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ))).symm
  rw [split] at global
  have ratio : (((1+13^e : ℕ):ℚ)/((13^e : ℕ):ℚ))=1+1/(13:ℚ)^e := by
    push_cast
    field_simp
    <;> ring
  rw [ratio] at global
  have powerBound (p lo hi : ℕ) (hp : 0< p) (le : lo≤ hi) :
      (1+1/(p:ℚ)^hi)≤1+1/(p:ℚ)^lo := by
    have pos : (0:ℚ)<(p:ℚ)^lo := by positivity
    have mono : (p:ℚ)^lo≤(p:ℚ)^hi := by
      exact_mod_cast Nat.pow_le_pow_right hp le
    exact add_le_add (le_refl 1) (one_div_le_one_div_of_le pos mono)
  have binary := powerBound 2 20 a (by decide) ha
  have repeated := powerBound 13 8 e (by decide) he
  have kernel := mul_le_mul binary repeated (by positivity) (by norm_num)
  have paths := mul_le_mul ucap mcap
    (prod_nonneg fun p hp => pos p (mL hp)) (by norm_num)
  have upper := mul_le_mul kernel paths
    (mul_nonneg (prod_nonneg fun p hp => pos p (uL hp))
      (prod_nonneg fun p hp => pos p (mL hp))) (by norm_num)
  have contradiction : (1+1/(2:ℚ)^20)*(1+1/(13:ℚ)^8)*
      ((500/499)*((8/5)*((8/7)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 223)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 31*((128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 507)*(8192/8189))) < 2 := by
    norm_num
  exact (not_lt_of_ge (global.trans upper)) contradiction

end E1052Thirteen

namespace E1052Thirteen

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow five_dvd_two_pow_add_one)

/-- Transfer the abstract 13-core contradiction to the original unitary-perfect
setting. The simple-prime extraction follows the forced-eleven adapter. -/
theorem physical_no_large_thirteen
    (noLargeBalance : ∀ {a e : ℕ} {P : Finset ℕ},
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (1 + 13 ^ e) * (∏ p ∈ P, (p + 1)) =
        2 ^ (a + 1) * 13 ^ e * ∏ p ∈ P, p →
      (∀ p ∈ P, 3 ∣ p + 1 → p = 5) →
      (∀ p ∈ P, ¬ 5 ∣ p + 1) →
      13 ∉ P →
      (∀ p ∈ P, 103 ≤ p → 13 ∣ p + 1 → 4549 ≤ p) →
      20 ≤ a → 8 ≤ e → False)
    {n : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 13)
    (binary : padicValNat 2 n % 4 = 2) (five : 5 ∣ n)
    (exponent : n.factorization 13 % 8 = 0)
    (largeDonor : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 13 →
      103 ≤ p → 13 ∣ p + 1 → 4549 ≤ p)
    (large : 20 ≤ padicValNat 2 n) : False := by
  have hn : n ≠ 0 := unitary.2.ne'
  have hz : Nat.Prime 13 := by decide
  have square : 13 ^ 2 ∣ n := ((unique 13).mpr rfl).2.2
  have zpf : 13 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self 13 two_ne_zero).trans square, hn⟩
  have simple (q : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq13 : q ≠ 13) :
      n.factorization q = 1 := by
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hq
    have positive := prime.factorization_pos_of_dvd hn divides
    by_contra hne
    have ge : 2 ≤ n.factorization q := by omega
    exact hq13 ((unique q).mp ⟨prime, hq2, (prime.pow_dvd_iff_le_factorization hn).mpr ge⟩)
  obtain ⟨primes, balance⟩ := kernel_balance_one unitary zpf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({13} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at primes
  change (2 ^ padicValNat 2 n + 1) * (1 + 13 ^ n.factorization 13) *
    (∏ p ∈ P, (p + 1)) =
    2 ^ (padicValNat 2 n + 1) * 13 ^ n.factorization 13 * ∏ p ∈ P, p at balance
  have mem_iff {q : ℕ} : q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 13 ∧ q ∣ n := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hn,
      and_true, Finset.mem_singleton]
    tauto
  have inFive : 5 ∈ P := mem_iff.mpr ⟨Nat.prime_five, by decide, by decide, five⟩
  obtain ⟨_, _, exclusive, seed, _, _, _, _⟩ :=
    facts primes (prime_dvd_prime_pow hz) balance
  have onlyThree (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p + 1) : p = 5 :=
    exclusive 3 Nat.prime_three (by decide) (by decide) p hp 5 inFive hd (by decide)
  have noFive := seed 5 Nat.prime_five (by decide) (by decide)
    (five_dvd_two_pow_add_one binary)
  have noThirteen : 13 ∉ P := fun h => (mem_iff.mp h).2.2.1 rfl
  have donor (p : ℕ) (hp : p ∈ P) (hp103 : 103 ≤ p) (hd : 13 ∣ p + 1) :
      4549 ≤ p := by
    obtain ⟨prime, _, p13, divides⟩ := mem_iff.mp hp
    exact largeDonor p prime divides p13 hp103 hd
  have e2 : 2 ≤ n.factorization 13 := (hz.pow_dvd_iff_le_factorization hn).mp square
  have e8 : 8 ≤ n.factorization 13 := by omega
  exact noLargeBalance primes balance onlyThree noFive noThirteen donor large e8

end E1052Thirteen

namespace E1052Thirteen

/-- The large-donor hypotheses exclude a repeated 13 once the binary exponent
reaches 20. This combines the verified product estimate with the physical
unitary-perfect balance. -/
theorem repeated_thirteen_bound {n : ℕ}
    (unitary : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 13)
    (binary : padicValNat 2 n % 4 = 2) (five : 5 ∣ n)
    (exponent : n.factorization 13 % 8 = 0)
    (largeDonor : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 13 →
      103 ≤ p → 13 ∣ p + 1 → 4549 ≤ p) :
    padicValNat 2 n < 20 := by
  by_contra! large
  exact physical_no_large_thirteen (@no_large_balance) unitary unique binary five
    exponent largeDonor large

end E1052Thirteen

namespace E1052NonThirteen

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti one_add_le_B)


theorem weight_generic {p : ℕ} (h : p∉({3,5,7,13,127} : Finset ℕ)) :
    (fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p = (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    1+1/(p:ℚ) ≤ (fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p ∧ (fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p ≤ (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p := by
  by_cases special : p ∈ ({3,5,7,13,127} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at special
    rcases special with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [weight_generic special]
    exact ⟨one_add_le_B hp, le_rfl⟩

private theorem donor_at_least_103 {p : ℕ}
    (prime : p.Prime) (p2 : p ≠ 2) (divides : 13 ∣ p + 1) : 103 ≤ p := by
  obtain ⟨m, hm⟩ := divides
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two p2)
  by_contra! small
  have cases : p = 25 ∨ p = 51 ∨ p = 77 := by omega
  rcases cases with rfl | rfl | rfl <;> norm_num at prime

private theorem parent_of_127 {p : ℕ}
    (prime : p.Prime) (p2 : p ≠ 2) (divides : 127 ∣ p + 1)
    (noThree : ¬ 3 ∣ p + 1) (noFive : ¬ 5 ∣ p + 1) (noSeven : ¬ 7 ∣ p + 1) :
    2031 ≤ p := by
  obtain ⟨m, hm⟩ := divides
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two p2)
  have mEven : m % 2 = 0 := by omega
  have modThree : (p+1)%3 ≠ 0 := fun h => noThree (Nat.dvd_of_mod_eq_zero h)
  have modFive : (p+1)%5 ≠ 0 := fun h => noFive (Nat.dvd_of_mod_eq_zero h)
  have modSeven : (p+1)%7 ≠ 0 := fun h => noSeven (Nat.dvd_of_mod_eq_zero h)
  by_contra! small
  have mLt : m < 16 := by omega
  have cases : p = 253 ∨ p = 507 ∨ p = 1015 := by
    interval_cases m <;> omega
  rcases cases with rfl | rfl | rfl <;> norm_num at prime

/-- Path transitions follow from the three exceptional suppliers and the
13-donor floor. They hold for any child, including the least child used
in the imported path bound. -/
theorem weight_transitions {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (onlyThree : ∀ p ∈ P, 3 ∣ p+1 → p=5)
    (noFive : ∀ p ∈ P, ¬ 5 ∣ p+1)
    (onlySeven : ∀ p ∈ P, 7 ∣ p+1 → p=13)
    (largeDonor : ∀ p ∈ P, 103 ≤ p → 13 ∣ p+1 → 4549 ≤ p)
    (p : ℕ) (hp : p ∈ P) (c : ℕ) (hc : c ∈ P) (hd : c ∣ p+1)
    (different : (fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) c ≠ (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) c) :
    (1+1/(c:ℚ))*(fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p ≤ (fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) c := by
  have special : c ∈ ({3,5,7,13,127} : Finset ℕ) := by
    by_contra h
    exact different (weight_generic h)
  have prime := (hP p hp).1
  have p2 := (hP p hp).2
  have upper := (weight_bounds prime.two_le).2
  have far (cut : ℕ) (hcut : 2 ≤ cut) (ge : cut ≤ p)
      (bound : (1+1/(c:ℚ))*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) cut ≤ (fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) c) :
      (1+1/(c:ℚ))*(fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) p ≤ (fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)) c := by
    have mono : (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p ≤ (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) cut := B_anti hcut ge
    exact (mul_le_mul_of_nonneg_left (upper.trans mono) (by positivity)).trans bound
  simp only [Finset.mem_insert, Finset.mem_singleton] at special
  rcases special with rfl | rfl | rfl | rfl | rfl
  · obtain rfl := onlyThree p hp hd
    norm_num
  · exact False.elim (noFive p hp hd)
  · obtain rfl := onlySeven p hp hd
    norm_num
  · have ge := largeDonor p hp (donor_at_least_103 prime p2 hd) hd
    exact far 4549 (by decide) ge (by norm_num)
  · have noThree (h : 3 ∣ p+1) : False := by
      obtain rfl := onlyThree p hp h
      norm_num at hd
    have noSeven (h : 7 ∣ p+1) : False := by
      obtain rfl := onlySeven p hp h
      norm_num at hd
    have ge := parent_of_127 prime p2 hd noThree (noFive p hp) noSeven
    exact far 2031 (by decide) ge (by norm_num)

theorem exists_bulk_weights {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (onlyThree : ∀ p ∈ P, 3 ∣ p+1 → p=5)
    (noFive : ∀ p ∈ P, ¬ 5 ∣ p+1)
    (onlySeven : ∀ p ∈ P, 7 ∣ p+1 → p=13)
    (largeDonor : ∀ p ∈ P, 103 ≤ p → 13 ∣ p+1 → 4549 ≤ p) :
    ∃ β : ℕ → ℚ,
      (∀ p ∈ P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) ∧
      (∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 → β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) →
        (1+1/(c:ℚ))*β p ≤ β c) ∧
      β 3 = 8/5 ∧ β 7 = (8/7)*(14/13)*(4550/4548) ∧
      β 127 = (128/127)*(2032/2030) := by
  refine ⟨(fun p : ℕ => (if p = 3 then 8/5 else
  if p = 5 then 6/5 else
  if p = 7 then (8/7)*((14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549) else
  if p = 13 then (14/13)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 4549 else
  if p = 127 then (128/127)*(fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) 2031 else (fun p : ℕ => (((p : ℚ)+1)/((p : ℚ)-1) : ℚ)) p : ℚ)), fun p hp => weight_bounds (hP p hp).1.two_le,
    weight_transitions hP onlyThree noFive onlySeven largeDonor, ?_, ?_, ?_⟩ <;>
    norm_num

end E1052NonThirteen

namespace E1052FiniteZ

theorem binary_lower {a u : ℕ} (hu : 1 < u) (ha : a = 2*u)
    (h : ∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p) : 566 ≤ a := by
  have hd : u.minFac ∣ u := Nat.minFac_dvd u
  have hp : u.minFac.Prime := Nat.minFac_prime (by omega)
  have hb := h u.minFac hp hd
  have hl := Nat.le_of_dvd (by omega : 0 < u) hd
  omega

theorem bulk_numeric {present : Prop} [Decidable present] {s Z : ℕ}
    (h : (¬present ∧ s=1 ∧ Z=95) ∨ (¬present ∧ s=2 ∧ Z=51) ∨
      (present ∧ s=1 ∧ Z=232) ∨ (present ∧ s=2 ∧ Z=119)) :
    ((1+1/(2:ℚ)^32)*(1+1/(11:ℚ)^8))*
      ((128/65)*(4550/4548)*(8192/8189)*(if present then (128/127)*(2032/2030) else 1))*
      (1/(1-(8/(3*((2:ℚ)^s*Z-2))+3/(Z:ℚ)^2))) < 2 := by
  rcases h with ⟨hp,rfl,rfl⟩ | ⟨hp,rfl,rfl⟩ | ⟨hp,rfl,rfl⟩ | ⟨hp,rfl,rfl⟩ <;>
    norm_num [hp]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_absent_checked : ∀ k : Fin 95, k.val.Prime →
    11 ≤ k.val → k.val ≠ 13 → (k.val % 3 = 2 → k.val < 51) →
    k.val ∈ ({11,17,19,23,29,31,37,41,43,47,61,67,73,79} : Finset ℕ) := by decide

theorem absent_cases {z : ℕ} (hz : z.Prime) (h11 : 11 ≤ z) (h13 : z ≠ 13)
    (h1 : z % 3 = 1 → z < 95) (h2 : z % 3 = 2 → z < 51) :
    z ∈ ({11,17,19,23,29,31,37,41,43,47,61,67,73,79} : Finset ℕ) := by
  have h3 : ¬3 ∣ z := by
    intro hd
    rcases (Nat.dvd_prime hz).mp hd with h | h <;> omega
  have hn : z % 3 ≠ 0 := by
    intro he
    exact h3 (Nat.dvd_of_mod_eq_zero he)
  have hlt : z < 95 := by omega
  exact small_absent_checked ⟨z,hlt⟩ hz h11 h13 h2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_present_checked : ∀ k : Fin 232, k.val.Prime →
    11 ≤ k.val → k.val ≠ 13 → k.val ≠ 127 → (k.val % 3 = 2 → k.val < 119) →
    k.val ∈ ({11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
      101,103,107,109,113,139,151,157,163,181,193,199,211,223,229} : Finset ℕ) := by decide

theorem present_cases {z : ℕ} (hz : z.Prime) (h11 : 11 ≤ z)
    (h13 : z ≠ 13) (h127 : z ≠ 127)
    (h1 : z % 3 = 1 → z < 232) (h2 : z % 3 = 2 → z < 119) :
    z ∈ ({11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
      101,103,107,109,113,139,151,157,163,181,193,199,211,223,229} : Finset ℕ) := by
  have h3 : ¬3 ∣ z := by
    intro hd
    rcases (Nat.dvd_prime hz).mp hd with h | h <;> omega
  have hn : z % 3 ≠ 0 := by
    intro he
    exact h3 (Nat.dvd_of_mod_eq_zero he)
  have hlt : z < 232 := by omega
  exact small_present_checked ⟨z,hlt⟩ hz h11 h13 h127 h2

end E1052FiniteZ

namespace E1052LargeZ

open scoped BigOperators

private theorem dyadic_parity {z k q : ℕ}
    (hEq : q+1=2^k*z) (hq : q%3=1) (hz : z%3=1 ∨ z%3=2) :
    (z%3=1 ∧ ∃ i : ℕ, k=1+2*i) ∨
      (z%3=2 ∧ 1≤ k ∧ ∃ i : ℕ, k=2+2*i) ∨ k=0 := by
  have hmod : (2^k*z)%3=2 := by rw [← hEq, Nat.add_mod, hq]
  have hpow : (2^(2*(k/2)) : ℕ)%3=1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have hk : k=2*(k/2)+k%2 := by omega
  have hw : (2^k : ℕ)%3=(2^(k%2):ℕ)%3 := by
    conv_lhs => rw [hk]
    rw [pow_add, Nat.mul_mod, hpow]
    simp
  rw [Nat.mul_mod,hw] at hmod
  have hcases : k%2=0 ∨ k%2=1 := by omega
  rcases hz with hz | hz <;> rcases hcases with hr | hr
  · simp [hz,hr] at hmod
  · exact Or.inl ⟨hz,k/2,by omega⟩
  · by_cases h : k=0
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨hz,by omega,k/2-1,by omega⟩)
  · simp [hz,hr] at hmod

/-- The one-copy z-fiber. The 3-residue picks one parity of dyadic
exponent, so its geometric tail has ratio 1/4. -/
theorem first_power_sum {T : Finset ℕ} {z Z s : ℕ}
    (hZ : 11≤ Z) (hlo : Z≤ z)
    (hcase : (z%3=1 ∧ s=1) ∨ (z%3=2 ∧ s=2))
    (hT : ∀ q∈T, q%3=1 ∧ ∃ k : ℕ, 1≤ k ∧ q+1=2^k*z) :
    (∑ q∈T, (2:ℚ)/((q:ℚ)-1)) ≤ 8/(3*((2:ℚ)^s*Z-2)) := by
  classical
  have hs : 0< s := by rcases hcase with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have form (q : ℕ) (hq : q∈T) :
      ∃ i : ℕ, q+1=2^s*(4^i*z) := by
    obtain ⟨h3,k,hk,he⟩ := hT q hq
    have hz : z%3=1 ∨ z%3=2 := hcase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    rcases dyadic_parity he h3 hz with ⟨hz1,i,hi⟩ | ⟨hz2,_,i,hi⟩ | hz0
    · have hs1 : s=1 := hcase.elim And.right (fun x => by omega)
      exact ⟨i,by rw [he,hi,hs1,pow_add,pow_mul]; norm_num; ring⟩
    · have hs2 : s=2 := hcase.elim (fun x => by omega) And.right
      exact ⟨i,by rw [he,hi,hs2,pow_add,pow_mul]; norm_num; ring⟩
    · omega
  let i (q : ℕ) := if hq : q∈T then (form q hq).choose else 0
  have hi (q : ℕ) (hq : q∈T) : q+1=2^s*(4^(i q)*z) := by
    simpa only [i,dif_pos hq] using (form q hq).choose_spec
  have hinj : ∀ x∈T,∀ y∈T, i x=i y → x=y := by
    intro x hx y hy hyx
    have he := hi x hx
    rw [hyx,← hi y hy] at he
    omega
  let X := (2:ℚ)^s*(Z:ℚ)
  have hXZ : (Z:ℚ) ≤ X := by
    change (Z:ℚ) ≤ (2:ℚ)^s*(Z:ℚ)
    have hone : (1:ℚ) ≤ (2:ℚ)^s := one_le_pow₀ (by norm_num)
    simpa using (mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg Z))
  have hX : (2:ℚ)< X := by
    have hZq : (11:ℚ)≤ Z := by exact_mod_cast hZ
    linarith
  have hZz : (Z:ℚ) ≤ z := by exact_mod_cast hlo
  have heq (q : ℕ) (hq : q∈T) :
      ((q:ℚ)+1)=(2:ℚ)^s*((4:ℚ)^(i q)*(z:ℚ)) := by exact_mod_cast hi q hq
  have hloq (q : ℕ) (hq : q∈T) :
      X*(4:ℚ)^(i q)≤(q:ℚ)+1 := by
    rw [heq q hq]
    change (2:ℚ)^s * (Z:ℚ) * 4^(i q) ≤ _
    rw [mul_right_comm]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hZz (by positivity)
  have hterm (q : ℕ) (hq : q∈T) :
      (2:ℚ)/((q:ℚ)-1) ≤ (2/(X-2))*(1/(4:ℚ)^(i q)) := by
    have hpow : (1:ℚ)≤(4:ℚ)^(i q) := one_le_pow₀ (by norm_num)
    have hl := hloq q hq
    have hden : (X-2)*(4:ℚ)^(i q)≤(q:ℚ)-1 := by nlinarith
    have hden0 : 0<(X-2)*(4:ℚ)^(i q) := by positivity
    have hq0 : (0:ℚ)<(q:ℚ)-1 := hden0.trans_le hden
    rw [← div_mul_eq_div_mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) hden0 hden
  have hgeo : (∑ j∈T.image i,(1:ℚ)/4^j)≤4/3 := by
    have hgeom :=
      E1052Pure13.geometric 4 (by norm_num) (S := T.image i) (lo := 0)
        (fun _ _ => Nat.zero_le _)
    norm_num at hgeom ⊢
    exact hgeom
  calc
    _ ≤ ∑ q∈T,(2/(X-2))*(1/(4:ℚ)^(i q)) := Finset.sum_le_sum hterm
    _ = (2/(X-2))*∑ j∈T.image i,(1:ℚ)/4^j := by rw [Finset.mul_sum,Finset.sum_image hinj]
    _ ≤ (2/(X-2))*(4/3) := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = _ := by
      change (2/(X-2))*(4/3) = 8/(3*(X-2))
      field_simp [ne_of_gt (sub_pos.mpr hX)]; ring

end E1052LargeZ

namespace E1052LargeZ

open scoped BigOperators

private theorem higher_power_sum {T : Finset ℕ} {z Z : ℕ}
    (hZ : 11≤ Z) (hlo : Z≤ z)
    (hT : ∀ q∈T, ∃ k j : ℕ, 1≤ k ∧ 2≤ j ∧ q+1=2^k*z^j) :
    (∑ q∈T,(2:ℚ)/((q:ℚ)-1))≤3/(Z:ℚ)^2 := by
  classical
  let k (q : ℕ) := if h : q∈T then (hT q h).choose else 0
  let j (q : ℕ) := if h : q∈T then (hT q h).choose_spec.choose else 0
  have data (q : ℕ) (hq : q∈T) :
      1≤ k q ∧ 2≤ j q ∧ q+1=2^(k q)*z^(j q) := by
    simpa only [k,j,dif_pos hq] using (hT q hq).choose_spec.choose_spec
  let f (q : ℕ) := (k q,j q)
  let w (x : ℕ × ℕ) := (1:ℚ)/2^x.1 * (1/(Z:ℚ)^x.2)
  have hinj : ∀ x∈T,∀ y∈T,f x=f y → x=y := by
    intro x hx y hy hf
    have he := (data x hx).2.2
    have hk := congrArg Prod.fst hf
    have hj := congrArg Prod.snd hf
    change k x=k y at hk
    change j x=j y at hj
    rw [hk,hj,← (data y hy).2.2] at he
    omega
  have hsub : T.image f⊆(T.image k) ×ˢ (T.image j) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq,Finset.mem_image_of_mem _ hq⟩
  have hZq : (11:ℚ)≤ Z := by exact_mod_cast hZ
  have hZz : (Z:ℚ)≤ z := by exact_mod_cast hlo
  have hZ1 : (1:ℚ)< Z := by linarith
  have hZ0 : (0:ℚ)< Z := by linarith
  have hk : (∑ i∈T.image k,(1:ℚ)/2^i)≤1 := by
    have h := E1052Pure13.geometric 2 (by norm_num) (S:=T.image k) (lo:=1) (by
      intro i hi
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
      exact (data q hq).1)
    norm_num at h
    simpa only [one_div] using h
  have hj : (∑ i∈T.image j,(1:ℚ)/(Z:ℚ)^i)≤(1/(Z:ℚ)^2)/(1-1/Z) := by
    apply E1052Pure13.geometric _ hZ1
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact (data q hq).2.1
  have hterm (q : ℕ) (hq : q∈T) :
      (2:ℚ)/((q:ℚ)-1)≤(5/2)*w (f q) := by
    let V := (2:ℚ)^(k q)*(Z:ℚ)^(j q)
    have htwo : (2:ℚ)≤(2:ℚ)^(k q) := by
      simpa using (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) (data q hq).1)
    have hsq : (Z:ℚ)^2≤(Z:ℚ)^(j q) := pow_le_pow_right₀ hZ1.le (data q hq).2.1
    have hv : (10:ℚ)≤ V := by
      have h := mul_le_mul htwo hsq (sq_nonneg (Z:ℚ)) (by positivity)
      change 2*(Z:ℚ)^2 ≤ V at h
      nlinarith [sq_nonneg ((Z:ℚ)-11)]
    have hVq : V≤(q:ℚ)+1 := by
      rw [show (q:ℚ)+1=(2:ℚ)^(k q)*(z:ℚ)^(j q) by exact_mod_cast (data q hq).2.2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ0.le hZz _) (by positivity)
    have hv0 : 0< V-2 := by linarith
    have hqden : V-2≤(q:ℚ)-1 := by linarith
    calc
      _ ≤ 2/(V-2) := div_le_div_of_nonneg_left (by norm_num) hv0 hqden
      _ ≤ (5/2)*(1/V) := by
        rw [mul_one_div]
        apply (div_le_div_iff₀ hv0 (by linarith)).mpr
        linarith
      _ = _ := by dsimp only [V,w,f]; rw [div_mul_eq_div_mul_one_div]
  have hG : (∑ q∈T,w (f q))≤(1/(Z:ℚ)^2)/(1-1/Z) := by
    calc
      _ = ∑ p∈T.image f,w p := (Finset.sum_image hinj).symm
      _ ≤ ∑ p∈(T.image k) ×ˢ (T.image j),w p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [w]; positivity)
      _ = (∑ i∈T.image k,(1:ℚ)/2^i)*(∑ i∈T.image j,(1:ℚ)/(Z:ℚ)^i) := by
        rw [Finset.sum_product,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ ≤ _ := by
        simpa using mul_le_mul hk hj (Finset.sum_nonneg (fun _ _ => by positivity)) zero_le_one
  have hzden : 0<1-1/(Z:ℚ) :=
    sub_pos.mpr ((div_lt_iff₀ hZ0).mpr (by simpa using hZ1))
  calc
    _ ≤ ∑ q∈T,(5/2)*w (f q) := Finset.sum_le_sum hterm
    _ = (5/2)*∑ q∈T,w (f q) := (Finset.mul_sum _ _ _).symm
    _ ≤ (5/2)*((1/(Z:ℚ)^2)/(1-1/Z)) := mul_le_mul_of_nonneg_left hG (by norm_num)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hzden).mpr
      have hZinv : 1/(Z:ℚ)≤1/6 := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      have hden : (5/2:ℚ)≤3*(1-1/(Z:ℚ)) := by linarith
      have h := mul_le_mul_of_nonneg_right hden (by positivity : 0≤1/(Z:ℚ)^2)
      simpa only [div_eq_mul_inv,one_mul,mul_assoc,mul_left_comm,mul_comm] using h

/-- Combine the parity-constrained first power with the higher-power tail. -/
theorem terminal_product {T : Finset ℕ} {β : ℕ→ℚ} {z Z s : ℕ}
    (hZ : 11≤ Z) (hlo : Z≤ z)
    (hcase : (z%3=1 ∧ s=1) ∨ (z%3=2 ∧ s=2))
    (hT : ∀ q∈T,q%3=1 ∧ ∃ k j : ℕ,1≤ k ∧ 1≤ j ∧ q+1=2^k*z^j)
    (hβ : ∀ q∈T,0≤β q ∧ β q≤((q:ℚ)+1)/((q:ℚ)-1)) :
    (∏ q∈T,β q)≤1/(1-(8/(3*((2:ℚ)^s*Z-2))+3/(Z:ℚ)^2)) := by
  classical
  let U := T.filter (fun q => ∃ k : ℕ,1≤ k ∧ q+1=2^k*z)
  let V := T.filter (fun q => ¬∃ k : ℕ,1≤ k ∧ q+1=2^k*z)
  have hU : (∑ q∈U,(2:ℚ)/((q:ℚ)-1))≤8/(3*((2:ℚ)^s*Z-2)) :=
    first_power_sum hZ hlo hcase (fun q h =>
      ⟨(hT q (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩)
  have hV : (∑ q∈V,(2:ℚ)/((q:ℚ)-1))≤3/(Z:ℚ)^2 := by
    apply higher_power_sum hZ hlo
    intro q hq
    obtain ⟨k,j,hk,hj,he⟩ := (hT q (Finset.mem_filter.mp hq).1).2
    have hne : j≠1 := by
      rintro rfl
      exact (Finset.mem_filter.mp hq).2 ⟨k,hk,by simpa using he⟩
    exact ⟨k,j,hk,by omega,he⟩
  have hAll : (∑ q∈T,(2:ℚ)/((q:ℚ)-1))≤8/(3*((2:ℚ)^s*Z-2))+3/(Z:ℚ)^2 := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun q => ∃ k : ℕ,1≤ k ∧ q+1=2^k*z)]
    exact add_le_add hU hV
  have hden (q : ℕ) (hq : q∈T) : (0:ℚ)<(q:ℚ)-1 := by
    obtain ⟨k,j,hk,hj,he⟩ := (hT q hq).2
    have htwo : 2≤(2:ℕ)^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
    have hz : 11≤ z^j := (hZ.trans hlo).trans (Nat.le_self_pow (by omega) _)
    have h := Nat.mul_le_mul htwo hz
    rw [← he] at h
    have hqgt : 1< q := by omega
    have hq' : (1:ℚ)< q := by exact_mod_cast hqgt
    linarith
  have hZq : (11:ℚ)≤ Z := by exact_mod_cast hZ
  have hs : 1 ≤ s := by rcases hcase with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have h2 : (2:ℚ)≤(2:ℚ)^s := by
    simpa using pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) hs
  have h22 : (22:ℚ)≤(2:ℚ)^s*Z := by
    have h := mul_le_mul h2 hZq (by norm_num) (by positivity)
    norm_num at h
    exact h
  have hfirst : 8/(3*((2:ℚ)^s*Z-2)) ≤ 8/60 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hsecond : 3/(Z:ℚ)^2≤3/121 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [sq_nonneg ((Z:ℚ)-11)]
  have hc : 8/(3*((2:ℚ)^s*Z-2))+3/(Z:ℚ)^2<1 := by linarith
  have hprod := E1052ThickBudget.product_bound_of_sum T
    (fun q => (2:ℚ)/((q:ℚ)-1)) _ (fun q h => div_nonneg (by norm_num) (hden q h).le) hAll hc
  calc
    _ ≤ ∏ q∈T,((q:ℚ)+1)/((q:ℚ)-1) :=
      Finset.prod_le_prod (fun q h => (hβ q h).1) (fun q h => (hβ q h).2)
    _ = ∏ q∈T,(1+(2:ℚ)/((q:ℚ)-1)) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [show (q:ℚ)+1=((q:ℚ)-1)+2 by ring,add_div,div_self (hden q hq).ne']
    _ ≤ _ := hprod

end E1052LargeZ

namespace E1052LargeZ

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen prime_dvd_prime_pow two_pow_of_no_odd_prime zleaf_form)

private theorem four_core_floor {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (h3 : 3∈P) (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P)
    (hprod : (∏ p∈P,(1+1/(p:ℚ)))<2)
    {q : ℕ} (hq : q∈P) (hq3 : q≠3) (hq5 : q≠5) (hq7 : q≠7) (hq13 : q≠13) : 64< q := by
  let A : Finset ℕ := {3,5,7,13}
  have hA : A⊆P := by
    intro p hp
    simp only [A,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have hqA : q∉A := by simp [A,hq3,hq5,hq7,hq13]
  have hIns : insert q A⊆P := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact hq
    · exact hA hp
  have small := Finset.prod_le_prod_of_subset_of_one_le
    (f:=fun p : ℕ => 1+1/(p:ℚ)) hIns (fun _ _ => by positivity)
    (fun p _ _ => by
      have h : (0:ℚ)≤1/(p:ℚ) := by positivity
      linarith)
  have hconst : (∏ p∈A,(1+1/(p:ℚ)))=128/65 := by
    norm_num [A,Finset.prod_insert]
  rw [Finset.prod_insert hqA,hconst] at small
  by_contra! hq64
  have hpos : (0:ℚ)< q := by exact_mod_cast (hP q hq).pos
  have hdiv : (1:ℚ)/64≤1/(q:ℚ) :=
    one_div_le_one_div_of_le hpos (by exact_mod_cast hq64)
  nlinarith

private theorem mersenne_large {q : ℕ} (hprime : q.Prime) (hq : 64< q) (h127 : q≠127)
    (hshape : ∃ k : ℕ,q+1=2^k) : ∃ i : ℕ,6 ≤ i ∧ q+1=2*4^i := by
  obtain ⟨k,hk⟩ := hshape
  obtain ⟨i,_,hi⟩ := No13ElevenCompletion.mersenne_odd_form hprime (by omega) hk
  refine ⟨i,?_,hi⟩
  by_contra! h
  interval_cases i <;> norm_num at hi <;> try omega
  · have hq' : q=511 := by omega
    subst q
    norm_num at hprime
  · have hq' : q=2047 := by omega
    subst q
    norm_num at hprime

/-- The large-z cases of the large-13-donor branch. The full simple-prime
forest pairs the compulsory four small primes before the two tail estimates. -/
theorem bulk_false {a e z Z s : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (_hz13 : z≠13) (hzlo : 11≤ z) (hZ : 11≤ Z) (hlo : Z≤ z)
    (hcase : (z%3=1 ∧ s=1) ∨ (z%3=2 ∧ s=2))
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (h3 : 3∈P) (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P)
    (E : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p))
    (only3 : ∀ p∈P,3∣p+1→p=5) (no5 : ∀ p∈P,¬5∣p+1)
    (only7 : ∀ p∈P,7∣p+1→p=13)
    (donor : ∀ p∈P,103≤ p→13∣p+1→4549≤ p)
    (ha : 32≤ a) (he : 8≤ e)
    (hReg : (127∉P ∧ s=1 ∧ Z=95) ∨ (127∉P ∧ s=2 ∧ Z=51) ∨
      (127∈P ∧ s=1 ∧ Z=232) ∨ (127∈P ∧ s=2 ∧ Z=119)) : False := by
  classical
  have hz2 : z≠2 := by omega
  have hz0 : (0:ℚ)< z := by exact_mod_cast hz.pos
  have ratio : (((1+z^e : ℕ):ℚ)/((z^e : ℕ):ℚ))=1+1/(z:ℚ)^e := by
    push_cast
    rw [add_div,div_self (pow_pos hz0 e).ne',add_comm]
  have Eq := E1052ThickBalance.abundance_identity
    (fun p hp => (hP p hp).1.pos) (pow_pos hz.pos e) E
  rw [ratio] at Eq
  have normgt : (1:ℚ)<(1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e) := by
    have h1 : (1:ℚ)<1+1/(2:ℚ)^a := by
      have h : (0:ℚ)<1/(2:ℚ)^a := by positivity
      linarith
    have h2 : (1:ℚ)≤1+1/(z:ℚ)^e := by
      have h : (0:ℚ)≤1/(z:ℚ)^e := by positivity
      linarith
    exact h1.trans_le (by simpa using mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℚ)≤1+1/(2:ℚ)^a))
  have hprod : (∏ p∈P,(1+1/(p:ℚ)))<2 := by
    by_contra! h
    have h' : 2<(1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e)*2 := by
      simpa using mul_lt_mul_of_pos_right normgt (show (0:ℚ)<2 by norm_num)
    have h'' : (1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e)*2≤2 := by
      simpa only [Eq] using mul_le_mul_of_nonneg_left h (show
        (0:ℚ)≤(1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e) by positivity)
    exact (not_lt_of_ge h'') h'
  obtain ⟨β,bw,bt,b3,b7,b127⟩ := E1052NonThirteen.exists_bulk_weights hP only3 no5 only7 donor
  obtain ⟨L,hLP,hEnd,global⟩ := master_gen hP (prime_dvd_prime_pow hz)
    (pow_pos hz.pos e) E β bw (fun p hp c hc hd _ hn => bt p hp c hc hd hn)
  rw [ratio] at global
  have wL (q : ℕ) (hq : q∈L) : 0≤β q ∧ β q≤((q:ℚ)+1)/((q:ℚ)-1) :=
    ⟨le_trans (by positivity) (bw q (hLP hq)).1,(bw q (hLP hq)).2⟩
  have no5L (q : ℕ) (hq : q∈L) : q≠5 := by
    rintro rfl
    have hz3 := mem_singleton.mp (hEnd 5 hq 3 Nat.prime_three (by decide) (by decide))
    omega
  have no13L (q : ℕ) (hq : q∈L) : q≠13 := by
    rintro rfl
    have hz7 := mem_singleton.mp (hEnd 13 hq 7 (by norm_num) (by decide) (by decide))
    omega
  let M := L.filter (fun q => ¬z∣q+1)
  let U := L.filter (fun q => z∣q+1)
  have mL : M⊆L := filter_subset _ _
  have uL : U⊆L := filter_subset _ _
  let K : Finset ℕ := if 127∈P then {3,7,127} else {3,7}
  let Msmall := M.filter (fun q => q∈K)
  let Mbig := M.filter (fun q => q∉K)
  have hsK : Msmall⊆K := fun _ h => (mem_filter.mp h).2
  have hsL : Msmall⊆L := (filter_subset _ _).trans mL
  have hbM : Mbig⊆M := filter_subset _ _
  have hbL : Mbig⊆L := hbM.trans mL
  have Kvals (q : ℕ) (hq : q∈K) : 1≤β q := by
    have hopts : q=3 ∨ q=7 ∨ q=127 := by
      by_cases H : 127∈P
      · simpa [K,H] using hq
      · simp only [K,H,if_false,mem_insert,mem_singleton] at hq
        exact hq.elim Or.inl (fun h => Or.inr (Or.inl h))
    rcases hopts with rfl|rfl|rfl <;> norm_num [b3,b7,b127]
  have Kprod : (∏ p∈K,β p)=(128/65)*(4550/4548)*
      (if 127∈P then (128/127)*(2032/2030) else 1) := by
    by_cases H : 127∈P <;> norm_num [K,H,b3,b7,b127,Finset.prod_insert]
  have smallcap : (∏ p∈Msmall,β p)≤(128/65)*(4550/4548)*
      (if 127∈P then (128/127)*(2032/2030) else 1) := by
    rw [← Kprod]
    exact Finset.prod_le_prod_of_subset_of_one_le hsK
      (fun q h => (wL q (hsL h)).1) (fun q h _ => Kvals q h)
  have mbigShape (q : ℕ) (hq : q∈Mbig) :
      ∃ i : ℕ,6 ≤ i ∧ q+1=2*4^i := by
    have hqP := hLP (hbL hq)
    have hk := (mem_filter.mp hq).2
    have q3 : q≠3 := by rintro rfl; apply hk; by_cases H : 127∈P <;> simp [K,H]
    have q7 : q≠7 := by rintro rfl; apply hk; by_cases H : 127∈P <;> simp [K,H]
    have q127 : q≠127 := by rintro rfl; exact hk (by simp [K,hqP])
    have hfloor := four_core_floor (fun p hp => (hP p hp).1) h3 h5 h7 h13 hprod hqP
      q3 (no5L q (hbL hq)) q7 (no13L q (hbL hq))
    refine mersenne_large (hP q hqP).1 hfloor q127 (two_pow_of_no_odd_prime ?_)
    intro p hp hp2 hd
    have he := mem_singleton.mp (hEnd q (hbL hq) p hp hp2 hd)
    exact (mem_filter.mp (hbM hq)).2 (he ▸ hd)
  have mbigcap :=
    No13ElevenCompletion.odd_dyadic_tail (k₀:=6) (by decide) mbigShape
      (fun q h => wL q (hbL h))
  have mbigcap' : (∏ p∈Mbig,β p)≤(8192/8189:ℚ) := by norm_num at mbigcap ⊢; exact mbigcap
  have msplit : (∏ p∈M,β p)=(∏ p∈Msmall,β p)*(∏ p∈Mbig,β p) :=
    (prod_filter_mul_prod_filter_not M (fun q => q∈K) β).symm
  have mc : (∏ p∈M,β p)≤(128/65)*(4550/4548)*(8192/8189)*
      (if 127∈P then (128/127)*(2032/2030) else 1) := by
    rw [msplit]
    have b0 : (0:ℚ)≤(128/65)*(4550/4548)*
        (if 127∈P then (128/127)*(2032/2030) else 1) := by
      by_cases H : 127∈P <;> norm_num [H]
    have h := mul_le_mul smallcap mbigcap'
      (prod_nonneg fun q h => (wL q (hbL h)).1) b0
    exact h.trans_eq (by ring)
  have shape (q : ℕ) (hq : q∈U) :
      q%3=1 ∧ ∃ k j : ℕ,1≤ k ∧ 1≤ j ∧ q+1=2^k*z^j := by
    have hqL := uL hq
    have hqP := hLP hqL
    have hprime := (hP q hqP).1
    refine ⟨?_,zleaf_form hz hz2 hprime (hP q hqP).2 (hEnd q hqL) ?_⟩
    · by_contra h
      rcases (show q%3=0 ∨ q%3=2 by omega) with hz0|hz2'
      · have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp
          (Nat.dvd_of_mod_eq_zero hz0)
        have hd := (mem_filter.mp hq).2
        rw [← heq] at hd
        have hle := Nat.le_of_dvd (by decide : 0<3+1) hd
        omega
      · exact no5L q hqL (only3 q hqP (Nat.dvd_of_mod_eq_zero (by omega)))
    · rintro ⟨k,hk⟩
      have hd := (mem_filter.mp hq).2
      rw [hk] at hd
      exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd))
  have uc := terminal_product hZ hlo hcase shape (fun q hq => wL q (uL hq))
  rw [← prod_filter_mul_prod_filter_not L (fun q => z∣q+1) β] at global
  have leaves := mul_le_mul uc mc
    (prod_nonneg fun q hq => (wL q (mL hq)).1)
    (le_trans (prod_nonneg fun q hq => (wL q (uL hq)).1) uc)
  have bin : 1+1/(2:ℚ)^a≤1+1/(2:ℚ)^32 := by
    have h := one_div_le_one_div_of_le (show (0:ℚ)<(2:ℚ)^32 by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha)
    linarith
  have rep : 1+1/(z:ℚ)^e≤1+1/(11:ℚ)^8 := by
    have hzq : (11:ℚ)≤ z := by exact_mod_cast hzlo
    have hf : (11:ℚ)^8≤(z:ℚ)^8 := pow_le_pow_left₀ (by norm_num) hzq _
    have hs' : (z:ℚ)^8≤(z:ℚ)^e := pow_le_pow_right₀ (by linarith) he
    have h := one_div_le_one_div_of_le (show (0:ℚ)<(11:ℚ)^8 by positivity) (hf.trans hs')
    linarith
  have hnorm := mul_le_mul bin rep (by positivity) (by positivity)
  have hfinal := mul_le_mul hnorm leaves
    (mul_nonneg (prod_nonneg fun q hq => (wL q (uL hq)).1)
      (prod_nonneg fun q hq => (wL q (mL hq)).1))
    (by positivity : (0:ℚ)≤(1+1/(2:ℚ)^32)*(1+1/(11:ℚ)^8))
  have margin := E1052FiniteZ.bulk_numeric (present:=127∈P) hReg
  have hup : (1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^e)*
       ((∏ q∈U,β q)*(∏ q∈M,β q)) < 2 := by
    apply hfinal.trans_lt
    simpa only [mul_assoc,mul_left_comm,mul_comm] using margin
  exact (not_lt_of_ge global) hup

end E1052LargeZ

namespace E1052LargeZ

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow five_dvd_two_pow_add_one)

/-- Transfer the abstract large-prime contradiction to the original integer.
The abstract estimate is an explicit premise so this bridge can be audited
separately; the final reduction supplies its proved `bulk_false` theorem. -/
theorem physical_thresholds
    (bulk : ∀ {a e z Z s : ℕ} {P : Finset ℕ},
      z.Prime → z ≠ 13 → 11 ≤ z → 11 ≤ Z → Z ≤ z →
      ((z % 3 = 1 ∧ s = 1) ∨ (z % 3 = 2 ∧ s = 2)) →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∈ P → 5 ∈ P → 7 ∈ P → 13 ∈ P →
      (2 ^ a + 1) * (1 + z ^ e) * (∏ p ∈ P, (p + 1)) =
        2 ^ (a + 1) * z ^ e * (∏ p ∈ P, p) →
      (∀ p ∈ P, 3 ∣ p + 1 → p = 5) →
      (∀ p ∈ P, ¬5 ∣ p + 1) → (∀ p ∈ P, 7 ∣ p + 1 → p = 13) →
      (∀ p ∈ P, 103 ≤ p → 13 ∣ p + 1 → 4549 ≤ p) →
      32 ≤ a → 8 ≤ e →
      ((127 ∉ P ∧ s = 1 ∧ Z = 95) ∨ (127 ∉ P ∧ s = 2 ∧ Z = 51) ∨
       (127 ∈ P ∧ s = 1 ∧ Z = 232) ∨ (127 ∈ P ∧ s = 2 ∧ Z = 119)) → False)
    {n z : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hzlo : 11 ≤ z) (hz13 : z ≠ 13)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (exponent : n.factorization z % 8 = 0)
    (binary : padicValNat 2 n % 4 = 2)
    (three : 3 ∣ n) (five : 5 ∣ n) (seven : 7 ∣ n) (thirteen : 13 ∣ n)
    (largeDonor : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ z →
      103 ≤ p → 13 ∣ p + 1 → 4549 ≤ p)
    (large : 32 ≤ padicValNat 2 n) :
    (¬127 ∣ n ∧ (z % 3 = 1 → z < 95) ∧ (z % 3 = 2 → z < 51)) ∨
    (127 ∣ n ∧ z ≠ 127 ∧ (z % 3 = 1 → z < 232) ∧ (z % 3 = 2 → z < 119)) := by
  classical
  have hn : n ≠ 0 := unitary.2.ne'
  have hz2 : z ≠ 2 := by omega
  have square : z ^ 2 ∣ n := ((unique z).mpr rfl).2.2
  have zpf : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self z two_ne_zero).trans square, hn⟩
  have simple (q : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hqz : q ≠ z) :
      n.factorization q = 1 := by
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hq
    have positive := prime.factorization_pos_of_dvd hn divides
    by_contra hne
    have ge : 2 ≤ n.factorization q := by omega
    exact hqz ((unique q).mp ⟨prime, hq2, (prime.pow_dvd_iff_le_factorization hn).mpr ge⟩)
  obtain ⟨primes, balance⟩ := kernel_balance_one unitary zpf hz2 simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({z} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at primes
  change (2 ^ padicValNat 2 n + 1) * (1 + z ^ n.factorization z) *
    (∏ p ∈ P, (p + 1)) =
    2 ^ (padicValNat 2 n + 1) * z ^ n.factorization z * (∏ p ∈ P, p) at balance
  have mem_iff {q : ℕ} : q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∣ n := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hn,
      and_true, Finset.mem_singleton]
    tauto
  have inThree : 3 ∈ P := mem_iff.mpr ⟨Nat.prime_three, by decide, by omega, three⟩
  have inFive : 5 ∈ P := mem_iff.mpr ⟨Nat.prime_five, by decide, by omega, five⟩
  have inSeven : 7 ∈ P := mem_iff.mpr ⟨by norm_num, by decide, by omega, seven⟩
  have inThirteen : 13 ∈ P := mem_iff.mpr ⟨by norm_num, by decide, hz13.symm, thirteen⟩
  obtain ⟨_, _, exclusive, seed, _, _, _, _⟩ :=
    facts primes (prime_dvd_prime_pow hz) balance
  have onlyThree (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p + 1) : p = 5 :=
    exclusive 3 Nat.prime_three (by decide) (by simpa using (show 3 ≠ z by omega))
      p hp 5 inFive hd (by decide)
  have noFive := seed 5 Nat.prime_five (by decide)
    (by simpa using (show 5 ≠ z by omega)) (five_dvd_two_pow_add_one binary)
  have onlySeven (p : ℕ) (hp : p ∈ P) (hd : 7 ∣ p + 1) : p = 13 :=
    exclusive 7 (by norm_num) (by decide) (by simpa using (show 7 ≠ z by omega))
      p hp 13 inThirteen hd (by decide)
  have donor (p : ℕ) (hp : p ∈ P) (h103 : 103 ≤ p) (hd : 13 ∣ p + 1) :
      4549 ≤ p := by
    obtain ⟨prime, _, pz, divides⟩ := mem_iff.mp hp
    exact largeDonor p prime divides pz h103 hd
  have e2 : 2 ≤ n.factorization z := (hz.pow_dvd_iff_le_factorization hn).mp square
  have e8 : 8 ≤ n.factorization z := by omega
  have absent (h : 127 ∉ P) :
      (z % 3 = 1 → z < 95) ∧ (z % 3 = 2 → z < 51) := by
    constructor
    · intro residue
      by_contra! lower
      exact bulk hz hz13 hzlo (by decide) lower (Or.inl ⟨residue,rfl⟩)
        primes inThree inFive inSeven inThirteen balance onlyThree noFive onlySeven
        donor large e8 (Or.inl ⟨h,rfl,rfl⟩)
    · intro residue
      by_contra! lower
      exact bulk hz hz13 hzlo (by decide) lower (Or.inr ⟨residue,rfl⟩)
        primes inThree inFive inSeven inThirteen balance onlyThree noFive onlySeven
        donor large e8 (Or.inr (Or.inl ⟨h,rfl,rfl⟩))
  have present (h : 127 ∈ P) :
      (z % 3 = 1 → z < 232) ∧ (z % 3 = 2 → z < 119) := by
    constructor
    · intro residue
      by_contra! lower
      exact bulk hz hz13 hzlo (by decide) lower (Or.inl ⟨residue,rfl⟩)
        primes inThree inFive inSeven inThirteen balance onlyThree noFive onlySeven
        donor large e8 (Or.inr (Or.inr (Or.inl ⟨h,rfl,rfl⟩)))
    · intro residue
      by_contra! lower
      exact bulk hz hz13 hzlo (by decide) lower (Or.inr ⟨residue,rfl⟩)
        primes inThree inFive inSeven inThirteen balance onlyThree noFive onlySeven
        donor large e8 (Or.inr (Or.inr (Or.inr ⟨h,rfl,rfl⟩)))
  have hz127 : z ≠ 127 := by
    intro equality
    have notSimple : 127 ∉ P := by
      intro hp
      exact (mem_iff.mp hp).2.2.1 equality.symm
    have less := (absent notSimple).1 (by omega)
    omega
  by_cases divides : 127 ∣ n
  · have hp : 127 ∈ P := mem_iff.mpr ⟨by norm_num, by decide, hz127.symm, divides⟩
    exact Or.inr ⟨divides,hz127,present hp⟩
  · have hp : 127 ∉ P := fun h => divides (mem_iff.mp h).2.2.2
    exact Or.inl ⟨divides,absent hp⟩

end E1052LargeZ

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 2 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) → (let a := padicValNat 2 n
  Squarefree (2^a+1) ∧ (∀ q : ℕ, q.Prime → q ≠ 5 → q ∣ 2^a+1 → 4549 ≤ q ∧ q%12=1) ∧
  (∀ d : ℕ, d=307 ∨ d=409 ∨ d=433 ∨ d=499 → ¬d ∣ u) ∧
  z^(n.factorization z) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase z, (p+1)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 4549 ≤ p ∧ 13 ∣ p+1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ z → 103 ≤ p → 13 ∣ p+1 → 4549 ≤ p) → ¬127 ∣ n →
    z ∈ ({11,17,19,23,29,31,37,41,43,47,61,67,73,79} : Finset ℕ) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 2 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) → (let a := padicValNat 2 n
  Squarefree (2^a+1) ∧ (∀ q : ℕ, q.Prime → q ≠ 5 → q ∣ 2^a+1 → 4549 ≤ q ∧ q%12=1) ∧
  (∀ d : ℕ, d=307 ∨ d=409 ∨ d=433 ∨ d=499 → ¬d ∣ u) ∧
  z^(n.factorization z) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase z, (p+1)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 4549 ≤ p ∧ 13 ∣ p+1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ z → 103 ≤ p → 13 ∣ p+1 → 4549 ≤ p) → 127 ∣ n →
    z ∈ ({11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,139,151,157,163,181,193,199,211,223,229} : Finset ℕ) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨A,absent⟩ ⟨B,present⟩
  refine ⟨max 32 (max A B), ?_⟩
  intro n hn z hz lo hi unique he binary h20 h28 three five seven thirteen
    u hu ha index info supplied donor
  by_cases small : padicValNat 2 n < 32
  · exact (Nat.le_of_lt small).trans (le_max_left 32 (max A B))
  have large : 32 ≤ padicValNat 2 n := Nat.le_of_not_gt small
  by_cases repeated13 : z = 13
  · subst z
    have bound := E1052Thirteen.repeated_thirteen_bound hn unique binary five he donor
    exact False.elim (Nat.not_lt.mpr ((by decide : 20 ≤ 32).trans large) bound)
  have bounds := E1052LargeZ.physical_thresholds (@E1052LargeZ.bulk_false)
    hn hz lo repeated13 unique he binary three five seven thirteen donor large
  rcases bounds with ⟨no127,lo1,lo2⟩ | ⟨yes127,ne127,lo1,lo2⟩
  · have cases := E1052FiniteZ.absent_cases hz lo repeated13 lo1 lo2
    exact (absent n hn z hz lo hi unique he binary h20 h28 three five seven thirteen
      u hu ha index info supplied donor no127 cases).trans
      ((le_max_left A B).trans (le_max_right 32 (max A B)))
  · have cases := E1052FiniteZ.present_cases hz lo repeated13 ne127 lo1 lo2
    exact (present n hn z hz lo hi unique he binary h20 h28 three five seven thirteen
      u hu ha index info supplied donor yes127 cases).trans
      ((le_max_right A B).trans (le_max_right 32 (max A B)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H2_R1
