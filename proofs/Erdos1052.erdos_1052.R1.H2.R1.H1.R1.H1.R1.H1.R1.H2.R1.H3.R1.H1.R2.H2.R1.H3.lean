import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section

/-!
The shifts of the support primes form a forest with at most two contributions
from 3. The large-prime tail contributes too little to cross the abundance gap.
The two remaining finite problems concern the cutoff prefix with at most one
factor of 3 and with exactly two factors of 3, respectively.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1

open Finset
open scoped BigOperators

namespace FermatTail

theorem chargeToLeaves {V E : Finset ℕ} (leaves : E ⊆ V) (cost pot : ℕ → ℚ)
    (localBound : ∀ r ∈ V, cost r ≤ pot r)
    (child : ∀ i ∈ V \ E, ∃ r ∈ V, r ∣ i + 1)
    (parentUnique : ∀ r ∈ V, ∀ i ∈ V, ∀ j ∈ V, r ∣ i + 1 → r ∣ j + 1 → i = j)
    (edgeBound : ∀ r ∈ V, ∀ i ∈ V, r ∣ i + 1 → cost r + pot i ≤ pot r) :
    ∑ r ∈ V, cost r ≤ ∑ r ∈ E, pot r := by
  classical
  let I := V \ E
  choose! next hnext using child
  have inj : Set.InjOn next (I : Set ℕ) := by
    intro i hi j hj eq
    have hiV := (Finset.mem_sdiff.mp hi).1
    have hjV := (Finset.mem_sdiff.mp hj).1
    exact parentUnique _ (hnext i hi).1 i hiV j hjV (hnext i hi).2 (eq ▸ (hnext j hj).2)
  have imageSub : I.image next ⊆ V := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact (hnext i hi).1
  have payment : ∑ i ∈ I, pot i ≤ ∑ r ∈ V, (pot r - cost r) := calc
    _ ≤ ∑ i ∈ I, (pot (next i) - cost (next i)) := Finset.sum_le_sum fun i hi =>
      le_sub_iff_add_le'.mpr (edgeBound _ (hnext i hi).1 _ (Finset.mem_sdiff.mp hi).1 (hnext i hi).2)
    _ = ∑ r ∈ I.image next, (pot r - cost r) := (Finset.sum_image (f := fun r => pot r - cost r) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg imageSub fun r hr _ => sub_nonneg.mpr (localBound r hr)
  have split : ∑ i ∈ I, pot i + ∑ r ∈ E, pot r = ∑ r ∈ V, pot r := Finset.sum_sdiff leaves
  rw [Finset.sum_sub_distrib, ← split] at payment
  linarith

private theorem cap (r : ℕ) : (2 : ℚ) / max 100000 ((r : ℚ) - 1) ≤ 2 / 100000 := by
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_max_left _ _)

private theorem hi_cast {r : ℕ} (hr : 100000 < r) : (100001 : ℚ) ≤ (r : ℚ) := by
  exact_mod_cast (show 100001 ≤ r by omega)

private theorem local_bound (r : ℕ) :
    (if 100000 < r then (1 : ℚ) / ((r : ℚ) + 1) else 0) ≤
      2 / max 100000 ((r : ℚ) - 1) := by
  by_cases h : 100000 < r
  · have hr := hi_cast h
    have hp : (0 : ℚ) < (r : ℚ) - 1 := by linarith
    have hm : max 100000 ((r : ℚ) - 1) = (r : ℚ) - 1 := max_eq_right (by linarith)
    rw [if_pos h, hm]
    have hdiv : (1 : ℚ) / ((r : ℚ) + 1) ≤ 1 / ((r : ℚ) - 1) :=
      div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
    have hp' : (0 : ℚ) ≤ 1 / ((r : ℚ) - 1) := by positivity
    have htwo : (2 : ℚ) / ((r : ℚ) - 1) = 2 * (1 / ((r : ℚ) - 1)) := by ring
    linarith only [hdiv, hp', htwo]
  · rw [if_neg h]
    exact div_nonneg (by norm_num) (le_trans (by norm_num) (le_max_left _ _))

private theorem edge_bound {r i : ℕ}
    (growth : 2 * ((r : ℚ) - 1) ≤ (i : ℚ) - 1) :
    (if 100000 < r then (1 : ℚ) / ((r : ℚ) + 1) else 0) +
      2 / max 100000 ((i : ℚ) - 1) ≤ 2 / max 100000 ((r : ℚ) - 1) := by
  by_cases h : 100000 < r
  · have hr := hi_cast h
    have hp : (0 : ℚ) < (r : ℚ) - 1 := by linarith
    have hm : max 100000 ((r : ℚ) - 1) = (r : ℚ) - 1 := max_eq_right (by linarith)
    rw [if_pos h, hm]
    have lower : 2 * ((r : ℚ) - 1) ≤ max 100000 ((i : ℚ) - 1) :=
      growth.trans (le_max_right _ _)
    have hi : (2 : ℚ) / max 100000 ((i : ℚ) - 1) ≤ 2 / (2 * ((r : ℚ) - 1)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) lower
    have heq : (2 : ℚ) / (2 * ((r : ℚ) - 1)) = 1 / ((r : ℚ) - 1) := by
      field_simp
    rw [heq] at hi
    have hcost : (1 : ℚ) / ((r : ℚ) + 1) ≤ 1 / ((r : ℚ) - 1) :=
      div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
    have htwo : (2 : ℚ) / ((r : ℚ) - 1) = 2 * (1 / ((r : ℚ) - 1)) := by ring
    linarith only [hi, hcost, htwo]
  · have hr : (r : ℚ) ≤ 100000 := by exact_mod_cast (show r ≤ 100000 by omega)
    have hm : max 100000 ((r : ℚ) - 1) = 100000 := max_eq_left (by linarith)
    rw [if_neg h, zero_add, hm]
    exact cap i

private theorem half_sum (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℚ) / 2) ^ i ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp only [pow_succ', ← Finset.mul_sum]
    linarith

private theorem sparse_powers (U : Finset ℕ) (hU : ∀ u ∈ U, 17 ≤ u) :
    ∑ u ∈ U, (4 : ℚ) / (2 : ℚ) ^ u ≤ 1 / 16384 := by
  classical
  let f := fun u : ℕ => u - 17
  let J := U.image f
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro u hu v hv eq
    have u17 := hU u hu
    have v17 := hU v hv
    dsimp [f] at eq
    omega
  have sub : J ⊆ Finset.range (J.sup id + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have bound : ∑ j ∈ J, ((1 : ℚ) / 2) ^ j ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => by positivity)).trans (half_sum _)
  have eq : ∑ u ∈ U, (4 : ℚ) / (2 : ℚ) ^ u =
      (4 / (2 : ℚ) ^ 17) * ∑ j ∈ J, ((1 : ℚ) / 2) ^ j := by
    rw [Finset.mul_sum, Finset.sum_image (f := fun j => (4 / (2 : ℚ) ^ 17) * ((1 : ℚ) / 2) ^ j) inj]
    apply Finset.sum_congr rfl
    intro u hu
    have u17 := hU u hu
    have hue : 17 + f u = u := by dsimp [f]; omega
    conv_lhs => rw [← hue, pow_add]
    rw [div_pow, one_pow]
    field_simp
  rw [eq]
  norm_num at *
  linarith

theorem tailBudget {V E M : Finset ℕ} (leaves : E ⊆ V) (exceptions : M ⊆ E)
    (few : M.card ≤ 5)
    (child : ∀ i ∈ V \ E, ∃ r ∈ V, r ∣ i + 1)
    (parentUnique : ∀ r ∈ V, ∀ i ∈ V, ∀ j ∈ V, r ∣ i + 1 → r ∣ j + 1 → i = j)
    (growth : ∀ r ∈ V, ∀ i ∈ V, r ∣ i + 1 → 2 * ((r : ℚ) - 1) ≤ (i : ℚ) - 1)
    (pure : ∀ r ∈ E \ M, ∃ u : ℕ, 17 ≤ u ∧ r + 1 = 2 ^ u) :
    ∑ r ∈ V.filter (fun r => 100000 < r), 1 / ((r : ℚ) + 1) < 1 / 6000 := by
  classical
  let cost (r : ℕ) : ℚ := if 100000 < r then 1 / ((r : ℚ) + 1) else 0
  let pot (r : ℕ) : ℚ := 2 / max 100000 ((r : ℚ) - 1)
  have charge := chargeToLeaves leaves cost pot (fun r _ => local_bound r) child parentUnique
    (fun r hr i hi h => edge_bound (growth r hr i hi h))
  have hM : ∑ r ∈ M, pot r ≤ (1 : ℚ) / 10000 := by
    calc
      _ ≤ ∑ _r ∈ M, (2 : ℚ) / 100000 := Finset.sum_le_sum fun r _ => cap r
      _ = (M.card : ℚ) * (2 / 100000) := by simp
      _ ≤ _ := by
        have hm : (M.card : ℚ) ≤ 5 := by exact_mod_cast few
        linarith
  choose! exponent he using pure
  let U := (E \ M).image exponent
  have hinj : Set.InjOn exponent ((E \ M : Finset ℕ) : Set ℕ) := by
    intro r hr s hs heq
    have h1 := (he r hr).2
    have h2 := (he s hs).2
    rw [heq] at h1
    omega
  have hU : ∀ u ∈ U, 17 ≤ u := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    exact (he r hr).1
  have hPure : ∑ r ∈ E \ M, pot r ≤ (1 : ℚ) / 16384 := calc
    _ ≤ ∑ r ∈ E \ M, (4 : ℚ) / (2 : ℚ) ^ exponent r := by
      apply Finset.sum_le_sum
      intro r hr
      have heq : (r : ℚ) + 1 = (2 : ℚ) ^ exponent r := by exact_mod_cast (he r hr).2
      rw [← heq]
      dsimp [pot]
      have hd : (0 : ℚ) < ((r : ℚ) + 1) / 2 := by positivity
      have hrl : ((r : ℚ) + 1) / 2 ≤ max 100000 ((r : ℚ) - 1) := by
        by_cases h : (r : ℚ) ≤ 3
        · exact (show ((r : ℚ) + 1) / 2 ≤ 100000 by linarith).trans (le_max_left _ _)
        · exact (show ((r : ℚ) + 1) / 2 ≤ (r : ℚ) - 1 by linarith).trans (le_max_right _ _)
      refine (div_le_div_of_nonneg_left (by norm_num) hd hrl).trans_eq ?_
      field_simp
      norm_num
    _ = ∑ u ∈ U, (4 : ℚ) / (2 : ℚ) ^ u := (Finset.sum_image (f := fun u => (4 : ℚ) / (2 : ℚ) ^ u) hinj).symm
    _ ≤ _ := sparse_powers U hU
  have hSplit : ∑ r ∈ E \ M, pot r + ∑ r ∈ M, pot r = ∑ r ∈ E, pot r := Finset.sum_sdiff exceptions
  rw [← hSplit] at charge
  rw [Finset.sum_filter]
  change ∑ r ∈ V, cost r < _
  linarith

end FermatTail

namespace FermatBalance

theorem ratioBounds {k s Q : ℕ} {V : Finset ℕ} (hk : 21 ≤ k) (hs : 1 < s)
    (hq : 2 ^ (k * s) + 1 = (2 ^ k + 1) * Q)
    (balance : Q * (∏ r ∈ V, (r + 1)) =
      2 ^ (k * (s - 1) - 3) * 3 ^ 2 * (∏ r ∈ V, r)) :
    let ratio := ∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1)
    1000000 / 1125001 < ratio ∧ ratio < 8 / 9 := by
  let d := k * (s - 1)
  let u := 2 ^ d
  let v := 2 ^ (d - 3)
  let P := ∏ r ∈ V, r
  let B := ∏ r ∈ V, (r + 1)
  have hd : 3 ≤ d := by
    have hs' : 1 ≤ s - 1 := by omega
    have hd' := Nat.mul_le_mul_left k hs'
    simp only [mul_one] at hd'
    exact (show 3 ≤ k by omega).trans hd'
  have kadd : k + d = k * s := by
    dsimp [d]
    calc
      k + k * (s - 1) = k * (1 + (s - 1)) := by rw [Nat.mul_add, Nat.mul_one]
      _ = k * s := by rw [show 1 + (s - 1) = s by omega]
  have step : 2 ^ k * u = 2 ^ (k * s) := by rw [show u = 2 ^ d from rfl, ← pow_add, kadd]
  have v8 : v * 8 = u := by
    change 2 ^ (d - 3) * (2 : ℕ) ^ 3 = 2 ^ d
    rw [← pow_add, Nat.sub_add_cancel hd]
  have bal : Q * B = v * 9 * P := balance
  have upos : 1 < u := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : d ≠ 0)
  have qUpper : Q < u := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ k + 1)
    rw [← hq, Nat.add_mul, Nat.one_mul, step]
    exact Nat.add_lt_add_left upos _
  have hBig : (1125000 : ℕ) ≤ 2 ^ k :=
    (by decide : (1125000 : ℕ) ≤ 2 ^ 21).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk)
  have qLower : 9000000 * u < 9000008 * Q := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ k + 1)
    calc
      _ = (9000000 * (2 ^ k + 1)) * u := by ring
      _ ≤ (9000008 * 2 ^ k) * u := Nat.mul_le_mul_right _ (by omega)
      _ = 9000008 * (2 ^ (k * s)) := by rw [mul_assoc, step]
      _ < 9000008 * (2 ^ (k * s) + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide)
      _ = _ := by rw [hq]; ring
  have hB : 0 < B := Finset.prod_pos fun r _ => Nat.succ_pos r
  have lower : 1000000 * B < P * 1125001 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 72 * v)
    calc
      _ = (9000000 * u) * B := by rw [← v8]; ring
      _ < (9000008 * Q) * B := Nat.mul_lt_mul_of_pos_right qLower hB
      _ = 9000008 * (Q * B) := by ring
      _ = _ := by rw [bal]; ring
  have upper : P * 9 < 8 * B := by
    apply Nat.lt_of_mul_lt_mul_left (a := v)
    calc
      _ = Q * B := by rw [bal]; ring
      _ < u * B := Nat.mul_lt_mul_of_pos_right qUpper hB
      _ = _ := by rw [← v8]; ring
  have ratio : (∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1)) = (P : ℚ) / (B : ℚ) := by
    simp [Finset.prod_div_distrib, P, B, Nat.cast_prod]
  have hBQ : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
  dsimp
  rw [ratio]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hBQ]
    exact_mod_cast lower
  · rw [div_lt_div_iff₀ hBQ (by norm_num)]
    exact_mod_cast upper

theorem lossSum (T : Finset ℕ) :
    1 - (∏ r ∈ T, (r : ℚ) / ((r : ℚ) + 1)) ≤ ∑ r ∈ T, 1 / ((r : ℚ) + 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    let u := ∏ r ∈ T, (r : ℚ) / ((r : ℚ) + 1)
    have hu : u ≤ 1 := Finset.prod_le_one (fun _ _ => by positivity)
      (fun r _ => (div_le_one (by positivity)).mpr (by linarith))
    have rel : (a : ℚ) / ((a : ℚ) + 1) = 1 - 1 / ((a : ℚ) + 1) := by field_simp; ring
    change 1 - (a : ℚ) / ((a : ℚ) + 1) * u ≤ _
    change 1 - u ≤ _ at ih
    rw [rel]
    have pos : 0 ≤ 1 / ((a : ℚ) + 1) := by positivity
    nlinarith [mul_nonneg pos (sub_nonneg.mpr hu)]

theorem separatesPrefixAndTail (V : Finset ℕ)
    (prefixBound : 625 / 703 ≤ ∏ r ∈ V.filter (fun r => ¬ 100000 < r), (r : ℚ) / ((r : ℚ) + 1))
    (tail : ∑ r ∈ V.filter (fun r => 100000 < r), 1 / ((r : ℚ) + 1) < 1 / 6000) :
    8 / 9 < ∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1) := by
  let U := V.filter (fun r => 100000 < r)
  let W := V.filter (fun r => ¬ 100000 < r)
  have split : (∏ r ∈ U, (r : ℚ) / ((r : ℚ) + 1)) *
      (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) =
      ∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1) :=
    Finset.prod_filter_mul_prod_filter_not V (fun r => 100000 < r) _
  have tailLower : (1 : ℚ) - 1 / 6000 ≤ ∏ r ∈ U, (r : ℚ) / ((r : ℚ) + 1) := by
    change ∑ r ∈ U, 1 / ((r : ℚ) + 1) < 1 / 6000 at tail
    linarith [lossSum U]
  change (625 : ℚ) / 703 ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) at prefixBound
  rw [← split]
  calc
    _ < ((1 : ℚ) - 1 / 6000) * (625 / 703) := by norm_num
    _ ≤ _ := mul_le_mul tailLower prefixBound (by norm_num) (by linarith)

end FermatBalance

namespace FermatLeaf

private theorem notPrimeOfDivisor {n d : ℕ} (hd : d ∣ n) (h1 : d ≠ 1) (hn : d ≠ n) : ¬ n.Prime := by
  intro hp
  exact ((Nat.dvd_prime hp).mp hd).elim h1 hn

private theorem smallMersenneCheck (u : ℕ) (hu : u < 17)
    (hp : (2 ^ u - 1 : ℕ).Prime) (hbig : 7 < (2 ^ u - 1 : ℕ)) :
    (2 ^ u - 1 : ℕ) ∈ ({31, 127, 8191} : Finset ℕ) := by
  interval_cases u
  · norm_num at hbig
  · norm_num at hbig
  · norm_num at hbig
  · norm_num at hbig
  · exact (notPrimeOfDivisor (n := 15) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (notPrimeOfDivisor (n := 63) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (notPrimeOfDivisor (n := 255) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDivisor (n := 511) (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDivisor (n := 1023) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDivisor (n := 2047) (d := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDivisor (n := 4095) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (notPrimeOfDivisor (n := 16383) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDivisor (n := 32767) (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDivisor (n := 65535) (d := 3) (by decide) (by decide) (by decide) hp).elim

theorem edgeGrowth {r i : ℕ} (rPrime : r.Prime) (iPrime : i.Prime)
    (hr : 3 < r) (hi : 3 < i) (edge : r ∣ i + 1) :
    2 * ((r : ℚ) - 1) ≤ (i : ℚ) - 1 := by
  obtain ⟨t, ht⟩ := edge
  obtain ⟨a, ha⟩ := rPrime.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := iPrime.odd_of_ne_two (by omega)
  have ht2 : 2 ≤ t := by
    by_contra h
    have cases : t = 0 ∨ t = 1 := by omega
    rcases cases with rfl | rfl
    · simp at ht
    · simp at ht
      omega
  have hle : 2 * r ≤ i + 1 := by rw [ht, Nat.mul_comm 2 r]; exact Nat.mul_le_mul_left r ht2
  have hcast : (2 : ℚ) * (r : ℚ) ≤ (i : ℚ) + 1 := by exact_mod_cast hle
  linarith

theorem leafPartition (V : Finset ℕ)
    (prime : ∀ r ∈ V, r.Prime ∧ 7 < r)
    (closed : ∀ i ∈ V, ∀ r : ℕ, r.Prime → 3 < r → r ∣ i + 1 → r ∈ V)
    (ternaryBudget : ∑ r ∈ V, (r + 1).factorization 3 ≤ 2) :
    ∃ E M : Finset ℕ, E ⊆ V ∧ M ⊆ E ∧ M.card ≤ 5 ∧
      (∀ i ∈ V \ E, ∃ r ∈ V, r ∣ i + 1) ∧
      (∀ r ∈ E \ M, ∃ u : ℕ, 17 ≤ u ∧ r + 1 = 2 ^ u) := by
  classical
  let E := V.filter (fun i => ∀ r ∈ V, ¬ r ∣ i + 1)
  let E₃ := E.filter (fun r => 3 ∣ r + 1)
  let E₀ := E.filter (fun r => ¬ 3 ∣ r + 1 ∧ r ≤ 100000)
  let M := E₃ ∪ E₀
  have hE : E ⊆ V := Finset.filter_subset _ _
  have hE₃ : E₃ ⊆ E := Finset.filter_subset _ _
  have hE₀ : E₀ ⊆ E := Finset.filter_subset _ _
  have hM : M ⊆ E := Finset.union_subset hE₃ hE₀
  have purePower {r : ℕ} (hr : r ∈ E) (h3 : ¬ 3 ∣ r + 1) : ∃ u : ℕ, r + 1 = 2 ^ u := by
    refine ⟨(r + 1).primeFactorsList.length,
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega : r + 1 ≠ 0) ?_⟩
    intro q hq hdiv
    by_contra h2
    have hq3 : 3 < q := by
      have hq2 := hq.two_le
      have hnot3 : q ≠ 3 := fun h => h3 (h ▸ hdiv)
      omega
    exact (Finset.mem_filter.mp hr).2 q (closed r (hE hr) q hq hq3 hdiv) hdiv
  have card₃ : E₃.card ≤ 2 := calc
    _ = ∑ _r ∈ E₃, (1 : ℕ) := by simp
    _ ≤ ∑ r ∈ E₃, (r + 1).factorization 3 := by
      apply Finset.sum_le_sum
      intro r hr
      apply (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).1
      simpa using (Finset.mem_filter.mp hr).2
    _ ≤ ∑ r ∈ V, (r + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg (hE₃.trans hE) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := ternaryBudget
  have smallPure : E₀ ⊆ ({31, 127, 8191} : Finset ℕ) := by
    intro r hr
    obtain ⟨hleaf, hr3, hsmall⟩ := Finset.mem_filter.mp hr
    obtain ⟨u, hu⟩ := purePower hleaf hr3
    have hu17 : u < 17 := by
      by_contra h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 17 ≤ u by omega)
      norm_num at hpow
      omega
    have hEq : r = 2 ^ u - 1 := by omega
    have hrp := prime r (hE hleaf)
    rw [hEq] at hrp ⊢
    exact smallMersenneCheck u hu17 hrp.1 hrp.2
  have card₀ : E₀.card ≤ 3 := (Finset.card_le_card smallPure).trans (by decide)
  have cardM : M.card ≤ 5 := (Finset.card_union_le _ _).trans (by omega)
  refine ⟨E, M, hE, hM, cardM, ?_, ?_⟩
  · intro i hi
    refine Classical.byContradiction fun h => (Finset.mem_sdiff.mp hi).2 ?_
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, fun q hq hd => h ⟨q, hq, hd⟩⟩
  · intro r hr
    obtain ⟨hleaf, hnot⟩ := Finset.mem_sdiff.mp hr
    have hn₃ : ¬ 3 ∣ r + 1 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hleaf, h⟩))
    have hlarge : 100000 < r := by
      by_contra h
      exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hleaf, hn₃, by omega⟩))
    obtain ⟨u, hu⟩ := purePower hleaf hn₃
    refine ⟨u, ?_, hu⟩
    by_contra h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show u ≤ 16 by omega)
    norm_num at hpow
    omega

end FermatLeaf

namespace FermatPrefixLedger

theorem factorizationPrimeProduct {A : Finset ℕ} (pr : ∀ p ∈ A, p.Prime) (p : ℕ) :
    (∏ q ∈ A, q).factorization p = if p ∈ A then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => (pr q hq).ne_zero)]
  calc
    _ = ∑ q ∈ A, if q = p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(pr q hq).factorization]
      simp [Finsupp.single_apply]
    _ = _ := by simp

theorem truncatedSupply {V : Finset ℕ} (pr : ∀ p ∈ V, p.Prime ∧ 3 < p) (B : ℕ)
    (ledger : ∀ p, p.Prime → 3 < p → (∑ q ∈ V, (q + 1).factorization p) ≤ if p ∈ V then 1 else 0)
    (p : ℕ) (pp : p.Prime) (pl : 3 < p) :
    let A := V.filter (fun q => q ≤ B)
    (∑ q ∈ A, (q + 1).factorization p) ≤ if p ∈ A then 1 else 0 := by
  let A := V.filter (fun q => q ≤ B)
  change (∑ q ∈ A, (q + 1).factorization p) ≤ if p ∈ A then 1 else 0
  have sub : A ⊆ V := Finset.filter_subset _ _
  have leOld : (∑ q ∈ A, (q + 1).factorization p) ≤ (∑ q ∈ V, (q + 1).factorization p) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  by_cases hA : p ∈ A
  · simpa [hA, sub hA] using leOld.trans (ledger p pp pl)
  by_cases mem : p ∈ V
  · have pB : B < p := by
      by_contra! small
      exact hA (Finset.mem_filter.mpr ⟨mem, small⟩)
    have none : ∀ q ∈ A, (q + 1).factorization p = 0 := by
      intro q hq
      apply Nat.factorization_eq_zero_of_not_dvd
      intro dv
      have pq := Nat.le_of_dvd (Nat.succ_pos q) dv
      have qB := (Finset.mem_filter.mp hq).2
      have eq : p = q + 1 := by omega
      have op := pp.odd_of_ne_two (by omega)
      have oq := (pr q (sub hq)).1.odd_of_ne_two (by have := (pr q (sub hq)).2; omega)
      obtain ⟨i, hi⟩ := op
      obtain ⟨j, hj⟩ := oq
      omega
    rw [if_neg hA, Finset.sum_eq_zero none]
  · simpa [hA, mem] using leOld.trans (ledger p pp pl)

theorem wholeSupply {D a b : ℕ} {V : Finset ℕ} (D0 : D ≠ 0)
    (pr : ∀ p ∈ V, p.Prime ∧ 3 < p)
    (eq : D * (∏ q ∈ V, (q + 1)) = 2 ^ a * 3 ^ b * (∏ q ∈ V, q)) :
    (∀ p, p.Prime → 3 < p → (∑ q ∈ V, (q + 1).factorization p) ≤ if p ∈ V then 1 else 0) ∧ (∑ q ∈ V, (q + 1).factorization 3) ≤ b := by
  have nzShift : (∏ q ∈ V, (q + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have nzV : (∏ q ∈ V, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (pr q hq).1.ne_zero)
  have nzTwo : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have nzThree : (3 ^ b : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have exactSup (p : ℕ) : D.factorization p + (∑ q ∈ V, (q + 1).factorization p) =
      (if p = 2 then a else 0) + (if p = 3 then b else 0) + (if p ∈ V then 1 else 0) := by
    have h := congrArg (fun N : ℕ => N.factorization p) eq
    change (D * (∏ q ∈ V, (q + 1))).factorization p = _ at h
    rw [Nat.factorization_mul D0 nzShift, Nat.factorization_mul (mul_ne_zero nzTwo nzThree) nzV,
      Nat.factorization_mul nzTwo nzThree, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      factorizationPrimeProduct (fun q hq => (pr q hq).1)] at h
    simpa only [Finsupp.single_apply, eq_comm] using h
  constructor
  · intro p pp pl
    have h := exactSup p
    simp only [show p ≠ 2 by omega, show p ≠ 3 by omega, if_false, Nat.zero_add] at h
    omega
  · have h3 : 3 ∉ V := fun h => (Nat.lt_irrefl _) (pr 3 h).2
    have h := exactSup 3
    simp [h3] at h
    omega

end FermatPrefixLedger

private theorem oneOccurrence {p r : ℕ} (hp : p.Prime) (hd : p ∣ r + 1) :
    1 ≤ (r + 1).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp
  simpa using hd

private theorem forestFromSupply {V : Finset ℕ} (pr : ∀ r ∈ V, r.Prime ∧ 3 < r)
    (supply : ∀ p : ℕ, p.Prime → 3 < p →
      (∑ i ∈ V, (i + 1).factorization p) ≤ if p ∈ V then 1 else 0) :
    (∀ i ∈ V, ∀ r : ℕ, r.Prime → 3 < r → r ∣ i + 1 → r ∈ V) ∧
    (∀ r ∈ V, ∀ i ∈ V, ∀ j ∈ V, r ∣ i + 1 → r ∣ j + 1 → i = j) := by
  classical
  constructor
  · intro i hi r rp r3 hd
    by_contra h
    have bound := supply r rp r3
    simp only [if_neg h] at bound
    have one := oneOccurrence rp hd
    have intoSum : (i + 1).factorization r ≤ ∑ j ∈ V, (j + 1).factorization r :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((j + 1).factorization r)) hi
    omega
  · intro r hr i hi j hj hri hrj
    by_contra hne
    have upper := supply r (pr r hr).1 (pr r hr).2
    simp only [if_pos hr] at upper
    have hsub : ({i, j} : Finset ℕ) ⊆ V := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hj
    have intoSum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun x => (x + 1).factorization r) (fun x _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at intoSum
    have oi := oneOccurrence (pr r hr).1 hri
    have oj := oneOccurrence (pr r hr).1 hrj
    omega

private theorem rulesOutSmall {V : Finset ℕ}
    (ratioLower : (1000000 : ℚ) / 1125001 < ∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1)) :
    ∀ r ∈ V, 7 < r := by
  intro r hr
  by_contra h
  have hrQ : (r : ℚ) ≤ 7 := by exact_mod_cast (show r ≤ 7 by omega)
  have hsingle : (r : ℚ) / ((r : ℚ) + 1) ≤ 7 / 8 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    linarith
  have tail : (∏ x ∈ V.erase r, (x : ℚ) / ((x : ℚ) + 1)) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => by positivity) (fun x _ => (div_le_one (by positivity)).mpr (by linarith))
  have cap : (∏ x ∈ V, (x : ℚ) / ((x : ℚ) + 1)) ≤ 7 / 8 := calc
    _ = (∏ x ∈ V.erase r, (x : ℚ) / ((x : ℚ) + 1)) * ((r : ℚ) / ((r : ℚ) + 1)) :=
        (Finset.prod_erase_mul V (fun x : ℕ => (x : ℚ) / ((x : ℚ) + 1)) hr).symm
    _ ≤ 1 * (7 / 8) := mul_le_mul tail hsingle (by positivity) (by norm_num)
    _ = _ := by norm_num
  have gap : (7 : ℚ) / 8 < 1000000 / 1125001 := by norm_num
  linarith

def H1 : Prop :=
  ∀ W : Finset ℕ,
    (∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ)) →
    (∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0) →
    (∑ r ∈ W, (r + 1).factorization 3) ≤ 1 →
    (1000000 : ℚ) / 1125001 ≤ (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) →
    (625 : ℚ) / 703 ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)

def H2 : Prop :=
  ∀ W : Finset ℕ,
    (∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ)) →
    (∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0) →
    (∑ r ∈ W, (r + 1).factorization 3) = 2 →
    (1000000 : ℚ) / 1125001 ≤ (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) →
    (625 : ℚ) / 703 ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)

theorem excludesCompletion (hOne : H1) (hTwo : H2)
    {k s Q : ℕ} {V : Finset ℕ} (hk : 21 ≤ k) (hs : 1 < s)
    (hq : 2 ^ (k * s) + 1 = (2 ^ k + 1) * Q)
    (pr : ∀ r ∈ V, r.Prime ∧ 3 < r ∧ r ∉ ({547, 137, 23} : Finset ℕ))
    (balance : Q * (∏ r ∈ V, (r + 1)) =
      2 ^ (k * (s - 1) - 3) * 3 ^ 2 * (∏ r ∈ V, r)) : False := by
  classical
  have Q0 : Q ≠ 0 := by
    intro h
    have hz : 2 ^ (k * s) + 1 = 0 := hq.trans (by simp [h])
    exact Nat.succ_ne_zero _ hz
  have prV : ∀ r ∈ V, r.Prime ∧ 3 < r := fun r hr => ⟨(pr r hr).1, (pr r hr).2.1⟩
  obtain ⟨supply, budget⟩ := FermatPrefixLedger.wholeSupply Q0 prV balance
  obtain ⟨closed, parentUnique⟩ := forestFromSupply prV supply
  obtain ⟨lower, upper⟩ := FermatBalance.ratioBounds hk hs hq balance
  have prBig : ∀ r ∈ V, r.Prime ∧ 7 < r := fun r hr => ⟨(pr r hr).1, rulesOutSmall lower r hr⟩
  obtain ⟨E, M, hE, hM, cardM, child, powers⟩ := FermatLeaf.leafPartition V prBig closed budget
  have growth : ∀ r ∈ V, ∀ i ∈ V, r ∣ i + 1 → 2 * ((r : ℚ) - 1) ≤ (i : ℚ) - 1 :=
    fun r hr i hi hd => FermatLeaf.edgeGrowth (prV r hr).1 (prV i hi).1 (prV r hr).2 (prV i hi).2 hd
  have tailBound := FermatTail.tailBudget hE hM cardM child parentUnique growth powers
  let W := V.filter (fun r => r ≤ 100000)
  let U := V.filter (fun r => 100000 < r)
  have subW : W ⊆ V := Finset.filter_subset _ _
  have hW : ∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ) := by
    intro r hr
    exact ⟨(pr r (subW hr)).1, (prBig r (subW hr)).2,
      (Finset.mem_filter.mp hr).2, (pr r (subW hr)).2.2⟩
  have subLedger : ∀ p : ℕ, p.Prime → 3 < p →
      (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0 :=
    fun p hp h3 => FermatPrefixLedger.truncatedSupply prV 100000 supply p hp h3
  have subBudget : (∑ r ∈ W, (r + 1).factorization 3) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg subW (fun _ _ _ => Nat.zero_le _)).trans budget
  have split : (∏ r ∈ U, (r : ℚ) / ((r : ℚ) + 1)) *
      (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) =
      ∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1) := by
    simpa only [U, W, not_lt] using
      Finset.prod_filter_mul_prod_filter_not V (fun r => 100000 < r)
        (fun r : ℕ => (r : ℚ) / ((r : ℚ) + 1))
  have fullLe : (∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1)) ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) := by
    rw [← split]
    refine mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => by positivity)) ?_
    exact Finset.prod_le_one (fun _ _ => by positivity) (fun r _ => (div_le_one (by positivity)).mpr (by linarith))
  have subLower := lower.le.trans fullLe
  have primeGap : (625 : ℚ) / 703 ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) := by
    by_cases h : (∑ r ∈ W, (r + 1).factorization 3) ≤ 1
    · exact hOne W hW subLedger h subLower
    · exact hTwo W hW subLedger (by omega) subLower
  have contra := FermatBalance.separatesPrefixAndTail V (by simpa only [W, not_lt] using primeGap) tailBound
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1.H3 := by
  intro hOne hTwo
  refine ⟨0, ?_⟩
  intro k s Q hK hs _ _ hq _ _ _ _ V hV balance
  have hk : 21 ≤ k := by
    rw [hK]
    decide
  exact (excludesCompletion hOne hTwo hk hs hq hV balance).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1

end

section

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1
open scoped BigOperators

namespace FermatBudgetOne

private def supplyCount (A : Finset ℕ) (p : ℕ) : ℕ := ∑ q ∈ A, (q + 1).factorization p


private def cost (r : ℕ) : ℚ := 1 / ((r : ℚ) + 1)

private def generic (r : ℕ) : ℚ := (9 / 4) / ((r : ℚ) + 1)

private def cap31 : ℚ := 1 / 32 + 1 / 62 + (9 / 4) / 244
private def cap61 : ℚ := 1 / 62 + (9 / 4) / 244
private def cap47 : ℚ := 1 / 48 + (9 / 4) / 188
private def cap43 : ℚ := 1 / 44 + (9 / 4) / 688
private def cap11With43 : ℚ := 1 / 12 + cap43
private def cap11Without43 : ℚ := 1 / 12 + (9 / 4) / 242

private theorem growth {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (r7 : 7 < r) (q7 : 7 < q)
    (edge : r ∣ q + 1) : 2 * r ≤ q + 1 := by
  obtain ⟨t, ht⟩ := edge
  obtain ⟨u, hu⟩ := rp.odd_of_ne_two (by omega)
  obtain ⟨v, hv⟩ := qp.odd_of_ne_two (by omega)
  have t2 : 2 ≤ t := by
    by_contra h
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp at ht
    · simp at ht
      omega
  calc
    2 * r = r * 2 := Nat.mul_comm _ _
    _ ≤ r * t := Nat.mul_le_mul_left _ t2
    _ = q + 1 := ht.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem genericEdge {r q : ℕ} (r9 : 9 ≤ r) (grow : 2 * r ≤ q + 1) :
    cost r + generic q ≤ generic r := by
  have h9 : (9 : ℚ) ≤ (r : ℚ) := by exact_mod_cast r9
  have rq : (2 : ℚ) * (r : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast grow
  have hp : (0 : ℚ) < 2 * (r : ℚ) := by linarith
  have hq : generic q ≤ (9 / 4 : ℚ) / (2 * (r : ℚ)) := by
    unfold generic
    exact div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 9 / 4) hp rq
  have hcmp : (9 / 4 : ℚ) / (2 * (r : ℚ)) ≤ (5 / 4) / ((r : ℚ) + 1) := by
    apply (div_le_div_iff₀ hp (by positivity)).2
    linarith
  have hsum : (1 : ℚ) / ((r : ℚ) + 1) + (5 / 4) / ((r : ℚ) + 1) =
      (9 / 4) / ((r : ℚ) + 1) := by ring
  calc
    cost r + generic q ≤ cost r + (5 / 4 : ℚ) / ((r : ℚ) + 1) := add_le_add (le_refl _) (hq.trans hcmp)
    _ = generic r := hsum

private theorem genericAntitone {r q : ℕ} (h : r ≤ q) : generic q ≤ generic r := by
  unfold generic
  apply div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 9 / 4) (by positivity)
  exact_mod_cast Nat.succ_le_succ h

private theorem oddMultiple {q r : ℕ} (qp : q.Prime) (q7 : 7 < q) (hr : Odd r)
    (dvd : r ∣ q + 1) : ∃ t : ℕ, 1 ≤ t ∧ q + 1 = (2 * r) * t := by
  have qodd := qp.odd_of_ne_two (by omega)
  have two : 2 ∣ q + 1 := by obtain ⟨u, hu⟩ := qodd; omega
  have cop := Nat.coprime_two_left.mpr hr
  obtain ⟨t, ht⟩ := cop.mul_dvd_of_dvd_of_dvd two dvd
  refine ⟨t, ?_, ht⟩
  by_contra! ht1
  have z : t = 0 := by omega
  simp [z] at ht

private theorem parent31 {q : ℕ} (qp : q.Prime) (q7 : 7 < q) (dvd : 31 ∣ q + 1) :
    q = 61 ∨ 123 ≤ q := by
  obtain ⟨t, ht, eq⟩ := oddMultiple qp q7 (by decide) dvd
  change q + 1 = 62 * t at eq
  omega

private theorem parent61 {q : ℕ} (qp : q.Prime) (q7 : 7 < q) (dvd : 61 ∣ q + 1) :
    243 ≤ q := by
  obtain ⟨t, ht, eq⟩ := oddMultiple qp q7 (by decide) dvd
  change q + 1 = 122 * t at eq
  by_contra! h
  have e : q = 121 := by omega
  exact (by decide : ¬ Nat.Prime 121) (e ▸ qp)

private theorem parent47 {q : ℕ} (qp : q.Prime) (q7 : 7 < q) (dvd : 47 ∣ q + 1) :
    187 ≤ q := by
  obtain ⟨t, ht, eq⟩ := oddMultiple qp q7 (by decide) dvd
  change q + 1 = 94 * t at eq
  by_contra! h
  have e : q = 93 := by omega
  exact (by decide : ¬ Nat.Prime 93) (e ▸ qp)

private theorem firstParent11 {q : ℕ} (qp : q.Prime) (q7 : 7 < q) (dvd : 11 ∣ q + 1) :
    q = 43 ∨ 87 ≤ q := by
  obtain ⟨t, ht, eq⟩ := oddMultiple qp q7 (by decide) dvd
  change q + 1 = 22 * t at eq
  rcases (show q = 21 ∨ q = 43 ∨ q = 65 ∨ 87 ≤ q by omega) with rfl | rfl | rfl | big
  · exact ((by decide : ¬ Nat.Prime 21) qp).elim
  · exact Or.inl rfl
  · exact ((by decide : ¬ Nat.Prime 65) qp).elim
  · exact Or.inr big

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem spentParent11 {q : ℕ} (qp : q.Prime) (q7 : 7 < q) (dvd : 11 ∣ q + 1)
    (no43 : q ≠ 43) (no3 : ¬ 3 ∣ q + 1) (no5 : ¬ 5 ∣ q + 1) : 241 ≤ q := by
  obtain ⟨t, ht, eq⟩ := oddMultiple qp q7 (by decide) dvd
  change q + 1 = 22 * t at eq
  by_contra! h
  rcases (show q = 21 ∨ q = 43 ∨ q = 65 ∨ q = 87 ∨ q = 109 ∨ q = 131 ∨ q = 153 ∨ q = 175 ∨
      q = 197 ∨ q = 219 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬ Nat.Prime 21) qp
  · exact no43 rfl
  · exact (by decide : ¬ Nat.Prime 65) qp
  · exact (by decide : ¬ Nat.Prime 87) qp
  · exact no5 (by decide)
  · exact no3 (by decide)
  · exact (by decide : ¬ Nat.Prime 153) qp
  · exact (by decide : ¬ Nat.Prime 175) qp
  · exact no3 (by decide)
  · exact (by decide : ¬ Nat.Prime 219) qp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem spentParent43 {q : ℕ} (qp : q.Prime) (q7 : 7 < q) (dvd : 43 ∣ q + 1)
    (no3 : ¬ 3 ∣ q + 1) (no7 : ¬ 7 ∣ q + 1) : 687 ≤ q := by
  obtain ⟨t, ht, eq⟩ := oddMultiple qp q7 (by decide) dvd
  change q + 1 = 86 * t at eq
  by_contra! h
  rcases (show q = 85 ∨ q = 171 ∨ q = 257 ∨ q = 343 ∨ q = 429 ∨ q = 515 ∨ q = 601 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬ Nat.Prime 85) qp
  · exact (by decide : ¬ Nat.Prime 171) qp
  · exact no3 (by decide)
  · exact (by decide : ¬ Nat.Prime 343) qp
  · exact (by decide : ¬ Nat.Prime 429) qp
  · exact (by decide : ¬ Nat.Prime 515) qp
  · exact no7 (by decide)

private theorem factorPositive {p r : ℕ} (hp : p.Prime) (hd : p ∣ r + 1) :
    1 ≤ (r + 1).factorization p := hp.factorization_pos_of_dvd (Nat.succ_ne_zero r) hd

private theorem singleBudget {A : Finset ℕ} {r : ℕ} (hr : r ∈ A) (p : ℕ) :
    (r + 1).factorization p ≤ ∑ i ∈ A, (i + 1).factorization p := by
  simpa using (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i : ℕ => (i + 1).factorization p)
    (Finset.singleton_subset_iff.mpr hr) (fun _ _ _ => Nat.zero_le _))

private theorem positivePair {A : Finset ℕ} {i j p : ℕ} (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j)
    (pp : p.Prime) (di : p ∣ i + 1) (dj : p ∣ j + 1) :
    2 ≤ ∑ r ∈ A, (r + 1).factorization p := by
  have sub : ({i, j} : Finset ℕ) ⊆ A := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have sum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => (r + 1).factorization p)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at sum
  have si := factorPositive pp di
  have sj := factorPositive pp dj
  omega

private theorem closedOfBudget {A : Finset ℕ}
    (ledger : ∀ p, p.Prime → 3 < p → supplyCount A p ≤ if p ∈ A then 1 else 0) :
    ∀ i ∈ A, ∀ p : ℕ, p.Prime → 3 < p → p ∣ i + 1 → p ∈ A := by
  intro i hi p hp big hd
  by_contra h
  have h0 : (∑ r ∈ A, (r + 1).factorization p) ≤ 0 :=
    by simpa only [h, if_false, supplyCount] using ledger p hp big
  have := singleBudget hi p
  have := factorPositive hp hd
  omega

private theorem uniqueOfBudget {A : Finset ℕ} (pr : ∀ r ∈ A, r.Prime ∧ 7 < r)
    (ledger : ∀ p, p.Prime → 3 < p → supplyCount A p ≤ if p ∈ A then 1 else 0) :
    ∀ p ∈ A, ∀ i ∈ A, ∀ j ∈ A, p ∣ i + 1 → p ∣ j + 1 → i = j := by
  intro p hp i hi j hj di dj
  by_contra h
  have g := positivePair hi hj h (pr p hp).1 di dj
  have l := ledger p (pr p hp).1 (by have := (pr p hp).2; omega)
  simp [hp, supplyCount] at l
  omega

private theorem paidUnique {A : Finset ℕ} (ternary : ∑ r ∈ A, (r + 1).factorization 3 ≤ 1)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (di : 3 ∣ i + 1) (dj : 3 ∣ j + 1) : i = j := by
  by_contra h
  have := positivePair hi hj h Nat.prime_three di dj
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem smallPureCheck {u : ℕ} (u16 : u ≤ 16)
    (outside : (2 ^ u - 1 : ℕ) ∉ ({31, 127, 8191} : Finset ℕ))
    (large : 7 < (2 ^ u - 1 : ℕ)) : ¬ (2 ^ u - 1 : ℕ).Prime := by
  interval_cases u
  all_goals first
    | exact (outside (by decide)).elim
    | exact ((by decide : ¬ 7 < _) large).elim
    | exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ _) (by decide) (by decide)
    | exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ _) (by decide) (by decide)
    | exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ _) (by decide) (by decide)

private theorem smallPure {r : ℕ} (rp : r.Prime) (r7 : 7 < r) (small : r ≤ 100000)
    (h3 : ¬ 3 ∣ r + 1) (nodvd : ∀ q : ℕ, q.Prime → 3 < q → ¬ q ∣ r + 1) :
    r ∈ ({31, 127, 8191} : Finset ℕ) := by
  have hu : r + 1 = 2 ^ (r + 1).primeFactorsList.length := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero r) ?_
    intro q hq hdiv
    by_contra h2
    have q3 : q ≠ 3 := fun e => h3 (e ▸ hdiv)
    have := hq.two_le
    exact nodvd q hq (by omega) hdiv
  let u := (r + 1).primeFactorsList.length
  have h17 : u < 17 := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    norm_num at hp
    change r + 1 = 2 ^ u at hu
    omega
  have hr : r = 2 ^ u - 1 := by change r + 1 = 2 ^ u at hu; omega
  by_contra hoff
  exact smallPureCheck (by omega : u ≤ 16) (hr ▸ hoff) (hr ▸ r7) (hr ▸ rp)

private theorem paidShape {r : ℕ} (v3 : (r + 1).factorization 3 = 1)
    (nodvd : ∀ q : ℕ, q.Prime → 3 < q → ¬ q ∣ r + 1) :
    r + 1 = 2 ^ (r + 1).factorization 2 * 3 := by
  have nz : r + 1 ≠ 0 := Nat.succ_ne_zero r
  have powNz : (2 ^ (r + 1).factorization 2 : ℕ) ≠ 0 := by positivity
  apply Nat.eq_of_factorization_eq nz (mul_ne_zero powNz (by decide))
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul powNz (by decide : 3 ≠ 0), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization]
    by_cases p2 : p = 2
    · subst p
      simp
    by_cases p3 : p = 3
    · subst p
      simp [v3]
    have pbig : 3 < p := by have := hp.two_le; omega
    simp [Nat.factorization_eq_zero_of_not_dvd (nodvd p hp pbig), Ne.symm p2, Ne.symm p3]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem paidSmallCases {r u : ℕ} (r7 : 7 < r) (no23 : r ≠ 23) (shape : r + 1 = 2 ^ u * 3) :
    r = 11 ∨ r = 47 ∨ 95 ≤ r := by
  by_cases big : 5 ≤ u
  · have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) big
    norm_num at h
    omega
  · have u4 : u ≤ 4 := by omega
    interval_cases u <;> norm_num at shape <;> omega

private def potNo11 (r : ℕ) : ℚ :=
  if r = 31 then cap31 else if r = 61 then cap61 else if r = 47 then cap47 else generic r

private def potNo43 (r : ℕ) : ℚ := if r = 11 then cap11Without43 else generic r

private def potWith43 (r : ℕ) : ℚ :=
  if r = 11 then cap11With43 else if r = 43 then cap43 else generic r

private theorem no11LE (r : ℕ) : potNo11 r ≤ generic r := by
  by_cases h31 : r = 31
  · subst r; norm_num [potNo11, cap31, cap61, cap47, generic]
  by_cases h61 : r = 61
  · subst r; norm_num [potNo11, cap31, cap61, cap47, generic]
  by_cases h47 : r = 47
  · subst r; norm_num [potNo11, cap31, cap61, cap47, generic]
  simp [potNo11, h31, h61, h47]

private theorem no43LE (r : ℕ) : potNo43 r ≤ generic r := by
  by_cases h : r = 11
  · subst r; norm_num [potNo43, cap11Without43, generic]
  simp [potNo43, h]

private theorem with43LE (r : ℕ) : potWith43 r ≤ generic r := by
  by_cases h11 : r = 11
  · subst r; norm_num [potWith43, cap11With43, cap43, generic]
  by_cases h43 : r = 43
  · subst r; norm_num [potWith43, cap11With43, cap43, generic]
  simp [potWith43, h11, h43]

private theorem costLEGeneric (r : ℕ) : cost r ≤ generic r :=
  div_le_div_of_nonneg_right (by norm_num : (1 : ℚ) ≤ 9 / 4) (by positivity)

private theorem costNonneg (r : ℕ) : 0 ≤ cost r := by unfold cost; positivity

private theorem primeAtLeastNine {r : ℕ} (rp : r.Prime) (r7 : 7 < r) : 9 ≤ r := by
  by_contra! h
  have h8 : r = 8 := by omega
  exact (by decide : ¬ Nat.Prime 8) (h8 ▸ rp)

private theorem costLENo11 (r : ℕ) : cost r ≤ potNo11 r := by
  by_cases h31 : r = 31
  · subst r; norm_num [potNo11, cap31, cost]
  by_cases h61 : r = 61
  · subst r; norm_num [potNo11, cap61, cost]
  by_cases h47 : r = 47
  · subst r; norm_num [potNo11, cap47, cost]
  simpa [potNo11, h31, h61, h47] using costLEGeneric r

private theorem costLENo43 (r : ℕ) : cost r ≤ potNo43 r := by
  by_cases h : r = 11
  · subst r; norm_num [potNo43, cap11Without43, cost]
  simpa [potNo43, h] using costLEGeneric r

private theorem costLEWith43 (r : ℕ) : cost r ≤ potWith43 r := by
  by_cases h11 : r = 11
  · subst r; norm_num [potWith43, cap11With43, cap43, cost]
  by_cases h43 : r = 43
  · subst r; norm_num [potWith43, cap43, cost]
  simpa [potWith43, h11, h43] using costLEGeneric r

private theorem edgeNo11 {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (r7 : 7 < r) (q7 : 7 < q)
    (edge : r ∣ q + 1) : cost r + potNo11 q ≤ potNo11 r := by
  have h9 : 9 ≤ r := primeAtLeastNine rp r7
  by_cases h31 : r = 31
  · subst r
    rcases parent31 qp q7 edge with rfl | q123
    · norm_num [potNo11, cap31, cap61, cost]
    have h := (no11LE q).trans (genericAntitone q123)
    change cost 31 + potNo11 q ≤ cap31
    exact (add_le_add (le_refl _) h).trans (by norm_num [cost, generic, cap31])
  by_cases h61 : r = 61
  · subst r
    have h := (no11LE q).trans (genericAntitone (parent61 qp q7 edge))
    change cost 61 + potNo11 q ≤ cap61
    exact (add_le_add (le_refl _) h).trans (by norm_num [cost, generic, cap61])
  by_cases h47 : r = 47
  · subst r
    have h := (no11LE q).trans (genericAntitone (parent47 qp q7 edge))
    change cost 47 + potNo11 q ≤ cap47
    exact (add_le_add (le_refl _) h).trans (by norm_num [cost, generic, cap47])
  have eq : potNo11 r = generic r := by simp [potNo11, h31, h61, h47]
  rw [eq]
  exact (add_le_add (le_refl _) (no11LE q)).trans (genericEdge h9 (growth rp qp r7 q7 edge))

private theorem edgeNo43 {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (r7 : 7 < r) (q7 : 7 < q)
    (edge : r ∣ q + 1) (no43 : q ≠ 43) (no3 : q ≠ 11 → ¬ 3 ∣ q + 1) (no5 : ¬ 5 ∣ q + 1) :
    cost r + potNo43 q ≤ potNo43 r := by
  have grow := growth rp qp r7 q7 edge
  by_cases h : r = 11
  · subst r
    have q11 : q ≠ 11 := by omega
    have upper := (no43LE q).trans (genericAntitone (spentParent11 qp q7 edge no43 (no3 q11) no5))
    change cost 11 + potNo43 q ≤ cap11Without43
    exact (add_le_add (le_refl _) upper).trans (by norm_num [cost, generic, cap11Without43])
  have eq : potNo43 r = generic r := by simp [potNo43, h]
  rw [eq]
  exact (add_le_add (le_refl _) (no43LE q)).trans (genericEdge (primeAtLeastNine rp r7) grow)

private theorem edgeWith43 {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (r7 : 7 < r) (q7 : 7 < q)
    (edge : r ∣ q + 1) (no3 : q ≠ 11 → ¬ 3 ∣ q + 1) (no7 : ¬ 7 ∣ q + 1) :
    cost r + potWith43 q ≤ potWith43 r := by
  have grow := growth rp qp r7 q7 edge
  by_cases h11 : r = 11
  · subst r
    rcases firstParent11 qp q7 edge with rfl | q87
    · norm_num [potWith43, cap11With43, cap43, cost]
    have upper := (with43LE q).trans (genericAntitone q87)
    change cost 11 + potWith43 q ≤ cap11With43
    exact (add_le_add (le_refl _) upper).trans (by norm_num [cost, generic, cap11With43, cap43])
  by_cases h43 : r = 43
  · subst r
    have q11 : q ≠ 11 := by omega
    have upper := (with43LE q).trans (genericAntitone (spentParent43 qp q7 edge (no3 q11) no7))
    change cost 43 + potWith43 q ≤ cap43
    exact (add_le_add (le_refl _) upper).trans (by norm_num [cost, generic, cap43])
  have eq : potWith43 r = generic r := by simp [potWith43, h11, h43]
  rw [eq]
  exact (add_le_add (le_refl _) (with43LE q)).trans (genericEdge (primeAtLeastNine rp r7) grow)

private theorem inverseLoss {A : Finset ℕ} (positive : ∀ r ∈ A, 0 < r)
    (smallSum : ∑ r ∈ A, cost r ≤ 78 / 703) :
    (∏ r ∈ A, (((r : ℚ) + 1) / r)) ≤ 703 / 625 := by
  let P := ∏ r ∈ A, (((r : ℚ) + 1) / r)
  have Ppos : 0 < P := Finset.prod_pos fun r hr =>
    div_pos (by positivity) (by exact_mod_cast positive r hr)
  have identity : 1 / P = ∏ r ∈ A, (r : ℚ) / ((r : ℚ) + 1) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ => inv_div _ _
  have loss := FermatBalance.lossSum A
  change 1 - (∏ r ∈ A, (r : ℚ) / ((r : ℚ) + 1)) ≤ ∑ r ∈ A, cost r at loss
  rw [← identity] at loss
  have lower : (625 / 703 : ℚ) ≤ 1 / P := by linarith only [loss, smallSum]
  have cross := (div_le_div_iff₀ (show (0 : ℚ) < 703 by norm_num) Ppos).1 lower
  change P ≤ (703 / 625 : ℚ)
  linarith only [cross]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem budgetOnePrefix (A : Finset ℕ)
    (pr : ∀ r ∈ A, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({23, 137, 547} : Finset ℕ))
    (ledger : ∀ p, p.Prime → 3 < p → supplyCount A p ≤ if p ∈ A then 1 else 0)
    (ternary : ∑ r ∈ A, (r + 1).factorization 3 ≤ 1)
    (upper : (∏ r ∈ A, (((r : ℚ) + 1) / r)) ≤ 1125001 / 1000000) :
    (∏ r ∈ A, (((r : ℚ) + 1) / r)) ≤ 703 / 625 := by
  classical
  let E := A.filter (fun i => ∀ r ∈ A, ¬ r ∣ i + 1)
  let paid := E.filter (fun r => 3 ∣ r + 1)
  let pure := E.filter (fun r => ¬ 3 ∣ r + 1)
  have sub : E ⊆ A := Finset.filter_subset _ _
  have paidSub : paid ⊆ A := (Finset.filter_subset _ _).trans sub
  have pureSub : pure ⊆ A := (Finset.filter_subset _ _).trans sub
  have positive (r : ℕ) (hr : r ∈ A) : 0 < r := (pr r hr).1.pos
  have divClosed := closedOfBudget ledger
  have next : ∀ i ∈ A \ E, ∃ r ∈ A, r ∣ i + 1 := by
    intro i hi
    by_contra h
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,
      fun r hr hd => h ⟨r, hr, hd⟩⟩)
  have parentUnique := uniqueOfBudget (fun r hr => ⟨(pr r hr).1, (pr r hr).2.1⟩) ledger
  have noLeafOdd {r : ℕ} (hr : r ∈ E) : ∀ p : ℕ, p.Prime → 3 < p → ¬ p ∣ r + 1 := by
    intro p pp pl hd
    exact (Finset.mem_filter.mp hr).2 p (divClosed r (sub hr) p pp pl hd) hd
  have pureTypes : pure ⊆ ({31, 127, 8191} : Finset ℕ) := by
    intro r hr
    obtain ⟨he, h3⟩ := Finset.mem_filter.mp hr
    exact smallPure (pr r (pureSub hr)).1 (pr r (pureSub hr)).2.1 (pr r (pureSub hr)).2.2.1 h3 (noLeafOdd he)
  have paidTypes (r : ℕ) (hr : r ∈ paid) : r = 11 ∨ r = 47 ∨ 95 ≤ r := by
    obtain ⟨he, hd⟩ := Finset.mem_filter.mp hr
    have hv : (r + 1).factorization 3 = 1 :=
      Nat.le_antisymm ((singleBudget (paidSub hr) 3).trans ternary) (factorPositive Nat.prime_three hd)
    have e23 : r ≠ 23 := by
      intro h
      subst r
      exact (pr 23 (paidSub hr)).2.2.2 (by decide)
    exact paidSmallCases (pr r (paidSub hr)).2.1 e23 (paidShape hv (noLeafOdd he))
  have paidCard : paid.card ≤ 1 := calc
    _ = ∑ _r ∈ paid, (1 : ℕ) := by simp
    _ ≤ ∑ r ∈ paid, (r + 1).factorization 3 :=
      Finset.sum_le_sum fun r hr => factorPositive Nat.prime_three (Finset.mem_filter.mp hr).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg paidSub (fun _ _ _ => Nat.zero_le _)
    _ ≤ 1 := ternary
  have split (f : ℕ → ℚ) : (∑ r ∈ paid, f r) + (∑ r ∈ pure, f r) = ∑ r ∈ E, f r :=
    Finset.sum_filter_add_sum_filter_not E (fun r => 3 ∣ r + 1) f
  have subsetPrice {K : Finset ℕ} (hK : K ⊆ A) : (∏ r ∈ K, (((r : ℚ) + 1) / r)) ≤ 1125001 / 1000000 :=
    (Finset.prod_le_prod_of_subset_of_one_le hK (fun r hr => by positivity) (fun r hr _ =>
      (le_div_iff₀ (by exact_mod_cast positive r hr)).2 (by linarith))).trans upper
  have forbidLow {p q : ℕ} (pp : p.Prime) (p3 : 3 < p) (p7 : p ≤ 7) (hq : q ∈ A) : ¬ p ∣ q + 1 := by
    intro dv
    have tooHigh := (pr p (divClosed q hq p pp p3 dv)).2.1
    omega
  apply inverseLoss positive
  by_cases h11 : 11 ∈ A
  · have no31 : 31 ∉ A := by
      intro h31
      have price := subsetPrice (Finset.insert_subset h11 (Finset.singleton_subset_iff.mpr h31))
      norm_num [Finset.prod_insert] at price
    have paidSmall : paid ⊆ ({11} : Finset ℕ) := by
      intro r hr
      have same := paidUnique ternary (paidSub hr) h11 (Finset.mem_filter.mp hr).2 (by decide)
      simpa using same
    have no3 {q : ℕ} (hq : q ∈ A) (hne : q ≠ 11) : ¬ 3 ∣ q + 1 :=
      fun d => hne (paidUnique ternary hq h11 d (by decide))
    by_cases h43 : 43 ∈ A
    · have no127 : 127 ∉ A := by
        intro h127
        have price := subsetPrice (Finset.insert_subset h11 (Finset.insert_subset h43 (Finset.singleton_subset_iff.mpr h127)))
        norm_num [Finset.prod_insert] at price
      have pureSmall : pure ⊆ ({8191} : Finset ℕ) := by
        intro r hr
        have cls := pureTypes hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at cls ⊢
        rcases cls with rfl | rfl | rfl
        · exact (no31 (pureSub hr)).elim
        · exact (no127 (pureSub hr)).elim
        · rfl
      have c := FermatTail.chargeToLeaves sub cost potWith43 (fun r _ => costLEWith43 r) next parentUnique
        (fun r hr q hq hd => edgeWith43 (pr r hr).1 (pr q hq).1 (pr r hr).2.1 (pr q hq).2.1 hd
          (no3 hq) (forbidLow (by decide : Nat.Prime 7) (by decide) (by decide) hq))
      have a := Finset.sum_le_sum_of_subset_of_nonneg (f := potWith43) paidSmall
        (fun r _ _ => (costNonneg r).trans (costLEWith43 r))
      have b := Finset.sum_le_sum_of_subset_of_nonneg (f := potWith43) pureSmall
        (fun r _ _ => (costNonneg r).trans (costLEWith43 r))
      rw [← split potWith43] at c
      refine c.trans ((add_le_add a b).trans ?_)
      norm_num [potWith43, cap11With43, cap43, generic]
    · have pureSmall : pure ⊆ ({127, 8191} : Finset ℕ) := by
        intro r hr
        have cls := pureTypes hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at cls ⊢
        rcases cls with rfl | rfl | rfl
        · exact (no31 (pureSub hr)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have c := FermatTail.chargeToLeaves sub cost potNo43 (fun r _ => costLENo43 r) next parentUnique
        (fun r hr q hq hd => edgeNo43 (pr r hr).1 (pr q hq).1 (pr r hr).2.1 (pr q hq).2.1 hd
          (fun h => h43 (h ▸ hq)) (no3 hq) (forbidLow (by decide : Nat.Prime 5) (by decide) (by decide) hq))
      have a := Finset.sum_le_sum_of_subset_of_nonneg (f := potNo43) paidSmall
        (fun r _ _ => (costNonneg r).trans (costLENo43 r))
      have b := Finset.sum_le_sum_of_subset_of_nonneg (f := potNo43) pureSmall
        (fun r _ _ => (costNonneg r).trans (costLENo43 r))
      rw [← split potNo43] at c
      refine c.trans ((add_le_add a b).trans ?_)
      norm_num [potNo43, cap11Without43, generic, Finset.sum_insert]
  · have a : (∑ r ∈ paid, potNo11 r) ≤ cap47 := calc
      _ ≤ ∑ _r ∈ paid, cap47 := Finset.sum_le_sum fun r hr => by
        rcases paidTypes r hr with rfl | rfl | big
        · exact (h11 (paidSub hr)).elim
        · simp [potNo11]
        exact (no11LE r).trans ((genericAntitone big).trans (by norm_num [generic, cap47]))
      _ ≤ cap47 := by
        have hcard : (paid.card : ℚ) ≤ 1 := by exact_mod_cast paidCard
        simpa using mul_le_mul_of_nonneg_right hcard (show 0 ≤ cap47 by norm_num [cap47])
    have b := Finset.sum_le_sum_of_subset_of_nonneg (f := potNo11) pureTypes
      (fun r _ _ => (costNonneg r).trans (costLENo11 r))
    have c := FermatTail.chargeToLeaves sub cost potNo11 (fun r _ => costLENo11 r) next parentUnique
      (fun r hr q hq hd => edgeNo11 (pr r hr).1 (pr q hq).1 (pr r hr).2.1 (pr q hq).2.1 hd)
    rw [← split potNo11] at c
    refine c.trans ((add_le_add a b).trans ?_)
    norm_num [potNo11, cap31, cap47, generic, Finset.sum_insert]

end FermatBudgetOne


private theorem budgetOneExact : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1.H1 := by
  intro W pr ledger ternary upper
  have pr' (r : ℕ) (hr : r ∈ W) :
      r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({23, 137, 547} : Finset ℕ) := by
    have hp := pr r hr
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_assoc, or_left_comm] using hp.2.2.2
  let P := ∏ r ∈ W, (((r : ℚ) + 1) / r)
  have pos : 0 < P := Finset.prod_pos fun r hr =>
    div_pos (by positivity) (by exact_mod_cast (pr r hr).1.pos)
  have inv : 1 / P = ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ => inv_div _ _
  rw [← inv] at upper ⊢
  have comparison := (div_le_div_iff₀ (show (0 : ℚ) < 1125001 by norm_num) pos).1 upper
  have abound : P ≤ 1125001 / 1000000 := by linarith only [comparison]
  have stronger : P ≤ 703 / 625 := FermatBudgetOne.budgetOnePrefix W pr' ledger ternary abound
  apply (div_le_div_iff₀ (show (0 : ℚ) < 703 by norm_num) pos).2
  linarith only [stronger]

end

-- A finite certificate for the budget-two prime-prefix estimate.

section

open scoped BigOperators

namespace FermatPrefixLedger

def supply (A : Finset ℕ) (p : ℕ) : ℕ := ∑ q ∈ A, (q + 1).factorization p

def roots (A : Finset ℕ) : Finset ℕ := A.filter (fun p => supply A p = 0)

theorem factorizationPrimeProduct {A : Finset ℕ} (pr : ∀ p ∈ A, p.Prime) (p : ℕ) :
    (∏ q ∈ A, q).factorization p = if p ∈ A then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => (pr q hq).ne_zero)]
  calc
    _ = ∑ q ∈ A, if q = p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(pr q hq).factorization]
      simp [Finsupp.single_apply]
    _ = _ := by simp

theorem prefixBalance {A : Finset ℕ} (pr : ∀ p ∈ A, p.Prime ∧ 3 < p)
    (ledger : ∀ p, p.Prime → 3 < p → supply A p ≤ if p ∈ A then 1 else 0) :
    (∏ p ∈ roots A, p) * (∏ q ∈ A, (q + 1)) =
      2 ^ supply A 2 * 3 ^ supply A 3 * (∏ q ∈ A, q) := by
  have prRoots : ∀ p ∈ roots A, p.Prime := fun p hp =>
    (pr p (Finset.mem_filter.mp hp).1).1
  have nzA : (∏ q ∈ A, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (pr q hq).1.ne_zero)
  have nzRoots : (∏ p ∈ roots A, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (prRoots p hp).ne_zero)
  have nzShift : (∏ q ∈ A, (q + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have nzTwo : (2 ^ supply A 2 : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have nzThree : (3 ^ supply A 3 : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  apply Nat.eq_of_factorization_eq (mul_ne_zero nzRoots nzShift)
    (mul_ne_zero (mul_ne_zero nzTwo nzThree) nzA)
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul nzRoots nzShift, Nat.factorization_mul (mul_ne_zero nzTwo nzThree) nzA,
      Nat.factorization_mul nzTwo nzThree, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      factorizationPrimeProduct prRoots, factorizationPrimeProduct (fun q hq => (pr q hq).1),
      Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    change (if p ∈ roots A then 1 else 0) + supply A p =
      (Finsupp.single 2 (supply A 2)) p + (Finsupp.single 3 (supply A 3)) p +
        (if p ∈ A then 1 else 0)
    have absent (p : ℕ) (small : p ≤ 3) : p ∉ A := fun h => (Nat.not_lt_of_ge small) (pr p h).2
    rcases eq_or_ne p 2 with rfl | hp2
    · simp [roots, absent 2 (by decide)]
    rcases eq_or_ne p 3 with rfl | hp3
    · simp [roots, absent 3 (by decide)]
    have hpLower : 3 < p := by have := hp.two_le; omega
    have limited := ledger p hp hpLower
    by_cases mem : p ∈ A
    · by_cases sup : supply A p = 0
      · simp [roots, mem, sup, Ne.symm hp2, Ne.symm hp3]
      · have h1 : supply A p = 1 := by simp [mem] at limited; omega
        simp [roots, mem, h1, Ne.symm hp2, Ne.symm hp3]
    · have hzero : supply A p = 0 := by simpa [mem] using limited
      simp [roots, mem, hzero, Ne.symm hp2, Ne.symm hp3]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem truncatedSupply {V : Finset ℕ} (pr : ∀ p ∈ V, p.Prime ∧ 3 < p) (B : ℕ)
    (ledger : ∀ p, p.Prime → 3 < p → supply V p ≤ if p ∈ V then 1 else 0)
    (p : ℕ) (pp : p.Prime) (pl : 3 < p) :
    let A := V.filter (fun q => q ≤ B)
    supply A p ≤ if p ∈ A then 1 else 0 := by
  let A := V.filter (fun q => q ≤ B)
  change supply A p ≤ if p ∈ A then 1 else 0
  have sub : A ⊆ V := Finset.filter_subset _ _
  have leOld : supply A p ≤ supply V p :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  by_cases hA : p ∈ A
  · simpa [hA, sub hA] using leOld.trans (ledger p pp pl)
  by_cases mem : p ∈ V
  · have pB : B < p := by
      by_contra! small
      exact hA (Finset.mem_filter.mpr ⟨mem, small⟩)
    have none : ∀ q ∈ A, (q + 1).factorization p = 0 := by
      intro q hq
      apply Nat.factorization_eq_zero_of_not_dvd
      intro dv
      have pq := Nat.le_of_dvd (Nat.succ_pos q) dv
      have qB := (Finset.mem_filter.mp hq).2
      have eq : p = q + 1 := by omega
      have op := pp.odd_of_ne_two (by omega)
      have oq := (pr q (sub hq)).1.odd_of_ne_two (by have := (pr q (sub hq)).2; omega)
      obtain ⟨i, hi⟩ := op
      obtain ⟨j, hj⟩ := oq
      omega
    rw [if_neg hA, supply, Finset.sum_eq_zero none]
  · simpa [hA, mem] using leOld.trans (ledger p pp pl)

theorem wholeSupply {D a b : ℕ} {V : Finset ℕ} (D0 : D ≠ 0)
    (pr : ∀ p ∈ V, p.Prime ∧ 3 < p)
    (eq : D * (∏ q ∈ V, (q + 1)) = 2 ^ a * 3 ^ b * (∏ q ∈ V, q)) :
    (∀ p, p.Prime → 3 < p → supply V p ≤ if p ∈ V then 1 else 0) ∧ supply V 3 ≤ b := by
  have nzShift : (∏ q ∈ V, (q + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have nzV : (∏ q ∈ V, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (pr q hq).1.ne_zero)
  have nzTwo : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have nzThree : (3 ^ b : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have exactSup (p : ℕ) : D.factorization p + supply V p =
      (if p = 2 then a else 0) + (if p = 3 then b else 0) + (if p ∈ V then 1 else 0) := by
    have h := congrArg (fun N : ℕ => N.factorization p) eq
    change (D * (∏ q ∈ V, (q + 1))).factorization p = _ at h
    rw [Nat.factorization_mul D0 nzShift, Nat.factorization_mul (mul_ne_zero nzTwo nzThree) nzV,
      Nat.factorization_mul nzTwo nzThree, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      factorizationPrimeProduct (fun q hq => (pr q hq).1)] at h
    simpa only [supply, Finsupp.single_apply, eq_comm] using h
  constructor
  · intro p pp pl
    have h := exactSup p
    simp only [show p ≠ 2 by omega, show p ≠ 3 by omega, if_false, Nat.zero_add] at h
    omega
  · have h3 : 3 ∉ V := fun h => (Nat.lt_irrefl _) (pr 3 h).2
    have h := exactSup 3
    simp [h3] at h
    omega


end FermatPrefixLedger

end

section

open scoped BigOperators

namespace FermatForest

def Child (parent child : ℕ) : Prop := child.Prime ∧ 3 < child ∧ child ∣ parent + 1

abbrev Reach (root vertex : ℕ) := Relation.ReflTransGen Child root vertex

theorem child_lt {q r : ℕ} (pq : q.Prime) (hq : 3 < q) (hr : Child q r) : r < q := by
  have hle := Nat.le_of_dvd (Nat.succ_pos q) hr.2.2
  obtain ⟨u, hu⟩ := pq.odd_of_ne_two (by omega)
  obtain ⟨v, hv⟩ := hr.1.odd_of_ne_two (by have := hr.2.1; omega)
  have hneq : r ≠ q := by
    intro h
    have hDvd : q ∣ q + 1 := h ▸ hr.2.2
    have hd : q ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl q)).mpr hDvd
    exact (Nat.ne_of_gt (show 1 < q by omega)) (Nat.dvd_one.mp hd)
  omega

theorem mem_of_reach {T : Finset ℕ}
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T) {p r : ℕ}
    (hp : p ∈ T) (path : Reach p r) : r ∈ T := by
  induction path with
  | refl => exact hp
  | @tail q r _ hqr ih => exact closed q ih r hqr

theorem le_of_reach {T : Finset ℕ} (pr : ∀ q ∈ T, q.Prime ∧ 3 < q)
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T) {p r : ℕ}
    (hp : p ∈ T) (path : Reach p r) : r ≤ p := by
  induction path with
  | refl => exact le_rfl
  | @tail q r hq hqr ih =>
    obtain ⟨hqPrime, hqLarge⟩ := pr q (mem_of_reach closed hp hq)
    exact (child_lt hqPrime hqLarge hqr).le.trans ih

theorem reachable_from_roots {T E : Finset ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q) (sub : E ⊆ T)
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (parent : ∀ r ∈ T, r ∉ E → ∃ q ∈ T, Child q r) :
    ∀ r, r ∈ T ↔ ∃ p ∈ E, Reach p r := by
  obtain ⟨B, hB⟩ := T.exists_nat_subset_range
  have aux (n : ℕ) : ∀ r ∈ T, B - r = n → ∃ p ∈ E, Reach p r := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r hr hn
      by_cases he : r ∈ E
      · exact ⟨r, he, .refl⟩
      · obtain ⟨q, hq, hqr⟩ := parent r hr he
        have hlt := child_lt (pr q hq).1 (pr q hq).2 hqr
        have hqB := Finset.mem_range.mp (hB hq)
        obtain ⟨p, hp, hpath⟩ := ih (B - q) (by omega) q hq rfl
        exact ⟨p, hp, hpath.tail hqr⟩
  intro r
  refine ⟨fun hr => aux (B - r) r hr rfl, ?_⟩
  rintro ⟨p, hp, hpath⟩
  exact mem_of_reach closed (sub hp) hpath

theorem covered_by_seed_product {T E : Finset ℕ} {a b : ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q) (sub : E ⊆ T)
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (balance : (∏ p ∈ E, p) * (∏ q ∈ T, (q + 1)) = 2 ^ a * 3 ^ b * (∏ q ∈ T, q)) :
    ∀ r, r ∈ T ↔ ∃ p ∈ E, Reach p r := by
  apply reachable_from_roots pr sub closed
  intro r hr he
  have dr : r ∣ (∏ p ∈ E, p) * (∏ q ∈ T, (q + 1)) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hr) _
  rcases (pr r hr).1.dvd_mul.mp dr with hd | hd
  · obtain ⟨p, hp, hdv⟩ := ((pr r hr).1.prime.dvd_finsetProd_iff id).mp hd
    have h := (Nat.prime_dvd_prime_iff_eq (pr r hr).1 (pr p (sub hp)).1).mp hdv
    exact (he (h ▸ hp)).elim
  · obtain ⟨q, hq, hqr⟩ := ((pr r hr).1.prime.dvd_finsetProd_iff (fun q => q + 1)).mp hd
    exact ⟨q, hq, (pr r hr).1, (pr r hr).2, hqr⟩

theorem balanced_component {T : Finset ℕ} {p a b : ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q) (hp : p ∈ T)
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (balance : p * (∏ q ∈ T, (q + 1)) = 2 ^ a * 3 ^ b * (∏ q ∈ T, q)) :
    ∀ r, r ∈ T ↔ Reach p r := by
  have sub : ({p} : Finset ℕ) ⊆ T := Finset.singleton_subset_iff.mpr hp
  intro r
  simpa using covered_by_seed_product pr sub closed (by simpa using balance) r

theorem root_of_zero_supply {T : Finset ℕ} {p : ℕ}
    (zero : (∑ q ∈ T, (q + 1).factorization p) = 0) :
    ∀ q ∈ T, ¬ Child q p := by
  intro q hq hp
  have pos := hp.1.factorization_pos_of_dvd (Nat.succ_ne_zero q) hp.2.2
  have le : (q + 1).factorization p ≤ ∑ r ∈ T, (r + 1).factorization p :=
    Finset.single_le_sum (f := fun r => (r + 1).factorization p) (fun _ _ => Nat.zero_le _) hq
  rw [zero] at le
  exact (Nat.not_lt_of_ge le) pos

theorem shift_factorization_le {T : Finset ℕ} {p q m : ℕ} (hq : q ∈ T)
    (bound : (∑ r ∈ T, (r + 1).factorization p) ≤ m) : (q + 1).factorization p ≤ m :=
  (Finset.single_le_sum (f := fun r => (r + 1).factorization p) (fun _ _ => Nat.zero_le _) hq).trans bound

theorem shift_two_bounds {p upper : ℕ} (pp : p.Prime) (pl : 3 < p)
    (small : p + 1 < 2 ^ (upper + 1)) :
    1 ≤ (p + 1).factorization 2 ∧ (p + 1).factorization 2 ≤ upper := by
  have hEven := (pp.odd_of_ne_two (by omega)).add_odd odd_one
  constructor
  · exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (even_iff_two_dvd.mp hEven)
  · by_contra! large
    have div : 2 ^ (upper + 1) ∣ p + 1 := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.succ_ne_zero p)).mpr (Nat.succ_le_of_lt large)
    exact (not_le_of_gt small) (Nat.le_of_dvd (Nat.succ_pos p) div)

theorem comparable_of_shared_descendant {T : Finset ℕ}
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, Child i r → Child j r → i = j)
    {a b r : ℕ} (ha : a ∈ T) (hb : b ∈ T) (har : Reach a r) (hbr : Reach b r) :
    Reach a b ∨ Reach b a := by
  induction har with
  | refl => exact Or.inr hbr
  | @tail q r haq hqr ih =>
    rcases hbr.cases_tail with h | ⟨s, hbs, hsr⟩
    · subst r
      exact Or.inl (haq.tail hqr)
    · have hq := mem_of_reach closed ha haq
      have hs := mem_of_reach closed hb hbs
      have eq := unique r (closed q hq r hqr) q hq s hs hqr hsr
      subst s
      exact ih hbs

theorem distinct_roots_disjoint {T : Finset ℕ}
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, Child i r → Child j r → i = j)
    {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b)
    (rootA : ∀ q ∈ T, ¬ Child q a) (rootB : ∀ q ∈ T, ¬ Child q b) :
    ∀ r, Reach a r → ¬ Reach b r := by
  intro r har hbr
  rcases comparable_of_shared_descendant closed unique ha hb har hbr with hab | hba
  · rcases hab.cases_tail with h | ⟨q, haq, hqb⟩
    · exact hne h.symm
    · exact rootB q (mem_of_reach closed ha haq) hqb
  · rcases hba.cases_tail with h | ⟨q, hbq, hqa⟩
    · exact hne h
    · exact rootA q (mem_of_reach closed hb hbq) hqa

theorem siblings_disjoint {T : Finset ℕ} (pr : ∀ q ∈ T, q.Prime ∧ 3 < q)
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, Child i r → Child j r → i = j)
    {p a b : ℕ} (hp : p ∈ T) (ha : Child p a) (hb : Child p b) (hne : a ≠ b) :
    ∀ r, Reach a r → ¬ Reach b r := by
  have am := closed p hp a ha
  have bm := closed p hp b hb
  have no_path {a b : ℕ} (ha : Child p a) (hb : Child p b) (hne : a ≠ b)
      (path : Reach a b) : False := by
    rcases path.cases_tail with h | ⟨q, haq, hqb⟩
    · exact hne h.symm
    · have hq := mem_of_reach closed (closed p hp a ha) haq
      have eq := unique b (closed p hp b hb) p hp q hq hb hqb
      subst q
      exact (not_lt_of_ge (le_of_reach pr closed (closed p hp a ha) haq))
        (child_lt (pr p hp).1 (pr p hp).2 ha)
  intro r har hbr
  rcases comparable_of_shared_descendant closed unique am bm har hbr with hab | hba
  · exact no_path ha hb hne hab
  · exact no_path hb ha hne.symm hba

def children (q : ℕ) : Finset ℕ := (q + 1).primeFactors.filter (fun p => 3 < p)

theorem mem_children {q r : ℕ} : r ∈ children q ↔ Child q r := by
  constructor
  · rintro h
    obtain ⟨hpc, hp3⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hpc, hp3, Nat.dvd_of_mem_primeFactors hpc⟩
  · rintro ⟨hp, hp3, hd⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.succ_ne_zero q⟩, hp3⟩

theorem shift_factors {p : ℕ}
    (once : ∀ r ∈ children p, (p + 1).factorization r ≤ 1) :
    p + 1 = 2 ^ (p + 1).factorization 2 * 3 ^ (p + 1).factorization 3 *
      (∏ r ∈ children p, r) := by
  let F := (p + 1).primeFactors
  let G := insert 2 (insert 3 (children p))
  have sub : F ⊆ G := by
    intro r hr
    by_cases h2 : r = 2
    · simp [G, h2]
    by_cases h3 : r = 3
    · simp [G, h3]
    have rPrime := Nat.prime_of_mem_primeFactors hr
    have r3 : 3 < r := by have := rPrime.two_le; omega
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr, r3⟩))
  have prodEq : (∏ r ∈ F, r ^ (p + 1).factorization r) =
      (∏ r ∈ G, r ^ (p + 1).factorization r) := by
    apply Finset.prod_subset sub
    intro r _ hr
    have hzero : (p + 1).factorization r = 0 := Finsupp.notMem_support_iff.mp
      (by simpa only [Nat.support_factorization] using hr)
    rw [hzero, pow_zero]
  have hc2 : 2 ∉ children p := fun h => (by decide : ¬ 3 < 2) (mem_children.mp h).2.1
  have hc3 : 3 ∉ children p := fun h => (by decide : ¬ 3 < 3) (mem_children.mp h).2.1
  have h23 : 2 ∉ insert 3 (children p) := by simp [hc2]
  have kids : (∏ r ∈ children p, r ^ (p + 1).factorization r) = ∏ r ∈ children p, r := by
    apply Finset.prod_congr rfl
    intro r hr
    have h := mem_children.mp hr
    have hPos := h.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) h.2.2
    have hOne : (p + 1).factorization r = 1 := le_antisymm (once r hr) hPos
    rw [hOne, pow_one]
  calc
    p + 1 = ∏ r ∈ F, r ^ (p + 1).factorization r := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
    _ = ∏ r ∈ G, r ^ (p + 1).factorization r := prodEq
    _ = _ := by
      change (∏ r ∈ insert 2 (insert 3 (children p)), r ^ (p + 1).factorization r) = _
      rw [Finset.prod_insert h23, Finset.prod_insert hc3, kids, mul_assoc]

def closure (q : ℕ) : Finset ℕ :=
  if _h : q.Prime ∧ 3 < q then
    insert q ((children q).attach.biUnion (fun p => closure p.1))
  else {q}
termination_by q
decreasing_by exact child_lt _h.1 _h.2 (mem_children.mp p.property)

theorem mem_closure {p r : ℕ} (pp : p.Prime) (pl : 3 < p) :
    r ∈ closure p ↔ Reach p r := by
  induction p using Nat.strong_induction_on generalizing r with
  | h p ih =>
    rw [closure, dif_pos ⟨pp, pl⟩]
    constructor
    · intro hr
      rcases Finset.mem_insert.mp hr with eq | hm
      · subst r
        exact .refl
      · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hm
        have e := mem_children.mp q.property
        have path := (ih q.val (child_lt pp pl e) e.1 e.2.1).mp hq
        exact path.head e
    · intro hr
      rcases hr.cases_head with eq | ⟨q, e, hq⟩
      · exact Finset.mem_insert.mpr (.inl eq.symm)
      · let c : {q // q ∈ children p} := ⟨q, mem_children.mpr e⟩
        exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_attach _ _, (ih q (child_lt pp pl e) e.1 e.2.1).mpr hq⟩))

theorem balanced_component_eq_closure {T : Finset ℕ} {p a b : ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q) (hp : p ∈ T)
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (balance : p * (∏ q ∈ T, (q + 1)) = 2 ^ a * 3 ^ b * (∏ q ∈ T, q)) :
    T = closure p := by
  ext r
  exact (balanced_component pr hp closed balance r).trans (mem_closure (pr p hp).1 (pr p hp).2).symm

theorem prefix_forest {T E : Finset ℕ} {a b : ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q) (sub : E ⊆ T)
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, Child i r → Child j r → i = j)
    (zero : ∀ p ∈ E, (∑ q ∈ T, (q + 1).factorization p) = 0)
    (balance : (∏ p ∈ E, p) * (∏ q ∈ T, (q + 1)) = 2 ^ a * 3 ^ b * (∏ q ∈ T, q)) :
    E.biUnion closure = T ∧ (E : Set ℕ).PairwiseDisjoint closure := by
  constructor
  · ext q
    rw [covered_by_seed_product pr sub closed balance q, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hq⟩
      exact ⟨p, hp, (mem_closure (pr p (sub hp)).1 (pr p (sub hp)).2).mp hq⟩
    · rintro ⟨p, hp, hq⟩
      exact ⟨p, hp, (mem_closure (pr p (sub hp)).1 (pr p (sub hp)).2).mpr hq⟩
  · intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro r hrp hrq
    have hpE : p ∈ E := Finset.mem_coe.mp hp
    have hqE : q ∈ E := Finset.mem_coe.mp hq
    have wp := pr p (sub hpE)
    have wq := pr q (sub hqE)
    exact distinct_roots_disjoint closed unique (sub hpE) (sub hqE) hne
      (root_of_zero_supply (zero p hpE)) (root_of_zero_supply (zero q hqE)) r
      ((mem_closure wp.1 wp.2).mp hrp) ((mem_closure wq.1 wq.2).mp hrq)

theorem child_closures_pairwise {T : Finset ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q)
    (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, Child i r → Child j r → i = j)
    {p : ℕ} (hp : p ∈ T) : ((children p : Finset ℕ) : Set ℕ).PairwiseDisjoint closure := by
  intro a ha b hb hne
  apply Finset.disjoint_left.mpr
  intro r hra hrb
  have ea := mem_children.mp (Finset.mem_coe.mp ha)
  have eb := mem_children.mp (Finset.mem_coe.mp hb)
  exact siblings_disjoint pr closed unique hp ea eb hne r
    ((mem_closure ea.1 ea.2.1).mp hra) ((mem_closure eb.1 eb.2.1).mp hrb)

theorem closure_unfold {p : ℕ} (pp : p.Prime) (pl : 3 < p) :
    closure p = insert p ((children p).biUnion closure) := by
  rw [closure, dif_pos ⟨pp, pl⟩, Finset.attach_biUnion]

theorem root_not_in_child_closures {T : Finset ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q) (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    {p : ℕ} (hp : p ∈ T) : p ∉ (children p).biUnion closure := by
  intro hm
  obtain ⟨q, hq, hqClosure⟩ := Finset.mem_biUnion.mp hm
  have e := mem_children.mp hq
  have hpath := (mem_closure e.1 e.2.1).mp hqClosure
  have le := le_of_reach pr closed (closed p hp q e) hpath
  exact (not_lt_of_ge le) (child_lt (pr p hp).1 (pr p hp).2 e)

theorem closure_subset {T : Finset ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q) (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    {p : ℕ} (hp : p ∈ T) : closure p ⊆ T :=
  fun _ h => mem_of_reach closed hp ((mem_closure (pr p hp).1 (pr p hp).2).mp h)

theorem closure_supply_bound {T : Finset ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q) (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    (ledger : ∀ r, r.Prime → 3 < r → (∑ q ∈ T, (q + 1).factorization r) ≤ if r ∈ T then 1 else 0)
    {p : ℕ} (hp : p ∈ T) (r : ℕ) (rp : r.Prime) (rl : 3 < r) :
    (∑ q ∈ closure p, (q + 1).factorization r) ≤ if r ∈ closure p then 1 else 0 := by
  have sub := closure_subset pr closed hp
  by_cases hr : r ∈ closure p
  · have hm : (∑ q ∈ closure p, (q + 1).factorization r) ≤ ∑ q ∈ T, (q + 1).factorization r :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    simpa [hr, sub hr] using hm.trans (ledger r rp rl)
  · rw [if_neg hr]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro q hq
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have wp := pr p hp
    have path := (mem_closure wp.1 wp.2).mp hq
    exact hr ((mem_closure wp.1 wp.2).mpr (path.tail ⟨rp, rl, hd⟩))

theorem roots_closure_eq_singleton {T : Finset ℕ}
    (pr : ∀ q ∈ T, q.Prime ∧ 3 < q) (closed : ∀ q ∈ T, ∀ r, Child q r → r ∈ T)
    {p : ℕ} (hp : p ∈ T) :
    ((closure p).filter (fun r => (∑ q ∈ closure p, (q + 1).factorization r) = 0)) = {p} := by
  have wp := pr p hp
  ext r
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, hzero⟩
    rcases ((mem_closure wp.1 wp.2).mp hr).cases_tail with h | ⟨q, hq, hqr⟩
    · exact h
    · exact (root_of_zero_supply hzero q ((mem_closure wp.1 wp.2).mpr hq) hqr).elim
  · rintro rfl
    refine ⟨(mem_closure wp.1 wp.2).mpr .refl, Finset.sum_eq_zero ?_⟩
    intro q hq
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have path := (mem_closure wp.1 wp.2).mp hq
    have hqT := mem_of_reach closed hp path
    exact (not_lt_of_ge (le_of_reach pr closed hp path)) (child_lt (pr q hqT).1 (pr q hqT).2 ⟨wp.1, wp.2, hd⟩)

def leaves (p : ℕ) : Finset ℕ := (closure p).filter (fun r => children r = ∅)

theorem leaves_unfold {p : ℕ} (pp : p.Prime) (pl : 3 < p) :
    leaves p = if children p = ∅ then {p} else (children p).biUnion leaves := by
  unfold leaves
  rw [closure_unfold pp pl, Finset.filter_insert]
  split_ifs with h
  · simp [h]
  · exact Finset.filter_biUnion _ _ _

theorem leaves_nonempty {p : ℕ} (pp : p.Prime) (pl : 3 < p) : (leaves p).Nonempty := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [leaves_unfold pp pl]
    split_ifs with h
    · exact ⟨p, Finset.mem_singleton_self _⟩
    · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have e := mem_children.mp hq
      obtain ⟨r, hr⟩ := ih q (child_lt pp pl e) e.1 e.2.1
      exact ⟨r, Finset.mem_biUnion.mpr ⟨q, hq, hr⟩⟩


end FermatForest

end

section

namespace FermatFastPrefix

structure Ratio where
  num : ℕ
  den : ℕ
  pos : 0 < den

def Ratio.value (r : Ratio) : ℚ := (r.num : ℚ) / r.den

def Ratio.mul (a b : Ratio) : Ratio := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def Ratio.atMost (a b : Ratio) : Bool := decide (a.num * b.den ≤ b.num * a.den)

def unitRatio : Ratio := ⟨1, 1, by decide⟩

def threshold : Ratio := ⟨703, 625, by decide⟩

def cap : Ratio := ⟨1125001, 1000000, by decide⟩

theorem Ratio.value_mul (a b : Ratio) : (a.mul b).value = a.value * b.value := by
  simp [Ratio.value, Ratio.mul, div_mul_div_comm]

theorem Ratio.value_nonneg (a : Ratio) : 0 ≤ a.value :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem Ratio.atMost_iff (a b : Ratio) : a.atMost b = true ↔ a.value ≤ b.value := by
  have hp : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast a.pos
  have hq : (0 : ℚ) < (b.den : ℚ) := by exact_mod_cast b.pos
  rw [Ratio.atMost, decide_eq_true_eq, Ratio.value, Ratio.value, div_le_div_iff₀ hp hq]
  exact_mod_cast Iff.rfl

theorem unitRatio_value : unitRatio.value = 1 := by simp [unitRatio, Ratio.value]

structure RootRow where
  prime : ℕ
  leaves : List ℕ
  cost : ℕ
  numerator : ℕ

def RootRow.ratio (row : RootRow) : Ratio :=
  ⟨row.numerator, max 1 row.prime, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩

structure RootGroup where
  rows : List RootRow
  bound0 : Ratio
  bound1 : Ratio
  bound2 : Ratio

def RootGroup.bound (group : RootGroup) (budget : ℕ) : Ratio :=
  if budget = 0 then group.bound0 else if budget = 1 then group.bound1 else group.bound2

def suffixBound : List RootGroup → ℕ → Ratio
  | [], _ => unitRatio
  | group :: _, budget => group.bound budget

def localValid (group : RootGroup) (rest : List RootGroup) : Bool :=
  ([0, 1, 2] : List ℕ).all fun budget =>
    (suffixBound rest budget).atMost (group.bound budget) &&
    group.rows.all (fun row =>
      if row.cost ≤ budget then
        (row.ratio.mul (suffixBound rest (budget - row.cost))).atMost (group.bound budget)
      else true)

def validate : List RootGroup → Bool
  | [] => true
  | group :: rest => localValid group rest && validate rest

theorem validateAt {group rest budget} (valid : localValid group rest = true) (hb : budget ≤ 2) :
    (suffixBound rest budget).value ≤ (group.bound budget).value ∧
      ∀ row ∈ group.rows, row.cost ≤ budget →
        row.ratio.value * (suffixBound rest (budget - row.cost)).value ≤ (group.bound budget).value := by
  have mem : budget ∈ ([0, 1, 2] : List ℕ) := by simp; omega
  have checks := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp valid) budget mem)
  refine ⟨(Ratio.atMost_iff _ _).mp checks.1, ?_⟩
  intro row hrow cost
  have pass := (List.all_eq_true.mp checks.2) row hrow
  rw [if_pos cost] at pass
  simpa only [Ratio.value_mul] using (Ratio.atMost_iff _ _).mp pass

def RootRow.eligible (row : RootRow) (available : List ℕ) (budget : ℕ) (weight : Ratio) : Bool :=
  row.leaves.all (fun leaf => available.contains leaf) &&
    decide (row.cost ≤ budget) && (weight.mul row.ratio).atMost cap

def verify : List RootGroup → List ℕ → ℕ → Ratio → Bool
  | [], _, _, weight => weight.atMost threshold
  | group :: rest, available, budget, weight =>
    if (weight.mul (group.bound budget)).atMost threshold then true else
      verify rest available budget weight && group.rows.all (fun row =>
        if row.eligible available budget weight then
          verify rest (available.filter fun leaf => !(row.leaves.contains leaf)) (budget - row.cost)
            (weight.mul row.ratio)
        else true)

inductive Profile : List RootGroup → List ℕ → ℕ → Ratio → Ratio → Prop where
  | complete {available budget weight} : Profile [] available budget weight weight
  | skip {group rest available budget weight output}
      (restProfile : Profile rest available budget weight output) :
      Profile (group :: rest) available budget weight output
  | takeRow {row group rest available budget weight output}
      (inGroup : row ∈ group.rows) (cost : row.cost ≤ budget)
      (eligible : row.eligible available budget weight = true)
      (restProfile : Profile rest (available.filter fun leaf => !(row.leaves.contains leaf))
        (budget - row.cost) (weight.mul row.ratio) output) :
      Profile (group :: rest) available budget weight output

theorem profileUpper {groups available budget weight output} (profile : Profile groups available budget weight output)
    (valid : validate groups = true) (hb : budget ≤ 2) :
    output.value ≤ weight.value * (suffixBound groups budget).value := by
  induction profile with
  | complete => simp [suffixBound, unitRatio_value]
  | @skip group rest available budget weight output restProfile ih =>
    have checks := Bool.and_eq_true_iff.mp valid
    exact (ih checks.2 hb).trans (mul_le_mul_of_nonneg_left (validateAt checks.1 hb).1 weight.value_nonneg)
  | @takeRow row group rest available budget weight output inGroup cost eligible restProfile ih =>
    have checks := Bool.and_eq_true_iff.mp valid
    refine (ih checks.2 (by omega)).trans ?_
    rw [Ratio.value_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((validateAt checks.1 hb).2 row inGroup cost) weight.value_nonneg

theorem verifiedProfile {groups available budget weight output}
    (profile : Profile groups available budget weight output) (valid : validate groups = true)
    (hb : budget ≤ 2) (checked : verify groups available budget weight = true) :
    output.value ≤ threshold.value := by
  induction profile with
  | complete => exact (Ratio.atMost_iff _ _).mp checked
  | @skip group rest available budget weight output restProfile ih =>
    have checks := Bool.and_eq_true_iff.mp valid
    by_cases bound : (weight.mul (group.bound budget)).atMost threshold = true
    · have h := (Ratio.atMost_iff _ _).mp bound
      rw [Ratio.value_mul] at h
      exact ((profileUpper restProfile checks.2 hb).trans
        (mul_le_mul_of_nonneg_left (validateAt checks.1 hb).1 weight.value_nonneg)).trans h
    · simp only [verify, if_neg bound] at checked
      exact ih checks.2 hb (Bool.and_eq_true_iff.mp checked).1
  | @takeRow row group rest available budget weight output inGroup cost eligible restProfile ih =>
    have checks := Bool.and_eq_true_iff.mp valid
    by_cases bound : (weight.mul (group.bound budget)).atMost threshold = true
    · have top := (Ratio.atMost_iff _ _).mp bound
      rw [Ratio.value_mul] at top
      have h := profileUpper restProfile checks.2 (show budget - row.cost ≤ 2 by omega)
      rw [Ratio.value_mul, mul_assoc] at h
      exact (h.trans (mul_le_mul_of_nonneg_left ((validateAt checks.1 hb).2 row inGroup cost)
        weight.value_nonneg)).trans top
    · simp only [verify, if_neg bound] at checked
      have selected := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 row inGroup
      simp only [eligible, ↓reduceIte] at selected
      exact ih checks.2 (by omega) selected

def rootOptions : List RootGroup :=

[
  ⟨[
    ⟨11, [11], 1, 12⟩,
    ⟨43, [11], 1, 48⟩,
    ⟨131, [11], 2, 144⟩,
    ⟨257, [11], 2, 288⟩,
    ⟨263, [11], 2, 288⟩,
    ⟨523, [11], 2, 576⟩,
    ⟨1031, [11], 2, 1152⟩,
    ⟨1033, [11, 47], 2, 1152⟩,
    ⟨1051, [11], 2, 1152⟩,
    ⟨2063, [11], 2, 2304⟩,
    ⟨2111, [11], 2, 2304⟩,
    ⟨4111, [11], 2, 4608⟩,
    ⟨4127, [11], 2, 4608⟩,
    ⟨4201, [11, 191], 2, 4608⟩,
    ⟨5503, [11], 1, 6144⟩,
    ⟨8221, [11], 2, 9216⟩,
    ⟨8263, [11, 47], 2, 9216⟩,
    ⟨8443, [11], 2, 9216⟩,
    ⟨8447, [11], 2, 9216⟩,
    ⟨16447, [11], 2, 18432⟩,
    ⟨16741, [11, 127], 2, 18432⟩,
    ⟨16763, [11, 127], 2, 18432⟩,
    ⟨16831, [11], 2, 18432⟩,
    ⟨32887, [11], 2, 36864⟩,
    ⟨33023, [11], 2, 36864⟩,
    ⟨33703, [11, 383], 2, 36864⟩,
    ⟨33791, [11], 2, 36864⟩,
    ⟨65983, [11], 2, 73728⟩,
    ⟨66047, [11], 2, 73728⟩,
    ⟨66103, [11, 47], 2, 73728⟩,
    ⟨66943, [11], 2, 73728⟩,
    ⟨67231, [11, 191], 2, 73728⟩
  ], ⟨34359738368, 32231435791, by decide⟩, ⟨211106232532992, 177369591157873, by decide⟩, ⟨1297036692682702848, 1065459134085343111, by decide⟩⟩,
  ⟨[
    ⟨17, [17], 2, 18⟩,
    ⟨67, [17], 2, 72⟩,
    ⟨271, [17], 2, 288⟩,
    ⟨541, [17], 2, 576⟩,
    ⟨1087, [17], 2, 1152⟩,
    ⟨2143, [17], 2, 2304⟩,
    ⟨4153, [17, 31], 2, 4608⟩,
    ⟨4327, [17], 2, 4608⟩,
    ⟨8431, [17, 31], 2, 9216⟩,
    ⟨33223, [17, 31], 2, 36864⟩,
    ⟨34303, [17], 2, 36864⟩,
    ⟨34543, [17, 127], 2, 36864⟩,
    ⟨34687, [17], 2, 36864⟩,
    ⟨66463, [17, 31], 2, 73728⟩,
    ⟨67447, [17, 31], 2, 73728⟩,
    ⟨68071, [17, 127], 2, 73728⟩,
    ⟨69247, [17], 2, 73728⟩
  ], ⟨34359738368, 32231435791, by decide⟩, ⟨211106232532992, 193614234796537, by decide⟩, ⟨1266637395197952, 1070824991284393, by decide⟩⟩,
  ⟨[
    ⟨31, [31], 0, 32⟩,
    ⟨61, [31], 0, 64⟩,
    ⟨487, [31], 0, 512⟩,
    ⟨557, [31], 2, 576⟩,
    ⟨743, [31], 1, 768⟩,
    ⟨991, [31], 0, 1024⟩,
    ⟨1097, [31], 2, 1152⟩,
    ⟨1487, [31], 1, 1536⟩,
    ⟨1951, [31], 0, 2048⟩,
    ⟨2927, [31], 1, 3072⟩,
    ⟨2971, [31], 1, 3072⟩,
    ⟨3967, [31], 0, 4096⟩,
    ⟨4391, [31], 2, 4608⟩,
    ⟨4457, [31], 2, 4608⟩,
    ⟨4463, [31], 2, 4608⟩,
    ⟨5827, [31, 47], 1, 6144⟩,
    ⟨5843, [31], 1, 6144⟩,
    ⟨7873, [31, 127], 0, 8192⟩,
    ⟨7927, [31], 0, 8192⟩,
    ⟨7933, [31], 0, 8192⟩,
    ⟨8741, [31, 47], 2, 9216⟩,
    ⟨8783, [31], 2, 9216⟩,
    ⟨8803, [31, 71], 2, 9216⟩,
    ⟨11467, [31, 47], 1, 12288⟩,
    ⟨11887, [31], 1, 12288⟩,
    ⟨11903, [31], 1, 12288⟩,
    ⟨15493, [31, 127], 0, 16384⟩,
    ⟨15583, [31], 0, 16384⟩,
    ⟨15607, [31], 0, 16384⟩,
    ⟨17483, [31, 47], 2, 18432⟩,
    ⟨17551, [31], 2, 18432⟩,
    ⟨17827, [31], 2, 18432⟩,
    ⟨17837, [31], 2, 18432⟩,
    ⟨17851, [31], 2, 18432⟩,
    ⟨23311, [31, 47], 1, 24576⟩,
    ⟨23371, [31], 1, 24576⟩,
    ⟨23767, [31], 1, 24576⟩,
    ⟨23773, [31], 1, 24576⟩,
    ⟨23801, [31], 1, 24576⟩,
    ⟨31231, [31], 0, 32768⟩,
    ⟨34403, [31, 47], 2, 36864⟩,
    ⟨34843, [31, 47], 2, 36864⟩,
    ⟨34961, [31, 47], 2, 36864⟩,
    ⟨34963, [31, 47], 2, 36864⟩,
    ⟨35117, [31], 2, 36864⟩,
    ⟨46751, [31], 1, 49152⟩,
    ⟨46831, [31], 1, 49152⟩,
    ⟨47237, [31, 127], 1, 49152⟩,
    ⟨47491, [31, 383], 1, 49152⟩,
    ⟨47533, [31], 1, 49152⟩,
    ⟨62983, [31, 127], 0, 65536⟩,
    ⟨63463, [31], 0, 65536⟩,
    ⟨63487, [31], 0, 65536⟩,
    ⟨69931, [31, 47], 2, 73728⟩,
    ⟨70183, [31, 71], 2, 73728⟩,
    ⟨70207, [31], 2, 73728⟩,
    ⟨70271, [31], 2, 73728⟩,
    ⟨70423, [31, 71], 2, 73728⟩,
    ⟨71237, [31, 383], 2, 73728⟩,
    ⟨71327, [31], 2, 73728⟩,
    ⟨71347, [31], 2, 73728⟩,
    ⟨91621, [31, 47], 1, 98304⟩,
    ⟨92957, [31, 127], 1, 98304⟩,
    ⟨93487, [31], 1, 98304⟩,
    ⟨93497, [31], 1, 98304⟩,
    ⟨93503, [31], 1, 98304⟩,
    ⟨95071, [31], 1, 98304⟩,
    ⟨95203, [31], 1, 98304⟩,
    ⟨95231, [31], 1, 98304⟩
  ], ⟨34359738368, 32231435791, by decide⟩, ⟨211106232532992, 193614234796537, by decide⟩, ⟨1266637395197952, 1144977073923289, by decide⟩⟩,
  ⟨[
    ⟨47, [47], 1, 48⟩,
    ⟨281, [47], 2, 288⟩,
    ⟨563, [47], 2, 576⟩,
    ⟨751, [47], 1, 768⟩,
    ⟨1123, [47], 2, 1152⟩,
    ⟨2251, [47], 2, 2304⟩,
    ⟨6007, [47], 1, 6144⟩,
    ⟨9007, [47], 2, 9216⟩,
    ⟨9011, [47], 2, 9216⟩,
    ⟨18013, [47], 2, 18432⟩,
    ⟨18047, [47], 2, 18432⟩,
    ⟨72031, [47], 2, 73728⟩
  ], ⟨2097152, 2080387, by decide⟩, ⟨12884901888, 12496884709, by decide⟩, ⟨2473901162496, 2386904979419, by decide⟩⟩,
  ⟨[
    ⟨71, [71], 2, 72⟩,
    ⟨283, [71], 2, 288⟩,
    ⟨36067, [71, 127], 2, 36864⟩,
    ⟨71881, [71, 127], 2, 73728⟩
  ], ⟨2097152, 2080387, by decide⟩, ⟨402653184, 397353917, by decide⟩, ⟨154618822656, 149540297947, by decide⟩⟩,
  ⟨[
    ⟨127, [127], 0, 128⟩,
    ⟨761, [127], 1, 768⟩,
    ⟨1523, [127], 1, 1536⟩,
    ⟨6091, [127], 1, 6144⟩,
    ⟨9137, [127], 2, 9216⟩,
    ⟨18287, [127], 2, 18432⟩,
    ⟨36527, [127], 2, 36864⟩,
    ⟨36551, [127], 2, 36864⟩,
    ⟨48767, [127], 1, 49152⟩,
    ⟨73091, [127], 2, 73728⟩
  ], ⟨2097152, 2080387, by decide⟩, ⟨402653184, 397353917, by decide⟩, ⟨9895604649984, 9727621242077, by decide⟩⟩,
  ⟨[
    ⟨191, [191], 1, 192⟩,
    ⟨4583, [191], 2, 4608⟩,
    ⟨36671, [191], 2, 36864⟩,
    ⟨73327, [191], 2, 73728⟩
  ], ⟨16384, 16381, by decide⟩, ⟨3145728, 3128771, by decide⟩, ⟨77309411328, 76595442851, by decide⟩⟩,
  ⟨[
    ⟨383, [383], 1, 384⟩,
    ⟨1531, [383], 1, 1536⟩,
    ⟨2297, [383], 2, 2304⟩,
    ⟨3061, [383], 1, 3072⟩,
    ⟨6121, [383], 1, 6144⟩,
    ⟨9187, [383], 2, 9216⟩,
    ⟨12241, [383], 1, 12288⟩,
    ⟨18371, [383], 2, 18432⟩,
    ⟨24481, [383], 1, 24576⟩,
    ⟨36767, [383], 2, 36864⟩,
    ⟨48991, [383], 1, 49152⟩,
    ⟨73483, [383], 2, 73728⟩,
    ⟨97927, [383], 1, 98304⟩,
    ⟨98047, [383], 1, 98304⟩
  ], ⟨16384, 16381, by decide⟩, ⟨402653184, 401023261, by decide⟩, ⟨9895604649984, 9853542546031, by decide⟩⟩,
  ⟨[
    ⟨1151, [1151], 2, 1152⟩,
    ⟨4603, [1151], 2, 4608⟩
  ], ⟨16384, 16381, by decide⟩, ⟨402653184, 402497551, by decide⟩, ⟨75497472, 75401743, by decide⟩⟩,
  ⟨[
    ⟨6143, [6143], 1, 6144⟩,
    ⟨24571, [6143], 1, 24576⟩,
    ⟨36857, [6143], 2, 36864⟩
  ], ⟨16384, 16381, by decide⟩, ⟨402653184, 402497551, by decide⟩, ⟨402653184, 402497551, by decide⟩⟩,
  ⟨[
    ⟨8191, [8191], 0, 8192⟩,
    ⟨16381, [8191], 0, 16384⟩
  ], ⟨16384, 16381, by decide⟩, ⟨16384, 16381, by decide⟩, ⟨1207959552, 1207721987, by decide⟩⟩,
  ⟨[
    ⟨73727, [73727], 2, 73728⟩
  ], ⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩, ⟨73728, 73727, by decide⟩⟩
]

def startingLeaves : List ℕ := [11, 17, 31, 47, 71, 127, 191, 383, 1151, 6143, 8191, 73727]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem limitsChecked : validate rootOptions = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem boundedArithmetic : verify rootOptions startingLeaves 2 unitRatio = true := by decide

theorem prefixProfileBound {weight : Ratio} (h : Profile rootOptions startingLeaves 2 unitRatio weight) :
    weight.value ≤ 703 / 625 := verifiedProfile h limitsChecked (by decide) boundedArithmetic


end FermatFastPrefix

end

section

namespace FermatFastPrefix
structure ChildData where
  primeProduct : ℕ
  numeratorProduct : ℕ
  cost : ℕ
  leaves : List ℕ

def ChildData.empty : ChildData := ⟨1, 1, 0, []⟩

def ChildData.add (state : ChildData) (child : RootRow) : ChildData :=
  ⟨state.primeProduct * child.prime, state.numeratorProduct * child.numerator,
    state.cost + child.cost, state.leaves ++ child.leaves⟩

def ChildData.accepts (state : ChildData) (child : RootRow) : Bool :=
  decide (2 * state.primeProduct * child.prime ≤ 100001) && decide (state.cost + child.cost ≤ 2) &&
    child.leaves.all (fun l => !state.leaves.contains l)

def ChildData.parent (state : ChildData) (a b : ℕ) : RootRow :=
  let scale := 2 ^ a * 3 ^ b
  let p := scale * state.primeProduct - 1
  ⟨p, if state.leaves.isEmpty then [p] else state.leaves, state.cost + b, scale * state.numeratorProduct⟩

def RootRow.numericOK (row : RootRow) : Prop :=
  11 ≤ row.prime ∧ row.prime ≤ 100000 ∧ row.cost ≤ 2 ∧
  row.prime ≠ 23 ∧ row.prime ≠ 137 ∧ row.prime ≠ 547 ∧
  row.numerator * 1000000 ≤ row.prime * 1125001

instance (row : RootRow) : Decidable row.numericOK := by unfold RootRow.numericOK; infer_instance

def RootRow.valid (row : RootRow) : Prop := row.numericOK ∧ row.prime.Prime

def RootRow.sameProfile (a b : RootRow) : Bool :=
  a.prime == b.prime && a.cost == b.cost && a.numerator == b.numerator &&
    a.leaves.all (fun leaf => b.leaves.contains leaf) && b.leaves.all (fun leaf => a.leaves.contains leaf)

def allRows : List RootRow := rootOptions.flatMap RootGroup.rows

def compositeBuckets : List (List (ℕ × ℕ)) := [
  [],
  [(65, 5), (513, 3), (11841, 3), (15745, 5), (23745, 3), (36545, 5), (48513, 3), (48961, 11), (67393, 19), (68801, 107), (71361, 3), (97281, 3)],
  [],
  [(515, 5), (1027, 13), (15747, 3), (23683, 11), (23875, 5), (31491, 3), (33603, 3), (35651, 7), (35907, 3), (36547, 7), (48963, 3), (67011, 3), (72003, 3), (93123, 3), (97027, 7), (97923, 3)],
  [],
  [(133, 7), (261, 3), (2245, 5), (11653, 43), (17605, 5), (18373, 19), (23301, 3), (23621, 13), (33541, 17), (35525, 5), (35653, 101), (36741, 3), (46725, 3), (68805, 3), (72133, 53), (94981, 19)],
  [],
  [(135, 3), (2055, 3), (2247, 3), (6087, 3), (8775, 3), (11655, 3), (17607, 3), (18375, 3), (31495, 5), (33607, 7), (35655, 3), (36743, 7), (47367, 3), (47751, 3), (48967, 23), (67207, 7), (68807, 83), (71303, 113), (71815, 5), (72135, 3), (73095, 3), (94983, 3)],
  [],
  [(16521, 3), (17481, 3), (17545, 5), (30985, 5), (33481, 7), (36041, 23), (47561, 199), (93641, 29), (94473, 3), (94921, 23)],
  [],
  [(267, 3), (4491, 3), (23307, 3), (30987, 3), (33483, 3), (35211, 3), (36043, 7), (36747, 3), (46603, 29), (47243, 7), (66123, 3), (67083, 3), (71051, 227), (71307, 3), (71627, 41), (93451, 113), (94475, 5)],
  [],
  [(141, 3), (525, 3), (973, 7), (1485, 3), (2061, 3), (8653, 17), (8781, 3), (9165, 3), (16525, 5), (17421, 3), (47181, 3), (66445, 5), (67341, 3), (67405, 5), (68685, 3), (71373, 3), (73101, 3)],
  [],
  [(15, 3), (143, 11), (527, 17), (975, 3), (2255, 5), (4495, 5), (6095, 5), (8271, 3), (8655, 3), (8911, 7), (9167, 89), (12175, 5), (16527, 3), (16591, 47), (18383, 31), (22351, 7), (23375, 5), (33231, 3), (33615, 3), (35215, 5), (35663, 19), (36047, 11), (36751, 11), (47567, 13), (48975, 3), (62991, 3), (66447, 3), (67215, 3), (67407, 3), (71311, 29), (71375, 5), (73103, 41), (73487, 43), (93647, 37), (94735, 5), (95503, 43), (97935, 3)],
  [],
  [(2065, 5), (2193, 3), (8401, 31), (8913, 3), (33681, 3), (45777, 3), (46481, 53), (66001, 13), (69841, 211), (69905, 5), (70865, 5)],
  [],
  [(2067, 3), (2195, 5), (5587, 37), (8403, 3), (8915, 5), (12243, 3), (16851, 3), (32851, 7), (33043, 173), (35091, 3), (61971, 3), (65875, 5), (66963, 3), (68563, 11), (72083, 11), (95123, 7)],
  [],
  [(1045, 5), (4501, 7), (4565, 5), (8661, 3), (12181, 13), (22933, 17), (34965, 3), (46741, 43)],
  [],
  [(87, 3), (343, 7), (535, 5), (1047, 3), (2263, 31), (4183, 47), (4503, 3), (8407, 7), (8983, 13), (12183, 3), (12247, 37), (18007, 11), (18263, 7), (22935, 3), (34647, 3), (34967, 73), (36823, 23), (46615, 5), (46743, 3), (48727, 7), (61975, 5), (66967, 167), (67543, 7), (72087, 3), (73495, 5), (91735, 5), (93207, 3), (94487, 19)],
  [],
  [(1113, 3), (2073, 3), (4505, 5), (8921, 11), (17561, 17), (34905, 3), (35673, 3), (70233, 3), (71321, 73), (94425, 3), (95065, 5)],
  [],
  [(731, 17), (1115, 5), (1947, 3), (4123, 7), (4571, 7), (17307, 3), (17563, 7), (18331, 23), (24027, 3), (31707, 3), (33051, 3), (33115, 5), (35675, 5), (62427, 3), (70235, 5), (94363, 197), (95067, 3), (95195, 5)],
  [],
  [(93, 3), (1053, 3), (1501, 19), (2973, 3), (4125, 3), (4317, 3), (5853, 3), (8925, 3), (16861, 13), (17565, 3), (33693, 3), (34525, 5), (35101, 11), (36573, 3), (46621, 23), (66333, 3), (69085, 5), (73053, 3), (93661, 229)],
  [],
  [(95, 5), (287, 7), (351, 3), (543, 3), (1055, 5), (1375, 5), (1503, 3), (2271, 3), (2975, 5), (4063, 17), (4191, 3), (4511, 13), (5855, 5), (6111, 3), (8223, 3), (8415, 3), (8671, 13), (8927, 79), (8991, 3), (9055, 5), (12191, 73), (12255, 3), (16543, 71), (16735, 5), (16863, 3), (17311, 7), (17567, 11), (17823, 3), (18015, 3), (18335, 5), (23775, 3), (24031, 7), (24351, 3), (31711, 19), (32991, 3), (33055, 5), (33183, 3), (33631, 13), (34783, 7), (35103, 3), (35935, 5), (36575, 5), (36831, 3), (44703, 3), (46623, 3), (47583, 3), (48735, 3), (62431, 149), (66015, 3), (67551, 3), (68575, 5), (69087, 3), (70431, 3), (72095, 5), (73055, 5), (73503, 3), (91743, 3), (93663, 3), (95135, 5), (97951, 7)],
  [],
  [(33, 3), (2913, 3), (9185, 5), (11937, 3), (16801, 53), (17825, 5), (17953, 13), (18273, 3), (33505, 5), (36001, 7), (46561, 101), (68833, 17), (69153, 3), (69921, 3), (93153, 3)],
  [],
  [(35, 5), (3043, 17), (4131, 3), (4387, 41), (16611, 3), (16803, 3), (18275, 5), (24483, 3), (67363, 31), (69923, 7), (70115, 5), (91555, 5), (92963, 13)],
  [],
  [(1125, 3), (3045, 3), (5733, 3), (11685, 3), (18021, 3), (33061, 7), (35813, 59), (69925, 5), (73445, 5)],
  [],
  [(1127, 7), (3047, 11), (4135, 5), (4455, 3), (8295, 3), (9191, 7), (11175, 3), (11687, 13), (16615, 5), (16807, 7), (17831, 11), (18023, 67), (23783, 17), (24487, 47), (35687, 127), (46823, 7), (65703, 3), (65767, 13), (66087, 3), (69927, 3), (70247, 199), (95207, 7)],
  [],
  [(2793, 3), (2921, 23), (8425, 5), (16425, 3), (32937, 3), (34281, 3), (92841, 3)],
  [],
  [(171, 3), (1131, 3), (2091, 3), (4203, 3), (6123, 3), (9003, 3), (9131, 23), (11883, 3), (17323, 17), (18411, 3), (24363, 3), (33771, 3), (45867, 3), (67051, 19), (71403, 3), (73451, 7), (93483, 3), (98283, 3)],
  [],
  [(365, 5), (2285, 5), (12013, 41), (15853, 83), (16557, 3), (31213, 7), (47597, 11), (65773, 17), (71405, 5), (71533, 7), (98285, 5)],
  [],
  [(175, 5), (495, 3), (687, 3), (1071, 3), (1135, 5), (2031, 3), (2095, 5), (3055, 5), (4207, 7), (4335, 3), (4527, 3), (6127, 11), (7791, 3), (8367, 3), (12015, 3), (15855, 3), (16495, 5), (16815, 3), (17391, 3), (17967, 3), (18415, 5), (23791, 37), (24367, 7), (24495, 3), (31215, 3), (33007, 13), (33775, 5), (34287, 3), (36015, 3), (45871, 7), (47535, 3), (63471, 3), (65775, 3), (66031, 7), (67055, 5), (69231, 3), (69295, 5), (69935, 5), (70127, 23), (70255, 5), (71407, 7), (73647, 3), (88047, 3), (93231, 3), (96111, 3), (97455, 3), (98287, 7)],
  [],
  [(561, 3), (1521, 3), (4401, 3), (4593, 3), (8305, 5), (17201, 103), (18033, 3), (35057, 11), (47601, 3), (66801, 3), (73713, 3)],
  [],
  [(243, 3), (371, 7), (2163, 3), (2227, 17), (2291, 29), (4147, 11), (4595, 5), (8307, 3), (11891, 11), (17843, 7), (23411, 41), (31731, 3), (32883, 3), (34035, 3), (35123, 11), (47603, 181), (65523, 3), (66035, 5), (66547, 13), (69811, 7), (72051, 3), (73715, 5), (95091, 3), (98291, 227)],
  [],
  [(565, 5), (2101, 11), (5941, 13), (9205, 5), (16885, 5), (33525, 3), (35701, 19), (36725, 5), (49141, 157), (69685, 5)],
  [],
  [(247, 13), (375, 3), (567, 3), (1015, 5), (1463, 7), (1527, 3), (2103, 3), (2167, 11), (2231, 23), (3063, 3), (3895, 5), (4215, 3), (5943, 3), (8247, 3), (8695, 5), (9143, 41), (9207, 3), (11895, 3), (16503, 3), (16887, 3), (17143, 7), (17271, 3), (23415, 3), (31735, 5), (33015, 3), (33527, 13), (34615, 5), (35063, 7), (35127, 3), (35703, 3), (36663, 3), (44023, 7), (48055, 5), (49143, 3), (63415, 5), (65527, 7), (66231, 3), (67575, 3), (69687, 3), (70263, 3), (71351, 7), (72055, 5), (73463, 13), (95095, 5), (95223, 3)],
  [],
  [(121, 11), (185, 5), (1081, 23), (1145, 5), (5945, 5), (11705, 5), (15865, 5), (16441, 41), (17017, 7), (32761, 181), (33017, 137), (33273, 3), (36025, 5), (47545, 5), (49145, 5), (69625, 5), (71417, 17)],
  [],
  [(123, 3), (187, 11), (507, 3), (763, 7), (1083, 3), (2107, 7), (3003, 3), (3963, 3), (4347, 3), (5947, 19), (7803, 3), (8251, 37), (8571, 3), (8635, 5), (11707, 23), (15867, 3), (16443, 3), (16507, 17), (17531, 47), (22011, 3), (32763, 3), (33723, 3), (33787, 13), (35131, 19), (36027, 3), (36731, 23), (47547, 3), (47611, 47), (62331, 3), (65787, 3), (67323, 3), (67387, 79), (69051, 3), (70203, 3), (72187, 37), (73147, 193), (93243, 3)],
  [],
  [(253, 11), (381, 3), (765, 3), (1981, 7), (2173, 41), (2301, 3), (3901, 47), (4221, 3), (4285, 5), (8253, 3), (8381, 17), (8765, 5), (11005, 5), (12285, 3), (16893, 3), (18365, 5), (23805, 3), (31165, 5), (32893, 7), (33661, 41), (36093, 3), (62461, 7), (66045, 3), (67581, 3), (68605, 5), (69373, 173), (73341, 3), (73533, 3), (93501, 3), (97533, 3), (97981, 13)],
  [],
  [(63, 3), (255, 3), (511, 7), (575, 5), (703, 19), (767, 13), (1023, 3), (1407, 3), (1535, 5), (1983, 3), (2047, 23), (2175, 3), (2303, 7), (2751, 3), (2815, 5), (3007, 31), (3071, 37), (3903, 3), (4095, 3), (4223, 41), (4287, 3), (4351, 19), (4543, 7), (4607, 17), (5631, 3), (5951, 11), (6015, 3), (7807, 37), (7935, 3), (8127, 3), (8255, 5), (8383, 83), (8575, 5), (8703, 3), (9023, 7), (9087, 3), (9215, 5), (11007, 3), (11263, 7), (11711, 7), (12031, 53), (12223, 17), (12287, 11), (15615, 3), (15871, 59), (16255, 5), (16383, 3), (16511, 11), (16767, 3), (16895, 5), (17151, 3), (17343, 3), (17407, 13), (17855, 5), (17983, 7), (18111, 3), (18175, 5), (18431, 7), (22015, 5), (22527, 3), (23423, 59), (23807, 7), (24063, 3), (24383, 37), (24447, 3), (24511, 127), (24575, 5), (31167, 3), (31743, 3), (32511, 3), (32767, 7), (32895, 3), (33087, 3), (33471, 3), (33535, 5), (33663, 3), (33727, 29), (34623, 3), (34815, 3), (35135, 5), (35647, 43), (35711, 13), (35967, 3), (36031, 137), (36095, 5), (36223, 11), (36351, 3), (36863, 191), (44031, 3), (45055, 5), (46847, 79), (47551, 7), (47615, 5), (48063, 3), (48127, 17), (48703, 113), (48895, 5), (49023, 3), (49151, 23), (62335, 5), (62463, 3), (63423, 3), (65023, 7), (65535, 3), (65791, 11), (66111, 3), (66175, 5), (66367, 7), (67071, 3), (67263, 3), (67327, 13), (67455, 3), (67583, 19), (68607, 3), (69375, 3), (69567, 3), (69631, 179), (71295, 3), (71423, 11), (71871, 3), (71935, 5), (72063, 3), (72191, 7), (72447, 3), (72703, 23), (73151, 13), (73343, 71), (73535, 5), (73663, 19), (88063, 83), (89407, 29), (90111, 3), (93247, 7), (93695, 5), (95103, 3), (95167, 59), (96127, 97), (96255, 3), (97407, 3), (97471, 11), (97535, 5), (97791, 3), (97983, 3), (98303, 197)]
]

def compositeOK (p : ℕ) : Bool := (compositeBuckets.getD (p % 64) []).any fun row =>
  decide (row.1 = p ∧ 2 ≤ row.2 ∧ row.2 < p ∧ row.2 ∣ p)

theorem checkedComposite {p : ℕ} (cert : compositeOK p = true) : ¬ p.Prime := by
  obtain ⟨⟨q, d⟩, _, h⟩ := List.any_eq_true.mp cert
  have checks : q = p ∧ 2 ≤ d ∧ d < p ∧ d ∣ p := of_decide_eq_true h
  exact Nat.not_prime_of_dvd_of_lt checks.2.2.2 checks.2.1 checks.2.2.1

def checkParent (state : ChildData) (a b : ℕ) : Bool :=
  let parent := state.parent a b
  if parent.numericOK then
    compositeOK parent.prime || allRows.any (fun row => parent.sameProfile row)
  else true

def checkShifts (state : ChildData) : Bool :=
  (List.range 16).all fun i => ([0, 1, 2] : List ℕ).all fun j => checkParent state (i + 1) j

def checkChildProfiles : List RootRow → ChildData → Bool
  | [], state => checkShifts state
  | row :: rest, state =>
    checkChildProfiles rest state &&
      if state.accepts row then checkChildProfiles rest (state.add row) else true

inductive ChildProfile : List RootRow → ChildData → ChildData → Prop where
  | complete {state} : ChildProfile [] state state
  | skip {row rest state result} (next : ChildProfile rest state result) : ChildProfile (row :: rest) state result
  | takeRow {row rest state result} (accepted : state.accepts row = true)
      (next : ChildProfile rest (state.add row) result) : ChildProfile (row :: rest) state result

theorem profileChecksShifts {rows start state} (selected : ChildProfile rows start state)
    (cert : checkChildProfiles rows start = true) : checkShifts state = true := by
  induction selected with
  | complete => exact cert
  | skip next ih => exact ih (Bool.and_eq_true_iff.mp cert).1
  | takeRow accepted next ih =>
    have chosen := (Bool.and_eq_true_iff.mp cert).2
    simp only [accepted, ↓reduceIte] at chosen
    exact ih chosen

theorem oneParentCovered {state : ChildData} {a b : ℕ} (lo : 1 ≤ a) (hi : a ≤ 16) (hb : b ≤ 2)
    (valid : (state.parent a b).valid) (checked : checkShifts state = true) :
    ∃ row ∈ allRows, (state.parent a b).sameProfile row = true := by
  have ia : a - 1 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have ib : b ∈ ([0, 1, 2] : List ℕ) := by simp; omega
  have passes := (List.all_eq_true.mp ((List.all_eq_true.mp checked) (a - 1) ia)) b ib
  rw [show a - 1 + 1 = a by omega] at passes
  rw [checkParent, if_pos valid.1] at passes
  have results := Bool.or_eq_true_iff.mp passes
  rcases results with composite | matched
  · exact (checkedComposite composite valid.2).elim
  · exact List.any_eq_true.mp matched

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
theorem rootCoverageChecked : checkChildProfiles allRows ChildData.empty = true := by decide

theorem parentCovered {state : ChildData} {a b : ℕ} (chosen : ChildProfile allRows ChildData.empty state)
    (lo : 1 ≤ a) (hi : a ≤ 16) (hb : b ≤ 2) (valid : (state.parent a b).valid) :
    ∃ row ∈ allRows, (state.parent a b).sameProfile row = true :=
  oneParentCovered lo hi hb valid (profileChecksShifts chosen rootCoverageChecked)


def ChildData.extend (state : ChildData) (rows : List RootRow) : ChildData :=
  rows.foldl ChildData.add state

theorem ChildData.extendPrime (state : ChildData) (rows : List RootRow) :
    (state.extend rows).primeProduct = state.primeProduct * (rows.map RootRow.prime).prod := by
  induction rows generalizing state with
  | nil => simp [ChildData.extend]
  | cons row rest ih =>
    change ((state.add row).extend rest).primeProduct = _
    rw [ih]
    simp [ChildData.add, Nat.mul_assoc]

theorem ChildData.extendNumerator (state : ChildData) (rows : List RootRow) :
    (state.extend rows).numeratorProduct = state.numeratorProduct * (rows.map RootRow.numerator).prod := by
  induction rows generalizing state with
  | nil => simp [ChildData.extend]
  | cons row rest ih =>
    change ((state.add row).extend rest).numeratorProduct = _
    rw [ih]
    simp [ChildData.add, Nat.mul_assoc]

theorem ChildData.extendCost (state : ChildData) (rows : List RootRow) :
    (state.extend rows).cost = state.cost + (rows.map RootRow.cost).sum := by
  induction rows generalizing state with
  | nil => simp [ChildData.extend]
  | cons row rest ih =>
    change ((state.add row).extend rest).cost = _
    rw [ih]
    simp [ChildData.add, Nat.add_assoc]

theorem ChildData.extendLeaves (state : ChildData) (rows : List RootRow) :
    (state.extend rows).leaves = state.leaves ++ rows.flatMap RootRow.leaves := by
  induction rows generalizing state with
  | nil => simp [ChildData.extend]
  | cons row rest ih =>
    change ((state.add row).extend rest).leaves = _
    rw [ih]
    simp [ChildData.add, List.append_assoc]

private theorem positiveProduct (L : List ℕ) (h : ∀ n ∈ L, 0 < n) : 0 < L.prod := by
  induction L with
  | nil => decide
  | cons n tail ih =>
    exact Nat.mul_pos (h n List.mem_cons_self)
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem childProfileOfSublist {chosen options : List RootRow} (pick : chosen.Sublist options)
    (start : ChildData) (ppos : ∀ row ∈ chosen, 0 < row.prime)
    (products : 2 * (start.extend chosen).primeProduct ≤ 100001)
    (budget : (start.extend chosen).cost ≤ 2)
    (disjoint : (start.extend chosen).leaves.Nodup) :
    ChildProfile options start (start.extend chosen) := by
  induction pick generalizing start with
  | slnil => exact .complete
  | cons row step ih => exact .skip (ih start ppos products budget disjoint)
  | @cons_cons chosen options row step ih =>
    have tailPos (r : RootRow) (hr : r ∈ chosen) : 0 < r.prime := ppos r (List.mem_cons_of_mem _ hr)
    change 2 * ((start.add row).extend chosen).primeProduct ≤ 100001 at products
    change ((start.add row).extend chosen).cost ≤ 2 at budget
    change ((start.add row).extend chosen).leaves.Nodup at disjoint
    refine .takeRow ?_ (ih (start.add row) tailPos products budget disjoint)
    have numPos : 0 < (chosen.map RootRow.prime).prod :=
      positiveProduct _ (by
        intro r hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact tailPos q hq)
    have prodSmall := Nat.le_mul_of_pos_right (start.add row).primeProduct numPos
    have currentProd := (Nat.mul_le_mul_left 2 prodSmall).trans (by simpa [ChildData.extendPrime] using products)
    have hprod : 2 * start.primeProduct * row.prime ≤ 100001 := by
      simpa [ChildData.add, Nat.mul_assoc] using currentProd
    have hcost : start.cost + row.cost ≤ 2 := by
      rw [ChildData.extendCost] at budget
      change start.cost + row.cost + (chosen.map RootRow.cost).sum ≤ 2 at budget
      omega
    have separate : (start.leaves ++ row.leaves).Nodup := by
      rw [ChildData.extendLeaves] at disjoint
      exact (List.nodup_append.mp disjoint).1
    have noReuse : ∀ l ∈ row.leaves, l ∉ start.leaves := by
      intro l hl old
      exact (List.nodup_append.mp separate).2.2 l old l hl rfl
    simpa [ChildData.accepts, hprod, hcost, List.all_eq_true] using noReuse

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rowPrimeKeysNodup : (allRows.map RootRow.prime).Nodup := by decide

def rootMetadata (row : RootRow) : Bool :=
  decide (11 ≤ row.prime ∧ row.prime ≤ 100000 ∧ row.prime ≤ row.numerator ∧ row.cost ≤ 2 ∧
    row.leaves.Nodup ∧ row.leaves ≠ []) &&
    row.leaves.all startingLeaves.contains

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rowsMetadataChecked : allRows.all rootMetadata = true := by decide

theorem rowMetadata {row : RootRow} (mem : row ∈ allRows) :
    (11 ≤ row.prime ∧ row.prime ≤ 100000 ∧ row.prime ≤ row.numerator ∧ row.cost ≤ 2 ∧
      row.leaves.Nodup ∧ row.leaves ≠ []) ∧
    ∀ p ∈ row.leaves, p ∈ startingLeaves := by
  have checks := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp rowsMetadataChecked) row mem)
  refine ⟨of_decide_eq_true checks.1, ?_⟩
  intro p hp
  exact List.contains_iff_mem.mp ((List.all_eq_true.mp checks.2) p hp)

theorem sameProfileFields {a b : RootRow} (h : a.sameProfile b = true) :
    a.prime = b.prime ∧ a.cost = b.cost ∧ a.numerator = b.numerator ∧
    ∀ p : ℕ, p ∈ a.leaves ↔ p ∈ b.leaves := by
  simp only [RootRow.sameProfile, Bool.and_eq_true_iff, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, and_assoc] at h
  obtain ⟨prime, cost, weight, ab, ba⟩ := h
  exact ⟨prime, cost, weight, fun p => ⟨ab p, ba p⟩⟩


end FermatFastPrefix

end

section

open scoped BigOperators

namespace FermatFastPrefix

def selectedRows (S : Finset ℕ) : List RootRow := allRows.filter fun row => decide (row.prime ∈ S)

theorem memSelectedRows {S : Finset ℕ} {row : RootRow} :
    row ∈ selectedRows S ↔ row ∈ allRows ∧ row.prime ∈ S := by simp [selectedRows]

theorem selectedRowsSublist (S : Finset ℕ) : (selectedRows S).Sublist allRows := List.filter_sublist

theorem selectedRowsKeysNodup (S : Finset ℕ) : ((selectedRows S).map RootRow.prime).Nodup :=
  rowPrimeKeysNodup.sublist ((selectedRowsSublist S).map RootRow.prime)

theorem selectedRowsProperty {S : Finset ℕ} {P : RootRow → Prop}
    (covered : ∀ q ∈ S, ∃ row ∈ allRows, row.prime = q ∧ P row) :
    ∀ row ∈ selectedRows S, P row := by
  intro row hr
  obtain ⟨mem, key⟩ := memSelectedRows.mp hr
  obtain ⟨witness, hw, same, property⟩ := covered row.prime key
  have eq := List.inj_on_of_nodup_map rowPrimeKeysNodup hw mem same
  exact eq ▸ property

theorem selectedRowsKeys (S : Finset ℕ)
    (covered : ∀ q ∈ S, ∃ row ∈ allRows, row.prime = q) :
    ((selectedRows S).map RootRow.prime).toFinset = S := by
  ext q
  simp only [List.mem_toFinset, List.mem_map, memSelectedRows]
  constructor
  · rintro ⟨row, ⟨_, hq⟩, rfl⟩
    exact hq
  · intro hq
    obtain ⟨r, hr, e⟩ := covered q hq
    exact ⟨r, ⟨hr, e.symm ▸ hq⟩, e⟩

theorem selectedRowsProduct {M : Type*} [CommMonoid M] (S : Finset ℕ)
    (covered : ∀ q ∈ S, ∃ row ∈ allRows, row.prime = q) {f : RootRow → M} {g : ℕ → M}
    (agrees : ∀ row ∈ selectedRows S, f row = g row.prime) :
    ((selectedRows S).map f).prod = ∏ q ∈ S, g q := calc
  _ = (((selectedRows S).map RootRow.prime).map g).prod :=
    congrArg List.prod ((List.map_congr_left agrees).trans (by simp [List.map_map, Function.comp_def]))
  _ = ∏ q ∈ ((selectedRows S).map RootRow.prime).toFinset, g q :=
    (List.prod_toFinset _ (selectedRowsKeysNodup S)).symm
  _ = _ := by rw [selectedRowsKeys S covered]

theorem selectedRowsSum {M : Type*} [AddCommMonoid M] (S : Finset ℕ)
    (covered : ∀ q ∈ S, ∃ row ∈ allRows, row.prime = q) {f : RootRow → M} {g : ℕ → M}
    (agrees : ∀ row ∈ selectedRows S, f row = g row.prime) :
    ((selectedRows S).map f).sum = ∑ q ∈ S, g q := calc
  _ = (((selectedRows S).map RootRow.prime).map g).sum :=
    congrArg List.sum ((List.map_congr_left agrees).trans (by simp [List.map_map, Function.comp_def]))
  _ = ∑ q ∈ ((selectedRows S).map RootRow.prime).toFinset, g q :=
    (List.sum_toFinset _ (selectedRowsKeysNodup S)).symm
  _ = _ := by rw [selectedRowsKeys S covered]

theorem selectedRowsLeavesNodup {S : Finset ℕ}
    (separated : ∀ a ∈ selectedRows S, ∀ b ∈ selectedRows S,
      a.prime ≠ b.prime → a.leaves.Disjoint b.leaves) :
    ((selectedRows S).flatMap RootRow.leaves).Nodup := by
  have rowPairs : (selectedRows S).Pairwise (fun a b => a.prime ≠ b.prime) :=
    List.pairwise_map.mp (selectedRowsKeysNodup S)
  apply List.nodup_flatMap.mpr
  refine ⟨fun row hr => (rowMetadata (memSelectedRows.mp hr).1).1.2.2.2.2.1, ?_⟩
  exact rowPairs.imp_of_mem fun ha hb distinct => separated _ ha _ hb distinct

theorem selectedRowsLeafMem (S : Finset ℕ) (leaves : ℕ → Finset ℕ)
    (covered : ∀ q ∈ S, ∃ row ∈ allRows, row.prime = q)
    (agrees : ∀ row ∈ selectedRows S, ∀ p : ℕ, p ∈ row.leaves ↔ p ∈ leaves row.prime) (p : ℕ) :
    p ∈ (selectedRows S).flatMap RootRow.leaves ↔ p ∈ S.biUnion leaves := by
  rw [List.mem_flatMap, Finset.mem_biUnion]
  constructor
  · rintro ⟨row, hm, hp⟩
    exact ⟨row.prime, (memSelectedRows.mp hm).2, (agrees row hm p).mp hp⟩
  · rintro ⟨q, hq, hp⟩
    obtain ⟨row, hr, e⟩ := covered q hq
    have hm : row ∈ selectedRows S := memSelectedRows.mpr ⟨hr, e.symm ▸ hq⟩
    exact ⟨row, hm, (agrees row hm p).mpr (e.symm ▸ hp)⟩

theorem selectedRowsLeavesNonempty {S : Finset ℕ}
    (covered : ∀ q ∈ S, ∃ row ∈ allRows, row.prime = q) (ne : S.Nonempty) :
    (selectedRows S).flatMap RootRow.leaves ≠ [] := by
  obtain ⟨q, hq⟩ := ne
  obtain ⟨row, hr, e⟩ := covered q hq
  have hm : row ∈ selectedRows S := memSelectedRows.mpr ⟨hr, e.symm ▸ hq⟩
  obtain ⟨leaf, hl⟩ := List.exists_mem_of_ne_nil _ (rowMetadata hr).1.2.2.2.2.2
  have hin : leaf ∈ (selectedRows S).flatMap RootRow.leaves := List.mem_flatMap.mpr ⟨row, hm, hl⟩
  intro eq
  simp [eq] at hin

def selectedState (S : Finset ℕ) : ChildData := ChildData.empty.extend (selectedRows S)

theorem selectedStatePrime (S : Finset ℕ)
    (covered : ∀ q ∈ S, ∃ row ∈ allRows, row.prime = q) :
    (selectedState S).primeProduct = ∏ q ∈ S, q := by
  change (ChildData.empty.extend (selectedRows S)).primeProduct = _
  rw [ChildData.extendPrime]
  simpa [ChildData.empty] using selectedRowsProduct S covered (f := RootRow.prime) (g := id) (fun _ _ => rfl)

theorem selectedStateNumerator (S : Finset ℕ)
    (covered : ∀ q ∈ S, ∃ row ∈ allRows, row.prime = q) (num : ℕ → ℕ)
    (agrees : ∀ row ∈ selectedRows S, row.numerator = num row.prime) :
    (selectedState S).numeratorProduct = ∏ q ∈ S, num q := by
  change (ChildData.empty.extend (selectedRows S)).numeratorProduct = _
  rw [ChildData.extendNumerator]
  simpa [ChildData.empty] using selectedRowsProduct S covered agrees

theorem selectedStateCost (S : Finset ℕ)
    (covered : ∀ q ∈ S, ∃ row ∈ allRows, row.prime = q) (cost : ℕ → ℕ)
    (agrees : ∀ row ∈ selectedRows S, row.cost = cost row.prime) :
    (selectedState S).cost = ∑ q ∈ S, cost q := by
  change (ChildData.empty.extend (selectedRows S)).cost = _
  rw [ChildData.extendCost]
  simpa [ChildData.empty] using selectedRowsSum S covered agrees

theorem selectedStateLeaves (S : Finset ℕ) : (selectedState S).leaves = (selectedRows S).flatMap RootRow.leaves := by
  change (ChildData.empty.extend (selectedRows S)).leaves = _
  simp only [ChildData.extendLeaves, ChildData.empty, List.nil_append]

theorem selectedStateProfile (S : Finset ℕ)
    (prod : 2 * (selectedState S).primeProduct ≤ 100001) (budget : (selectedState S).cost ≤ 2)
    (separated : ∀ a ∈ selectedRows S, ∀ b ∈ selectedRows S,
      a.prime ≠ b.prime → a.leaves.Disjoint b.leaves) :
    ChildProfile allRows ChildData.empty (selectedState S) := by
  refine childProfileOfSublist (selectedRowsSublist S) _ ?_ prod budget ?_
  · intro row hh
    exact (by decide : 0 < 11).trans_le (rowMetadata (memSelectedRows.mp hh).1).1.1
  · change (selectedState S).leaves.Nodup
    rw [selectedStateLeaves]
    exact selectedRowsLeavesNodup separated


end FermatFastPrefix

end

section

namespace FermatFastPrefix

def RootGroup.commonLeaf (group : RootGroup) : ℕ :=
  ((group.rows.head?).bind (fun row => row.leaves.head?)).getD 0

theorem commonLeafKeys : rootOptions.map RootGroup.commonLeaf = startingLeaves := by decide

private theorem groupLeavesChecked : rootOptions.all (fun group =>
    group.rows.all (fun row => row.leaves.contains group.commonLeaf)) = true := by decide

theorem groupCommonLeaf {group : RootGroup} (groupMem : group ∈ rootOptions)
    {row : RootRow} (rowMem : row ∈ group.rows) : group.commonLeaf ∈ row.leaves :=
  List.contains_iff_mem.mp ((List.all_eq_true.mp ((List.all_eq_true.mp groupLeavesChecked) group groupMem)) row rowMem)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem allGroupPrimeKeysNodup :
    (rootOptions.flatMap (fun group => group.rows.map RootRow.prime)).Nodup := by decide

theorem groupPrimeKeysDisjoint : rootOptions.Pairwise (fun g h =>
    ∀ r ∈ g.rows, ∀ s ∈ h.rows, r.prime ≠ s.prime) := by
  have disj := (List.nodup_flatMap.mp allGroupPrimeKeysNodup).2
  refine disj.imp (fun {g h} separated r hr s hs ne => ?_)
  apply separated (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact List.mem_map.mpr ⟨s, hs, ne.symm⟩


end FermatFastPrefix

end

section

open FermatFastPrefix

namespace FermatProfileBridge

inductive MatchedRows : List RootGroup → List RootRow → Prop where
  | empty : MatchedRows [] []
  | skip {group groups selected} (rest : MatchedRows groups selected) :
      MatchedRows (group :: groups) selected
  | takeRow {group groups row selected} (belongs : row ∈ group.rows)
      (rest : MatchedRows groups selected) : MatchedRows (group :: groups) (row :: selected)

theorem matchFilterMap (groups : List RootGroup) (pick : RootGroup → Option RootRow)
    (belongs : ∀ group ∈ groups, ∀ row, pick group = some row → row ∈ group.rows) :
    MatchedRows groups (groups.filterMap pick) := by
  induction groups with
  | nil => exact .empty
  | cons group groups ih =>
    have rest := ih (fun g hg row h => belongs g (List.mem_cons_of_mem _ hg) row h)
    cases selected : pick group with
    | none => simpa only [List.filterMap_cons, selected] using MatchedRows.skip (group := group) rest
    | some row =>
      have member := belongs group (by simp) row selected
      simpa only [List.filterMap_cons, selected] using MatchedRows.takeRow member rest

theorem orderMatchedRows (groups : List RootGroup) (rows : List RootRow)
    (nodup : rows.Nodup)
    (coverage : ∀ row ∈ rows, ∃ group ∈ groups, row ∈ group.rows)
    (common : ∀ group ∈ groups, ∃ leaf, ∀ row ∈ group.rows, leaf ∈ row.leaves)
    (disjoint : ∀ a ∈ rows, ∀ b ∈ rows, a ≠ b → ∀ leaf ∈ a.leaves, leaf ∉ b.leaves) :
    ∃ ordered, MatchedRows groups ordered ∧ ordered.Perm rows := by
  classical
  induction groups generalizing rows with
  | nil =>
    have emptyRows : rows = [] := by
      cases rows with
      | nil => rfl
      | cons row tail =>
        obtain ⟨g, hg, _⟩ := coverage row (by simp)
        simp at hg
    rw [emptyRows]
    exact ⟨[], .empty, .refl _⟩
  | cons group groups ih =>
    have commonRest : ∀ g ∈ groups, ∃ leaf, ∀ row ∈ g.rows, leaf ∈ row.leaves :=
      fun g hg => common g (List.mem_cons_of_mem _ hg)
    by_cases chosen : ∃ row ∈ rows, row ∈ group.rows
    · obtain ⟨row, hrow, hgroup⟩ := chosen
      obtain ⟨leaf, hleaf⟩ := common group (by simp)
      have erased : rows.Perm (row :: rows.erase row) := List.perm_cons_erase hrow
      obtain ⟨notAgain, nodupRest⟩ := List.nodup_cons.mp (erased.nodup_iff.mp nodup)
      have coverageRest : ∀ x ∈ rows.erase row, ∃ g ∈ groups, x ∈ g.rows := by
        intro x hx
        have oldX := List.mem_of_mem_erase hx
        obtain ⟨g, hg, hxg⟩ := coverage x oldX
        rcases List.mem_cons.mp hg with rfl | hg
        · have distinct : row ≠ x := fun h => notAgain (h ▸ hx)
          exact (disjoint row hrow x oldX distinct leaf (hleaf row hgroup) (hleaf x hxg)).elim
        · exact ⟨g, hg, hxg⟩
      have disjointRest : ∀ a ∈ rows.erase row, ∀ b ∈ rows.erase row,
          a ≠ b → ∀ leaf ∈ a.leaves, leaf ∉ b.leaves := by
        intro a ha b hb hne
        exact disjoint a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hne
      obtain ⟨rs, matched, permutation⟩ := ih _ nodupRest coverageRest commonRest disjointRest
      exact ⟨row :: rs, .takeRow hgroup matched, (permutation.cons row).trans erased.symm⟩
    · have coverageRest : ∀ x ∈ rows, ∃ g ∈ groups, x ∈ g.rows := by
        intro x hx
        obtain ⟨g, hg, hxg⟩ := coverage x hx
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (chosen ⟨x, hx, hxg⟩).elim
        · exact ⟨g, hg, hxg⟩
      obtain ⟨rs, matched, permutation⟩ := ih _ nodup coverageRest commonRest disjoint
      exact ⟨rs, .skip matched, permutation⟩

theorem selectedSublist (table : List RootRow) (distinct : (table.map RootRow.prime).Nodup)
    (S : Finset ℕ) (row : ℕ → RootRow)
    (listed : ∀ p ∈ S, row p ∈ table) (key : ∀ p ∈ S, (row p).prime = p) :
    ∃ sorted : List RootRow, sorted.Sublist table ∧ sorted.Perm (S.toList.map row) := by
  classical
  let sorted := table.filter (fun r => decide (r.prime ∈ S))
  have tableDistinct : table.Nodup := List.Nodup.of_map RootRow.prime distinct
  have keyInj := (List.nodup_map_iff_inj_on tableDistinct).mp distinct
  have sub : sorted.Sublist table := List.filter_sublist
  have ids : ((S.toList.map row).map RootRow.prime) = S.toList := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id S.toList]
    apply List.map_congr_left
    intro p hp
    exact key p (by simpa using hp)
  have selectedDistinct : (S.toList.map row).Nodup := by
    apply List.Nodup.of_map RootRow.prime
    rw [ids]
    exact S.nodup_toList
  refine ⟨sorted, sub, (List.perm_ext_iff_of_nodup (tableDistinct.sublist sub) selectedDistinct).2 ?_⟩
  intro r
  constructor
  · intro hr
    obtain ⟨hrow, htest⟩ := List.mem_filter.mp hr
    have hkey : r.prime ∈ S := of_decide_eq_true htest
    exact List.mem_map.mpr ⟨r.prime, by simpa using hkey,
      keyInj _ (listed _ hkey) _ hrow (key _ hkey)⟩
  · intro hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have member : p ∈ S := by simpa using hp
    exact List.mem_filter.mpr ⟨listed p member, by simp [key p member, member]⟩

private theorem runningLeFinal (rows : List RootRow) (weight : Ratio)
    (one : ∀ row ∈ rows, 1 ≤ row.ratio.value) :
    weight.value ≤ (rows.foldl (fun u row => u.mul row.ratio) weight).value := by
  induction rows generalizing weight with
  | nil => simp
  | cons row rows ih =>
    have first : weight.value ≤ (weight.mul row.ratio).value := by
      rw [Ratio.value_mul]
      exact le_mul_of_one_le_right weight.value_nonneg (one row (by simp))
    exact first.trans (ih _ (fun r hr => one r (List.mem_cons_of_mem _ hr)))

theorem foldValue (rows : List RootRow) (weight : Ratio) :
    (rows.foldl (fun u row => u.mul row.ratio) weight).value =
      weight.value * (rows.map (fun row => row.ratio.value)).prod := by
  induction rows generalizing weight with
  | nil => simp
  | cons row rows ih =>
    simp [List.foldl_cons, ih, Ratio.value_mul, mul_assoc]

theorem profileOfMatchedRows {groups : List RootGroup} {rows : List RootRow}
    (matched : MatchedRows groups rows) (available : List ℕ) (budget : ℕ) (weight : Ratio)
    (costs : (rows.map RootRow.cost).sum ≤ budget)
    (leaves : ∀ row ∈ rows, ∀ leaf ∈ row.leaves, leaf ∈ available)
    (disjoint : rows.Pairwise (fun a b => ∀ leaf ∈ b.leaves, leaf ∉ a.leaves))
    (one : ∀ row ∈ rows, 1 ≤ row.ratio.value)
    (total : (rows.foldl (fun u row => u.mul row.ratio) weight).value ≤ cap.value) :
    Profile groups available budget weight (rows.foldl (fun u row => u.mul row.ratio) weight) := by
  induction matched generalizing available budget weight with
  | empty => exact .complete
  | skip _ ih => exact .skip (ih available budget weight costs leaves disjoint one total)
  | @takeRow group groups row rows member matched ih =>
    have leCost : row.cost ≤ budget := by simp at costs; omega
    have rowLeaves : row.leaves.all (fun leaf => available.contains leaf) = true := by
      apply List.all_eq_true.mpr
      intro leaf hleaf
      simpa using leaves row (by simp) leaf hleaf
    have restOne : ∀ r ∈ rows, 1 ≤ r.ratio.value := fun r hr => one r (List.mem_cons_of_mem _ hr)
    have within : (weight.mul row.ratio).value ≤ cap.value :=
      (runningLeFinal rows (weight.mul row.ratio) restOne).trans total
    have eligible : row.eligible available budget weight = true := by
      have costCheck : decide (row.cost ≤ budget) = true := by simp [leCost]
      simp only [RootRow.eligible, rowLeaves, costCheck, (Ratio.atMost_iff _ _).mpr within, Bool.true_and]
    have restLeaves : ∀ r ∈ rows, ∀ leaf ∈ r.leaves,
        leaf ∈ available.filter (fun x => !(row.leaves.contains x)) := by
      intro r hr leaf hleaf
      apply List.mem_filter.mpr
      refine ⟨leaves r (List.mem_cons_of_mem _ hr) leaf hleaf, ?_⟩
      have hn := (List.pairwise_cons.mp disjoint).1 r hr leaf hleaf
      simpa using hn
    refine Profile.takeRow member leCost eligible ?_
    exact ih _ _ _ (by simp at costs; omega) restLeaves
      (List.pairwise_cons.mp disjoint).2 restOne total

private theorem pairwiseFromDisjoint (rows : List RootRow) (distinct : rows.Nodup)
    (disjoint : ∀ a ∈ rows, ∀ b ∈ rows, a ≠ b → ∀ leaf ∈ a.leaves, leaf ∉ b.leaves) :
    rows.Pairwise (fun a b => ∀ leaf ∈ b.leaves, leaf ∉ a.leaves) := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    obtain ⟨notIn, restDistinct⟩ := List.nodup_cons.mp distinct
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb leaf hleaf
      exact disjoint b (List.mem_cons_of_mem _ hb) a (by simp) (fun h => notIn (h ▸ hb)) leaf hleaf
    · exact ih restDistinct fun b hb c hc hne =>
        disjoint b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hne

theorem boundedSelectedRows (rows : List RootRow) (distinct : rows.Nodup)
    (coverage : ∀ row ∈ rows, ∃ group ∈ rootOptions, row ∈ group.rows)
    (common : ∀ group ∈ rootOptions, ∃ leaf, ∀ row ∈ group.rows, leaf ∈ row.leaves)
    (leaves : ∀ row ∈ rows, ∀ leaf ∈ row.leaves, leaf ∈ startingLeaves)
    (disjoint : ∀ a ∈ rows, ∀ b ∈ rows, a ≠ b → ∀ leaf ∈ a.leaves, leaf ∉ b.leaves)
    (costs : (rows.map RootRow.cost).sum ≤ 2)
    (one : ∀ row ∈ rows, 1 ≤ row.ratio.value)
    (total : (rows.map (fun row => row.ratio.value)).prod ≤ (1125001 : ℚ) / 1000000) :
    (rows.map (fun row => row.ratio.value)).prod ≤ (703 : ℚ) / 625 := by
  obtain ⟨ordered, matched, permutation⟩ := orderMatchedRows rootOptions rows distinct coverage common disjoint
  have orderedCosts : (ordered.map RootRow.cost).sum ≤ 2 := by
    rw [(permutation.map RootRow.cost).sum_eq]
    exact costs
  have orderedDisjoint := pairwiseFromDisjoint ordered (permutation.nodup_iff.mpr distinct)
    (fun a ha b hb hne => disjoint a (permutation.mem_iff.mp ha) b (permutation.mem_iff.mp hb) hne)
  have orderedTotal : (ordered.foldl (fun u row => u.mul row.ratio) unitRatio).value ≤ cap.value := by
    rw [foldValue, unitRatio_value, one_mul, (permutation.map (fun row => row.ratio.value)).prod_eq]
    exact total
  have profile := profileOfMatchedRows matched startingLeaves 2 unitRatio orderedCosts
    (fun row hr => leaves row (permutation.mem_iff.mp hr)) orderedDisjoint
    (fun row hr => one row (permutation.mem_iff.mp hr)) orderedTotal
  have result := prefixProfileBound profile
  rw [foldValue, unitRatio_value, one_mul, (permutation.map (fun row => row.ratio.value)).prod_eq] at result
  exact result

end FermatProfileBridge

end

section

open scoped BigOperators

namespace FermatWeightArithmetic

theorem inverseProducts (V : Finset ℕ) (positive : ∀ r ∈ V, 0 < r) :
    (∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1)) *
      (∏ r ∈ V, ((r : ℚ) + 1) / (r : ℚ)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro r hr
  have hpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast positive r hr
  have hsum : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  field_simp [ne_of_gt hpos, ne_of_gt hsum]

theorem abundanceCap (V : Finset ℕ) (positive : ∀ r ∈ V, 0 < r)
    (bound : (1000000 : ℚ) / 1125001 ≤ ∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1)) :
    (∏ r ∈ V, ((r : ℚ) + 1) / (r : ℚ)) ≤ 1125001 / 1000000 := by
  have nonneg : 0 ≤ ∏ r ∈ V, ((r : ℚ) + 1) / (r : ℚ) :=
    Finset.prod_nonneg fun r _ => by positivity
  have h := mul_le_mul_of_nonneg_right bound nonneg
  rw [inverseProducts V positive] at h
  linarith

theorem reciprocalGap (V : Finset ℕ) (positive : ∀ r ∈ V, 0 < r)
    (bound : (∏ r ∈ V, ((r : ℚ) + 1) / (r : ℚ)) ≤ 703 / 625) :
    (625 : ℚ) / 703 ≤ ∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1) := by
  have nonneg : 0 ≤ ∏ r ∈ V, (r : ℚ) / ((r : ℚ) + 1) :=
    Finset.prod_nonneg fun r _ => by positivity
  have h := mul_le_mul_of_nonneg_left bound nonneg
  rw [inverseProducts V positive] at h
  linarith

theorem seedWeight {p a b : ℕ} {V : Finset ℕ} (hp : 0 < p)
    (positive : ∀ r ∈ V, 0 < r)
    (balance : p * (∏ r ∈ V, (r + 1)) = 2 ^ a * 3 ^ b * (∏ r ∈ V, r)) :
    (∏ r ∈ V, ((r : ℚ) + 1) / (r : ℚ)) = ((2 ^ a * 3 ^ b : ℕ) : ℚ) / (p : ℚ) := by
  have hden : 0 < ∏ r ∈ V, r := Finset.prod_pos positive
  have denom : (0 : ℚ) < ((∏ r ∈ V, r : ℕ) : ℚ) := by exact_mod_cast hden
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hratio : (∏ r ∈ V, ((r : ℚ) + 1) / (r : ℚ)) =
      ((∏ r ∈ V, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ V, r : ℕ) : ℚ) := by
    simp [Finset.prod_div_distrib, Nat.cast_prod]
  rw [hratio, div_eq_div_iff (ne_of_gt denom) (ne_of_gt hpQ)]
  exact_mod_cast (mul_comm _ p).trans balance

end FermatWeightArithmetic

end

section

open scoped BigOperators
open FermatForest FermatFastPrefix

namespace FermatNodeCoverage

def cost (p : ℕ) : ℕ := FermatPrefixLedger.supply (closure p) 3

def numerator (p : ℕ) : ℕ := 2 ^ FermatPrefixLedger.supply (closure p) 2 * 3 ^ cost p

def Matches (r : RootRow) (p : ℕ) : Prop :=
  r.prime = p ∧ r.cost = cost p ∧ r.numerator = numerator p ∧
    ∀ q, q ∈ r.leaves ↔ q ∈ leaves p

theorem supply_children {W : Finset ℕ}
    (pr : ∀ q ∈ W, q.Prime ∧ 3 < q) (closed : ∀ q ∈ W, ∀ r, Child q r → r ∈ W)
    (unique : ∀ r ∈ W, ∀ i ∈ W, ∀ j ∈ W, Child i r → Child j r → i = j)
    {p : ℕ} (hp : p ∈ W) (d : ℕ) :
    FermatPrefixLedger.supply (closure p) d =
      (p + 1).factorization d + ∑ q ∈ children p, FermatPrefixLedger.supply (closure q) d := by
  unfold FermatPrefixLedger.supply
  rw [closure_unfold (pr p hp).1 (pr p hp).2,
    Finset.sum_insert (root_not_in_child_closures pr closed hp),
    Finset.sum_biUnion (child_closures_pairwise pr closed unique hp)]

theorem numerator_children {W : Finset ℕ}
    (pr : ∀ q ∈ W, q.Prime ∧ 3 < q) (closed : ∀ q ∈ W, ∀ r, Child q r → r ∈ W)
    (unique : ∀ r ∈ W, ∀ i ∈ W, ∀ j ∈ W, Child i r → Child j r → i = j)
    {p : ℕ} (hp : p ∈ W) :
    numerator p = 2 ^ (p + 1).factorization 2 * 3 ^ (p + 1).factorization 3 *
      (∏ q ∈ children p, numerator q) := by
  unfold numerator cost
  rw [supply_children pr closed unique hp 2, supply_children pr closed unique hp 3,
    pow_add, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  ring

set_option maxHeartbeats 800000 in
theorem every_node_covered {W : Finset ℕ}
    (pr : ∀ q ∈ W, q.Prime ∧ 3 < q) (closed : ∀ q ∈ W, ∀ r, Child q r → r ∈ W)
    (unique : ∀ r ∈ W, ∀ i ∈ W, ∀ j ∈ W, Child i r → Child j r → i = j)
    (range : ∀ p ∈ W, 11 ≤ p ∧ p ≤ 100000)
    (excluded : ∀ p ∈ W, p ≠ 23 ∧ p ≠ 137 ∧ p ≠ 547)
    (budgetW : FermatPrefixLedger.supply W 3 ≤ 2)
    (ledger : ∀ r, r.Prime → 3 < r → FermatPrefixLedger.supply W r ≤ if r ∈ W then 1 else 0)
    (cap : ∀ p ∈ W, numerator p * 1000000 ≤ p * 1125001) :
    ∀ p ∈ W, ∃ row ∈ allRows, Matches row p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    obtain ⟨pp, pl⟩ := pr p hp
    let S := children p
    let chosen := selectedRows S
    let st := selectedState S
    let a := (p + 1).factorization 2
    let b := (p + 1).factorization 3
    have childW (q : ℕ) (hq : q ∈ S) : q ∈ W := closed p hp q (mem_children.mp hq)
    have childCovered (q : ℕ) (hq : q ∈ S) : ∃ row ∈ allRows, Matches row q :=
      ih q (child_lt pp pl (mem_children.mp hq)) (childW q hq)
    have keyCovered (q : ℕ) (hq : q ∈ S) : ∃ row ∈ allRows, row.prime = q := by
      obtain ⟨r, hr, fields⟩ := childCovered q hq
      exact ⟨r, hr, fields.1⟩
    have chosenFields (row : RootRow) (h : row ∈ chosen) : Matches row row.prime := by
      obtain ⟨hm, hq⟩ := memSelectedRows.mp h
      obtain ⟨r, hr, fields⟩ := childCovered row.prime hq
      have eq := List.inj_on_of_nodup_map rowPrimeKeysNodup hr hm fields.1
      rwa [eq] at fields
    have statePrime : st.primeProduct = ∏ q ∈ S, q := selectedStatePrime S keyCovered
    have stateCost : st.cost = ∑ q ∈ S, cost q :=
      selectedStateCost S keyCovered cost (fun row h => (chosenFields row h).2.1)
    have stateNumerator : st.numeratorProduct = ∏ q ∈ S, numerator q :=
      selectedStateNumerator S keyCovered numerator (fun row h => (chosenFields row h).2.2.1)
    have stateLeafList : st.leaves = chosen.flatMap RootRow.leaves := selectedStateLeaves S
    have stateLeaves (q : ℕ) : q ∈ st.leaves ↔ q ∈ S.biUnion leaves := by
      rw [stateLeafList]
      exact selectedRowsLeafMem S leaves keyCovered (fun row h => (chosenFields row h).2.2.2) q
    have separated : ∀ r ∈ chosen, ∀ s ∈ chosen, r.prime ≠ s.prime → r.leaves.Disjoint s.leaves := by
      intro r hr s hs hne
      have hd := child_closures_pairwise pr closed unique hp
        (memSelectedRows.mp hr).2 (memSelectedRows.mp hs).2 hne
      intro q qr qs
      have qrLeaf := ((chosenFields r hr).2.2.2 q).mp qr
      have qsLeaf := ((chosenFields s hs).2.2.2 q).mp qs
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp qrLeaf).1 (Finset.mem_filter.mp qsLeaf).1
    have aBounds : 1 ≤ a ∧ a ≤ 16 := shift_two_bounds pp pl (by have := (range p hp).2; omega)
    have hcTotal : cost p ≤ 2 := by
      apply le_trans _ budgetW
      unfold cost FermatPrefixLedger.supply
      exact Finset.sum_le_sum_of_subset_of_nonneg (closure_subset pr closed hp) (fun _ _ _ => Nat.zero_le _)
    have hcForm : b + st.cost = cost p := by
      rw [stateCost]
      exact (supply_children pr closed unique hp 3).symm
    have budgetPair : b + st.cost ≤ 2 := by rw [hcForm]; exact hcTotal
    have bHi : b ≤ 2 := (Nat.le_add_right _ _).trans budgetPair
    have stateCostHi : st.cost ≤ 2 := (Nat.le_add_left _ _).trans budgetPair
    have productForm : p + 1 = 2 ^ a * 3 ^ b * st.primeProduct := by
      rw [statePrime]
      apply shift_factors
      intro q hq
      have hChild := mem_children.mp hq
      exact shift_factorization_le hp (by simpa [FermatPrefixLedger.supply, childW q hq] using ledger q hChild.1 hChild.2.1)
    have productHi : 2 * st.primeProduct ≤ 100001 := by
      have scale : 2 ≤ 2 ^ a * 3 ^ b := (Nat.le_pow aBounds.1).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
      have hMul := Nat.mul_le_mul_right st.primeProduct scale
      rw [← productForm] at hMul
      exact hMul.trans (by have := (range p hp).2; omega)
    have selected : ChildProfile allRows ChildData.empty st :=
      selectedStateProfile S productHi stateCostHi separated
    have pField : (st.parent a b).prime = p := by
      change 2 ^ a * 3 ^ b * st.primeProduct - 1 = p
      rw [← productForm]
      omega
    have costField : (st.parent a b).cost = cost p := by
      change st.cost + b = cost p
      rw [Nat.add_comm]
      exact hcForm
    have numField : (st.parent a b).numerator = numerator p := by
      change 2 ^ a * 3 ^ b * st.numeratorProduct = numerator p
      rw [stateNumerator]
      exact (numerator_children pr closed unique hp).symm
    have leafField (q : ℕ) : q ∈ (st.parent a b).leaves ↔ q ∈ leaves p := by
      change q ∈ (if st.leaves.isEmpty then [(st.parent a b).prime] else st.leaves) ↔ _
      rw [pField, leaves_unfold pp pl]
      by_cases hEmpty : S = ∅
      · have nil : st.leaves = [] := List.eq_nil_iff_forall_not_mem.mpr (fun r hr => by
          have hm := (stateLeaves r).mp hr
          simp [hEmpty] at hm)
        simp [nil, show children p = ∅ from hEmpty]
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        have vP := pr v (childW v hv)
        obtain ⟨l, hl⟩ := leaves_nonempty vP.1 vP.2
        have lm := (stateLeaves l).mpr (Finset.mem_biUnion.mpr ⟨v, hv, hl⟩)
        have nonempty : st.leaves.isEmpty = false := by
          cases h : st.leaves with
          | nil => simp [h] at lm
          | cons => rfl
        simpa [nonempty, show children p ≠ ∅ from hEmpty, S] using stateLeaves q
    have valid : (st.parent a b).valid := by
      have rg := range p hp
      obtain ⟨h23, h137, h547⟩ := excluded p hp
      unfold RootRow.valid RootRow.numericOK
      rw [pField, costField, numField]
      exact ⟨⟨rg.1, rg.2, hcTotal, h23, h137, h547, cap p hp⟩, pp⟩
    obtain ⟨row, hrow, same⟩ := parentCovered selected aBounds.1 aBounds.2 bHi valid
    obtain ⟨er, ec, en, el⟩ := sameProfileFields same
    exact ⟨row, hrow, er.symm.trans pField, ec.symm.trans costField, en.symm.trans numField,
      fun q => (el q).symm.trans (leafField q)⟩


end FermatNodeCoverage

end

section

open scoped BigOperators
open FermatForest FermatFastPrefix

namespace FermatBudgetTwo

def PrefixTarget : Prop :=
  ∀ W : Finset ℕ,
    (∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ)) →
    (∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0) →
    (∑ r ∈ W, (r + 1).factorization 3) = 2 →
    (1000000 : ℚ) / 1125001 ≤ (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) →
    (625 : ℚ) / 703 ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)

private theorem prefixClosed {W : Finset ℕ}
    (ledger : ∀ p, p.Prime → 3 < p → FermatPrefixLedger.supply W p ≤ if p ∈ W then 1 else 0) :
    ∀ q ∈ W, ∀ r, Child q r → r ∈ W := by
  intro q hq r hr
  by_contra miss
  have none : (∑ p ∈ W, (p + 1).factorization r) ≤ 0 :=
    by simpa only [FermatPrefixLedger.supply, if_neg miss] using ledger r hr.1 hr.2.1
  have qSub : ({q} : Finset ℕ) ⊆ W := Finset.singleton_subset_iff.mpr hq
  have one := hr.1.factorization_pos_of_dvd (Nat.succ_ne_zero q) hr.2.2
  change 0 < (q + 1).factorization r at one
  have dominates : (q + 1).factorization r ≤ ∑ q ∈ W, (q + 1).factorization r := by
    simpa only [Finset.sum_singleton] using
      (Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => (q + 1).factorization r) qSub (fun _ _ _ => Nat.zero_le _))
  omega

private theorem prefixUnique {W : Finset ℕ} (pr : ∀ q ∈ W, q.Prime ∧ 3 < q)
    (ledger : ∀ p, p.Prime → 3 < p → FermatPrefixLedger.supply W p ≤ if p ∈ W then 1 else 0) :
    ∀ r ∈ W, ∀ i ∈ W, ∀ j ∈ W, Child i r → Child j r → i = j := by
  intro r hr i hi j hj first second
  by_contra hne
  have limit : (∑ q ∈ W, (q + 1).factorization r) ≤ 1 :=
    by simpa only [FermatPrefixLedger.supply, if_pos hr] using ledger r (pr r hr).1 (pr r hr).2
  have two : ({i, j} : Finset ℕ) ⊆ W := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have total := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => (q + 1).factorization r)
    two (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at total
  have iOne := first.1.factorization_pos_of_dvd (Nat.succ_ne_zero i) first.2.2
  have jOne := second.1.factorization_pos_of_dvd (Nat.succ_ne_zero j) second.2.2
  change 0 < (i + 1).factorization r at iOne
  change 0 < (j + 1).factorization r at jOne
  omega

private def abundance (S : Finset ℕ) : ℚ := ∏ r ∈ S, ((r : ℚ) + 1) / (r : ℚ)

private theorem abundanceMonotone {S W : Finset ℕ} (small : S ⊆ W) (positive : ∀ r ∈ W, 0 < r) :
    abundance S ≤ abundance W := by
  unfold abundance
  refine Finset.prod_le_prod_of_subset_of_one_le small (fun r _ => by positivity) ?_
  intro r hr _
  apply (le_div_iff₀ (by exact_mod_cast positive r hr)).mpr
  simp

private theorem closureWeight {W : Finset ℕ} (pr : ∀ q ∈ W, q.Prime ∧ 3 < q)
    (closed : ∀ q ∈ W, ∀ r, Child q r → r ∈ W)
    (ledger : ∀ p, p.Prime → 3 < p → FermatPrefixLedger.supply W p ≤ if p ∈ W then 1 else 0)
    {p : ℕ} (hp : p ∈ W) :
    abundance (closure p) = (FermatNodeCoverage.numerator p : ℚ) / p := by
  have inc := closure_subset pr closed hp
  have bal := FermatPrefixLedger.prefixBalance (fun q hq => pr q (inc hq)) (closure_supply_bound pr closed ledger hp)
  have root : FermatPrefixLedger.roots (closure p) = {p} := roots_closure_eq_singleton pr closed hp
  rw [root, Finset.prod_singleton] at bal
  exact FermatWeightArithmetic.seedWeight (pr p hp).1.pos (fun q hq => (pr q (inc hq)).1.pos) bal

set_option maxHeartbeats 1000000 in
theorem budgetTwoPrefix : PrefixTarget := by
  intro W pr ledger ternary low
  have primes (r : ℕ) (hr : r ∈ W) : r.Prime ∧ 3 < r :=
    ⟨(pr r hr).1, by have := (pr r hr).2.1; omega⟩
  have positive (r : ℕ) (hr : r ∈ W) : 0 < r := (pr r hr).1.pos
  have closed := prefixClosed ledger
  have unique := prefixUnique primes ledger
  have upper : abundance W ≤ 1125001 / 1000000 := FermatWeightArithmetic.abundanceCap W positive low
  have range (r : ℕ) (hr : r ∈ W) : 11 ≤ r ∧ r ≤ 100000 := by
    refine ⟨?_, (pr r hr).2.2.1⟩
    by_contra! h
    have r7 := (pr r hr).2.1
    have rp := (pr r hr).1
    rcases (show r = 8 ∨ r = 9 ∨ r = 10 by omega) with rfl | rfl | rfl
    all_goals exact (by decide : ¬ Nat.Prime _) rp
  have excluded (r : ℕ) (hr : r ∈ W) : r ≠ 23 ∧ r ≠ 137 ∧ r ≠ 547 := by
    simpa [Finset.mem_insert, Finset.mem_singleton, and_comm, and_left_comm, and_assoc] using (pr r hr).2.2.2
  have nodeCap (p : ℕ) (hp : p ∈ W) : FermatNodeCoverage.numerator p * 1000000 ≤ p * 1125001 := by
    have ub := (abundanceMonotone (closure_subset primes closed hp) positive).trans upper
    rw [closureWeight primes closed ledger hp] at ub
    have ppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast positive p hp
    have cross := (div_le_div_iff₀ ppos (show (0 : ℚ) < 1000000 by norm_num)).mp ub
    exact_mod_cast (by simpa [mul_comm] using cross :
      (FermatNodeCoverage.numerator p : ℚ) * 1000000 ≤ (p : ℚ) * 1125001)
  have spent : FermatPrefixLedger.supply W 3 ≤ 2 := by simp [FermatPrefixLedger.supply, ternary]
  have covered := FermatNodeCoverage.every_node_covered primes closed unique range excluded spent ledger nodeCap
  let E := FermatPrefixLedger.roots W
  let rows := selectedRows E
  have sub : E ⊆ W := Finset.filter_subset _ _
  have spentZero (q : ℕ) (hq : q ∈ E) : (∑ r ∈ W, (r + 1).factorization q) = 0 :=
    (Finset.mem_filter.mp hq).2
  obtain ⟨forest, separated⟩ := prefix_forest primes sub closed unique spentZero
    (FermatPrefixLedger.prefixBalance primes ledger)
  have keyCovered (p : ℕ) (hp : p ∈ E) : ∃ r ∈ allRows, r.prime = p := by
    obtain ⟨r, hr, matchRow⟩ := covered p (sub hp)
    exact ⟨r, hr, matchRow.1⟩
  have rowMatch : ∀ row ∈ rows, FermatNodeCoverage.Matches row row.prime := by
    apply selectedRowsProperty
    intro p hp
    obtain ⟨r, hr, m⟩ := covered p (sub hp)
    exact ⟨r, hr, m.1, m.1.symm ▸ m⟩
  have rowDistinct : rows.Nodup := List.Nodup.of_map _ (selectedRowsKeysNodup E)
  have groupCover (row : RootRow) (h : row ∈ rows) : ∃ g ∈ rootOptions, row ∈ g.rows :=
    List.mem_flatMap.mp (memSelectedRows.mp h).1
  have groupCommon (g : RootGroup) (h : g ∈ rootOptions) : ∃ leaf, ∀ r ∈ g.rows, leaf ∈ r.leaves :=
    ⟨g.commonLeaf, fun _ mem => groupCommonLeaf h mem⟩
  have rowLeaves (row : RootRow) (h : row ∈ rows) : ∀ leaf ∈ row.leaves, leaf ∈ startingLeaves :=
    (rowMetadata (memSelectedRows.mp h).1).2
  have rowDisjoint : ∀ a ∈ rows, ∀ b ∈ rows, a ≠ b → ∀ p ∈ a.leaves, p ∉ b.leaves := by
    intro a ha b hb distinct p hpa hpb
    have keyNe : a.prime ≠ b.prime := fun e => distinct
      (List.inj_on_of_nodup_map rowPrimeKeysNodup (memSelectedRows.mp ha).1 (memSelectedRows.mp hb).1 e)
    have ha' : p ∈ closure a.prime := (Finset.mem_filter.mp (((rowMatch a ha).2.2.2 p).mp hpa)).1
    have hb' : p ∈ closure b.prime := (Finset.mem_filter.mp (((rowMatch b hb).2.2.2 p).mp hpb)).1
    have contradiction := separated (memSelectedRows.mp ha).2 (memSelectedRows.mp hb).2 keyNe
    exact Finset.disjoint_left.mp contradiction ha' hb'
  have costs : (rows.map RootRow.cost).sum ≤ 2 := by
    rw [selectedRowsSum E keyCovered (fun row hr => (rowMatch row hr).2.1)]
    have transport : FermatPrefixLedger.supply W 3 = ∑ p ∈ E, FermatNodeCoverage.cost p := by
      simp only [FermatNodeCoverage.cost, FermatPrefixLedger.supply]
      rw [← forest, Finset.sum_biUnion separated]
    exact transport ▸ spent
  have rowRatio (row : RootRow) (hr : row ∈ rows) :
      row.ratio.value = (FermatNodeCoverage.numerator row.prime : ℚ) / row.prime := by
    have h := rowMetadata (memSelectedRows.mp hr).1
    unfold RootRow.ratio Ratio.value
    change (row.numerator : ℚ) / (max 1 row.prime : ℕ) = _
    rw [max_eq_right (by omega : 1 ≤ row.prime), (rowMatch row hr).2.2.1]
  have rowOne (row : RootRow) (h : row ∈ rows) : 1 ≤ row.ratio.value := by
    have info := (rowMetadata (memSelectedRows.mp h).1).1
    unfold RootRow.ratio Ratio.value
    change (1 : ℚ) ≤ (row.numerator : ℚ) / (max 1 row.prime : ℕ)
    rw [max_eq_right (by omega : 1 ≤ row.prime)]
    have pos : (0 : ℚ) < (row.prime : ℚ) := by exact_mod_cast (by omega : 0 < row.prime)
    exact (le_div_iff₀ pos).mpr (by simpa using (show (row.prime : ℚ) ≤ (row.numerator : ℚ) by exact_mod_cast info.2.2.1))
  have totalWeight : (rows.map (fun row => row.ratio.value)).prod = abundance W := calc
    _ = ∏ p ∈ E, abundance (closure p) := selectedRowsProduct E keyCovered (fun row hr =>
      (rowRatio row hr).trans (closureWeight primes closed ledger (sub (memSelectedRows.mp hr).2)).symm)
    _ = _ := by unfold abundance; rw [← Finset.prod_biUnion separated, forest]
  have bound := FermatProfileBridge.boundedSelectedRows rows rowDistinct groupCover groupCommon rowLeaves
    rowDisjoint costs rowOne (totalWeight.symm ▸ upper)
  rw [totalWeight] at bound
  exact FermatWeightArithmetic.reciprocalGap W positive bound


end FermatBudgetTwo

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1.H3 :=
  _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1.main budgetOneExact FermatBudgetTwo.budgetTwoPrefix
