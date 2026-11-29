import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
